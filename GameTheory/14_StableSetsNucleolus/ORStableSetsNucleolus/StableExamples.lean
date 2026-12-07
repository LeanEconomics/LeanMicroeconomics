/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.Basic
import ORCore.Examples
import ORCore.Exchange

/-!
# Examples of stable sets (O&R, §14.2, pp. 279–281)

* **Example 279.3** (pp. 279–280), the three-player majority game (ORCore's `majority3Game 1`).
  Domination in this game is "two players both gain" (`majority3_dominates_iff`).
  (a) `Y = {(½,½,0), (½,0,½), (0,½,½)}` is a stable set (`example_279_3_a`);
  (b) for every `c ∈ [0, ½)` and every player `i`, `Y_{i,c} = {x ∈ X : xᵢ = c}` is a stable set
  (`example_279_3_b`). The internal-stability argument "only one player prefers `x` to `y`"
  (claim 14.2 g) is `claim_14_2_g_a` and `claim_14_2_g_b`.
* **Claim 14.2 d** (p. 279): a game may have more than one stable set (`claim_14_2_d`), indeed
  infinitely many (`claim_14_2_d_infinite`), and a stable set may contain infinitely many
  imputations (`claim_14_2_d_large`).
* **Exercise 280.2** (p. 280), the market for an indivisible good (ORCore's `indivGame B L`,
  Example 260.1) with `|B| ≥ |L|`: the equal-treatment imputations form a stable set
  (`exercise_280_2`). The interpretation asked for is verbal.
* **Exercise 280.5** (pp. 280–281). (a) Stable sets for an arbitrary set `X` of outcomes and an
  arbitrary relation `D` (`IsAbstractStable`); Definition 279.1 is the case `D = "≻_S for some
  S"` (`exercise_280_5_a`), and Proposition 279.2 (a)–(c) hold in this generality with the
  core replaced by the `D`-undominated outcomes (`abstract_core_subset`,
  `abstract_eq_of_subset`, `abstract_eq_core`). (b) In a two-agent exchange economy (ORCore's
  `ExchangeEconomy (Fin 2) ℓ`; the book has `ℓ = 2`, the proof works for any number of goods),
  with `X` the individually rational allocations and `x D y` iff both agents prefer `x` to
  `y`, the core is the only stable set (`exercise_280_5_b`). External stability of the core
  needs a `≿₁`-maximal allocation among those that agent 2 weakly prefers to a given one; it
  exists by continuity of the preferences (MWG's `bb_exists_maximal`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### Three-element index sets -/

/-- Three distinct elements exhaust `Fin 3`. -/
theorem stable_fin3_eq_or {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Fin 3) :
    p = i ∨ p = j ∨ p = k := by
  revert i j k p
  decide

/-- Every element of `Fin 3` has two further, distinct, elements. -/
theorem stable_fin3_others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  revert i
  decide

/-- The sum over `Fin 3` as the sum at three distinct elements. -/
theorem stable_fin3_sum {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin 3 → ℝ) :
    ∑ p, x p = x i + x j + x k := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact stable_fin3_eq_or hij hik hjk p
  rw [hu, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

/-! ### Example 279.3: the three-player majority game -/

/-- The imputations of the three-player majority game (`v(S) = 1` for `|S| ≥ 2`): the
nonnegative profiles summing to `1`. -/
theorem majority3_mem_imputations {x : Fin 3 → ℝ} :
    x ∈ imputations (majority3Game 1) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  simp only [imputations, majority3Game, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
    ↓reduceIte, Finset.card_singleton, Finset.mem_univ, forall_const]
  norm_num
  exact And.comm

/-- Domination in the three-player majority game: `y` dominates the imputation `z` via some
coalition iff two distinct players both prefer `y` to `z` (for imputations `y`, `z`). -/
theorem majority3_dominates_iff {y z : Fin 3 → ℝ} (hy : y ∈ imputations (majority3Game 1))
    (hz : z ∈ imputations (majority3Game 1)) :
    (∃ S, Dominates (majority3Game 1) S y z) ↔ ∃ i j, i ≠ j ∧ z i < y i ∧ z j < y j := by
  have hy' := majority3_mem_imputations.1 hy
  have hz' := majority3_mem_imputations.1 hz
  constructor
  · rintro ⟨S, hS, -, -, hlt, hle⟩
    rcases hS.1.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | hnt
    · have h1 := hlt a (Finset.mem_singleton_self a)
      have h2 : y a ≤ 0 := by simpa [majority3Game] using hle
      linarith [hz'.1 a]
    · obtain ⟨i, hi, j, hj, hij⟩ := hnt
      exact ⟨i, j, hij, hlt i hi, hlt j hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨{i, j}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rw [Finset.mem_singleton.1 hk]
        exact hj
    · have hsub : ∑ p ∈ {i, j}, y p ≤ ∑ p, y p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hy'.1 p
      have hv : (majority3Game 1).v {i, j} = 1 := by
        simp [majority3Game, Finset.card_pair hij]
      rw [hv]
      linarith [hy'.2]

/-- **Example 279.3** (O&R, p. 279). The set `Y = {(½,½,0), (½,0,½), (0,½,½)}` of the
three-player majority game. -/
def majority3Y : Set (Fin 3 → ℝ) :=
  {![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]}

/-- Every coordinate of a member of `Y` is `0` or `½`. -/
theorem majority3Y_vals {x : Fin 3 → ℝ} (hx : x ∈ majority3Y) (p : Fin 3) :
    x p = 0 ∨ x p = 1 / 2 := by
  rcases hx with rfl | rfl | rfl <;> fin_cases p <;> simp

/-- A member of `Y` has exactly one zero coordinate. -/
theorem majority3Y_zero_unique {x : Fin 3 → ℝ} (hx : x ∈ majority3Y) {i j : Fin 3}
    (hi : x i = 0) (hj : x j = 0) : i = j := by
  rcases hx with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp_all

/-- The members of `Y` are imputations. -/
theorem majority3Y_subset : majority3Y ⊆ imputations (majority3Game 1) := by
  intro x hx
  rw [majority3_mem_imputations]
  refine ⟨fun p => ?_, ?_⟩
  · rcases majority3Y_vals hx p with h | h <;> norm_num [h]
  · rcases hx with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]

/-- **Example 279.3 (a)** (O&R, p. 279). `Y = {(½,½,0), (½,0,½), (0,½,½)}` is a stable set of
the three-player majority game. Internal stability: between two members of `Y` at most one
player gains; external stability: an imputation outside `Y` gives two players less than `½`,
and the member of `Y` splitting the unit between them is an objection of the pair. -/
theorem example_279_3_a : IsStableSet (majority3Game 1) majority3Y := by
  refine ⟨majority3Y_subset, ?_, ?_⟩
  · intro y hy z hz S hd
    obtain ⟨i, j, hij, hi, hj⟩ :=
      (majority3_dominates_iff (majority3Y_subset hz) (majority3Y_subset hy)).1 ⟨S, hd⟩
    have hyi : y i = 0 := by
      rcases majority3Y_vals hy i with h | h
      · exact h
      · rcases majority3Y_vals hz i with h' | h' <;> linarith
    have hyj : y j = 0 := by
      rcases majority3Y_vals hy j with h | h
      · exact h
      · rcases majority3Y_vals hz j with h' | h' <;> linarith
    exact hij (majority3Y_zero_unique hy hyi hyj)
  · intro z hz hzY
    have hz' := majority3_mem_imputations.1 hz
    have hsum : z 0 + z 1 + z 2 = 1 := by simpa [Fin.sum_univ_three] using hz'.2
    have hnn := hz'.1
    have dom : ∀ i j : Fin 3, i ≠ j → ∀ y ∈ majority3Y, z i < y i → z j < y j →
        ∃ y ∈ majority3Y, ∃ S, Dominates (majority3Game 1) S y z := fun i j hij y hy hi hj =>
      ⟨y, hy, (majority3_dominates_iff (majority3Y_subset hy) hz).2 ⟨i, j, hij, hi, hj⟩⟩
    by_cases h0 : z 0 < 1 / 2 <;> by_cases h1 : z 1 < 1 / 2 <;> by_cases h2 : z 2 < 1 / 2
    · exact dom 0 1 (by decide) ![1 / 2, 1 / 2, 0] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h1)
    · exact dom 0 1 (by decide) ![1 / 2, 1 / 2, 0] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h1)
    · exact dom 0 2 (by decide) ![1 / 2, 0, 1 / 2] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h2)
    · exfalso
      refine hzY (Or.inr (Or.inr ?_))
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exact dom 1 2 (by decide) ![0, 1 / 2, 1 / 2] (by simp [majority3Y]) (by simpa using h1)
        (by simpa using h2)
    · exfalso
      refine hzY (Or.inr (Or.inl ?_))
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exfalso
      refine hzY (Or.inl ?_)
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exfalso
      linarith

/-- **Claim** (O&R, §14.2, p. 279, inside Example 279.3). For distinct `x, y ∈ Y` exactly one
player prefers `x` to `y`. -/
theorem claim_14_2_g_a {x y : Fin 3 → ℝ} (hx : x ∈ majority3Y) (hy : y ∈ majority3Y)
    (hne : x ≠ y) : ∃! p, y p < x p := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨1, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨0, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨2, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact absurd rfl hne
  · exact ⟨0, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨2, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨1, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact absurd rfl hne

/-- **Example 279.3** (O&R, p. 280). The set `Y_{i,c} = {x ∈ X : xᵢ = c}` of the three-player
majority game. -/
def majority3Yic (i : Fin 3) (c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ imputations (majority3Game 1) ∧ x i = c}

/-- **Example 279.3 (b)** (O&R, p. 280). For every `c ∈ [0, ½)` and every player `i`,
`Y_{i,c} = {x ∈ X : xᵢ = c}` is a stable set of the three-player majority game. (The book checks
external stability for `i = 3`; the argument is the same for every `i`.) -/
theorem example_279_3_b (i : Fin 3) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    IsStableSet (majority3Game 1) (majority3Yic i c) := by
  refine ⟨fun x hx => hx.1, ?_, ?_⟩
  · rintro y ⟨hyX, hyc⟩ z ⟨hzX, hzc⟩ S hd
    obtain ⟨a, b, hab, ha, hb⟩ := (majority3_dominates_iff hzX hyX).1 ⟨S, hd⟩
    have hai : a ≠ i := by
      rintro rfl
      rw [hyc, hzc] at ha
      exact lt_irrefl _ ha
    have hbi : b ≠ i := by
      rintro rfl
      rw [hyc, hzc] at hb
      exact lt_irrefl _ hb
    have hy1 := (majority3_mem_imputations.1 hyX).2
    have hz1 := (majority3_mem_imputations.1 hzX).2
    rw [stable_fin3_sum hab hai hbi] at hy1 hz1
    linarith
  · intro z hz hzY
    have hz' := majority3_mem_imputations.1 hz
    obtain ⟨j, k, hij, hik, hjk⟩ := stable_fin3_others i
    have hsum := hz'.2
    rw [stable_fin3_sum hij hik hjk] at hsum
    have hzi : z i ≠ c := fun h => hzY ⟨hz, h⟩
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · have key : ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → z j ≤ z k →
          ∃ y ∈ majority3Yic i c, ∃ S, Dominates (majority3Game 1) S y z := by
        intro j k hij hik hjk hle
        have hs := hz'.2
        rw [stable_fin3_sum hij hik hjk] at hs
        set y : Fin 3 → ℝ := fun p => if p = i then c else if p = j then 1 - c else 0 with hy
        have hyi : y i = c := by simp [hy]
        have hyj : y j = 1 - c := by simp [hy, Ne.symm hij]
        have hyk : y k = 0 := by simp [hy, Ne.symm hik, Ne.symm hjk]
        have hyX : y ∈ imputations (majority3Game 1) := by
          refine majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩
          · rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
            · rw [hyi]
              exact hc0
            · rw [hyj]
              linarith
            · rw [hyk]
          · rw [stable_fin3_sum hij hik hjk, hyi, hyj, hyk]
            ring
        refine ⟨y, ⟨hyX, hyi⟩, (majority3_dominates_iff hyX hz).2 ⟨i, j, hij, ?_, ?_⟩⟩
        · rw [hyi]
          exact hlt
        · rw [hyj]
          linarith [hz'.1 i]
      rcases le_total (z j) (z k) with h | h
      · exact key j k hij hik hjk h
      · exact key k j hik hij (Ne.symm hjk) h
    · set δ : ℝ := (1 - c - z j - z k) / 2 with hδ
      have hδpos : 0 < δ := by rw [hδ]; linarith
      set y : Fin 3 → ℝ := fun p => if p = i then c else z p + δ with hy
      have hyi : y i = c := by simp [hy]
      have hyj : y j = z j + δ := by simp [hy, Ne.symm hij]
      have hyk : y k = z k + δ := by simp [hy, Ne.symm hik]
      have hyX : y ∈ imputations (majority3Game 1) := by
        refine majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩
        · rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
          · rw [hyi]
            exact hc0
          · rw [hyj]
            linarith [hz'.1 p]
          · rw [hyk]
            linarith [hz'.1 p]
        · rw [stable_fin3_sum hij hik hjk, hyi, hyj, hyk, hδ]
          ring
      refine ⟨y, ⟨hyX, hyi⟩, (majority3_dominates_iff hyX hz).2 ⟨j, k, hjk, ?_, ?_⟩⟩
      · rw [hyj]
        linarith
      · rw [hyk]
        linarith

/-- **Claim** (O&R, §14.2, p. 280, inside Example 279.3). For distinct `x, y ∈ Y_{i,c}` exactly
one player prefers `x` to `y`. -/
theorem claim_14_2_g_b {i : Fin 3} {c : ℝ} {x y : Fin 3 → ℝ} (hx : x ∈ majority3Yic i c)
    (hy : y ∈ majority3Yic i c) (hne : x ≠ y) : ∃! p, y p < x p := by
  obtain ⟨j, k, hij, hik, hjk⟩ := stable_fin3_others i
  have hx1 := (majority3_mem_imputations.1 hx.1).2
  have hy1 := (majority3_mem_imputations.1 hy.1).2
  rw [stable_fin3_sum hij hik hjk] at hx1 hy1
  have hxi := hx.2
  have hyi := hy.2
  have hjne : x j ≠ y j := by
    intro h
    refine hne (funext fun p => ?_)
    rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
    · rw [hxi, hyi]
    · exact h
    · linarith
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · refine ⟨k, by linarith, fun q hq => ?_⟩
    rcases stable_fin3_eq_or hij hik hjk q with h | h | h
    · rw [h, hxi, hyi] at hq
      exact absurd hq (lt_irrefl _)
    · rw [h] at hq
      linarith
    · exact h
  · refine ⟨j, hgt, fun q hq => ?_⟩
    rcases stable_fin3_eq_or hij hik hjk q with h | h | h
    · rw [h, hxi, hyi] at hq
      exact absurd hq (lt_irrefl _)
    · exact h
    · rw [h] at hq
      linarith

/-- The point `(1 - c, 0, c)` lies in `Y_{3,c}` for `c ∈ [0, 1]`. -/
theorem majority3Yic_two_mem {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ![1 - c, 0, c] ∈ majority3Yic 2 c := by
  refine ⟨majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩, by simp⟩
  · fin_cases p <;> simp <;> linarith
  · simp [Fin.sum_univ_three]

/-- **Claim** (O&R, §14.2, p. 279). A game may have more than one stable set: in the
three-player majority game both `Y` and `Y_{3,0}` are stable, and they differ. -/
theorem claim_14_2_d : IsStableSet (majority3Game 1) majority3Y ∧
    IsStableSet (majority3Game 1) (majority3Yic 2 0) ∧ majority3Y ≠ majority3Yic 2 0 := by
  refine ⟨example_279_3_a, example_279_3_b 2 le_rfl (by norm_num), fun h => ?_⟩
  have hmem : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ majority3Y := by simp [majority3Y]
  rw [h] at hmem
  have := hmem.2
  norm_num at this

/-- **Claim** (O&R, §14.2, p. 279). The three-player majority game has infinitely many stable
sets (the sets `Y_{3,c}`, `c ∈ [0, ½)`, are stable and pairwise distinct). -/
theorem claim_14_2_d_infinite : {Y | IsStableSet (majority3Game 1) Y}.Infinite := by
  have hc : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) < 1 / 2 := fun n => by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => majority3Yic 2 (1 / (n + 3)))
    (fun n m hnm => ?_) fun n => example_279_3_b 2 (hc n).1 (hc n).2
  have hmem := majority3Yic_two_mem (hc n).1 (by linarith [(hc n).2])
  simp only at hnm
  rw [hnm] at hmem
  have h2 := hmem.2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  have hn : (0 : ℝ) < n + 3 := by positivity
  have hm : (0 : ℝ) < m + 3 := by positivity
  rw [div_eq_div_iff hn.ne' hm.ne'] at h2
  exact_mod_cast (by linarith : (n : ℝ) = m)

/-- **Claim** (O&R, §14.2, p. 279). A stable set may contain many (here infinitely many)
imputations: the stable set `Y_{3,0}` of the three-player majority game is infinite. -/
theorem claim_14_2_d_large : (majority3Yic 2 0).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (![1 / ((n : ℝ) + 1), 1 - 1 / ((n : ℝ) + 1), 0] : Fin 3 → ℝ))
    (fun n m hnm => ?_) fun n => ?_
  · have h0 := congrFun hnm 0
    simp only [Matrix.cons_val_zero] at h0
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hm : (0 : ℝ) < m + 1 := by positivity
    rw [div_eq_div_iff hn.ne' hm.ne'] at h0
    exact_mod_cast (by linarith : (n : ℝ) = m)
  · have hn : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      have h := one_div_le_one_div_of_le one_pos hn
      simpa using h
    refine ⟨majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩, by simp⟩
    · fin_cases p
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        positivity
      · simp only [one_div, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_nonneg]
        exact hle
      · simp
    · simp [Fin.sum_univ_three]

/-! ### Exercise 280.2: the market for an indivisible good -/

/-- In the market for an indivisible good (`B`, `L` disjoint) every singleton is worth `0`. -/
theorem indivGame_v_singleton {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) (i : U) : (indivGame B L).v {i} = 0 := by
  by_cases hiL : i ∈ L
  · have hiB : i ∉ B := Finset.disjoint_right.1 hBL hiL
    have h : ({i} : Finset U) ∩ B = ∅ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      exact hiB
    simp [indivGame, h]
  · have h : ({i} : Finset U) ∩ L = ∅ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      exact hiL
    simp [indivGame, h]

/-- The imputations of the market for an indivisible good with `|L| ≤ |B|`: the profiles that are
nonnegative on `B ∪ L` and sum to `|L|` there. -/
theorem indivGame_mem_imputations {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) (hcard : L.card ≤ B.card) {x : U → ℝ} :
    x ∈ imputations (indivGame B L) ↔
      ∑ i ∈ B ∪ L, x i = L.card ∧ ∀ i ∈ B ∪ L, 0 ≤ x i := by
  have hv : (indivGame B L).v (B ∪ L) = L.card := by
    simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
      min_eq_right hcard]
  change (∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L) ∧
    ∀ i ∈ B ∪ L, (indivGame B L).v {i} ≤ x i) ↔ _
  simp only [hv, indivGame_v_singleton hBL]

/-- **Exercise 280.2** (O&R, p. 280). The equal-treatment imputations of the market for an
indivisible good: `Y = {x ∈ X : xᵢ = xⱼ if i, j ∈ L or i, j ∈ B}`. -/
def indivEqualTreatment {U : Type*} [DecidableEq U] (B L : Finset U) : Set (U → ℝ) :=
  {x | x ∈ imputations (indivGame B L) ∧ ∀ i j, (i ∈ L ∧ j ∈ L ∨ i ∈ B ∧ j ∈ B) → x i = x j}

/-- **Exercise 280.2** (O&R, p. 280). In the market for an indivisible good (Example 260.1) with
`|B| ≥ |L|`, the set of equal-treatment imputations is a stable set. Internal stability: an
objection needs a buyer and a seller who both gain, and then by equal treatment every player
gains, which is impossible between two imputations. External stability: if `z` treats two
sellers or two buyers differently, the lowest payoffs `m` of a seller and `a` of a buyer satisfy
`|L| m + |B| a < |L|`; share the slack to get an equal-treatment imputation that gives a seller
more than `m` and a buyer more than `a` and that the pair can afford (`|B| ≥ |L|`). (The
interpretation asked for in the exercise is verbal.) -/
theorem exercise_280_2 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : L.card ≤ B.card) : IsStableSet (indivGame B L) (indivEqualTreatment B L) := by
  refine ⟨fun x hx => hx.1, ?_, ?_⟩
  · rintro y ⟨hyX, hyeq⟩ z ⟨hzX, hzeq⟩ S ⟨hS, -, -, hlt, hle⟩
    have hy' := (indivGame_mem_imputations hBL hcard).1 hyX
    have hz' := (indivGame_mem_imputations hBL hcard).1 hzX
    have hpos : 0 < ∑ i ∈ S, z i := by
      refine Finset.sum_pos (fun i hi => ?_) hS.1
      exact (hy'.2 i (hS.2 hi)).trans_lt (hlt i hi)
    have hSB : (S ∩ B).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hv : (indivGame B L).v S = 0 := by simp [indivGame, h]
      linarith
    have hSL : (S ∩ L).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hv : (indivGame B L).v S = 0 := by simp [indivGame, h]
      linarith
    obtain ⟨b, hb⟩ := hSB
    obtain ⟨s, hs⟩ := hSL
    rw [Finset.mem_inter] at hb hs
    have hall : ∀ p ∈ B ∪ L, y p < z p := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpB | hpL
      · rw [hyeq p b (Or.inr ⟨hpB, hb.2⟩), hzeq p b (Or.inr ⟨hpB, hb.2⟩)]
        exact hlt b hb.1
      · rw [hyeq p s (Or.inl ⟨hpL, hs.2⟩), hzeq p s (Or.inl ⟨hpL, hs.2⟩)]
        exact hlt s hs.1
    have h := Finset.sum_lt_sum_of_nonempty ⟨b, Finset.mem_union_left L hb.2⟩ hall
    rw [hy'.1, hz'.1] at h
    exact lt_irrefl _ h
  · intro z hzX hzY
    have hz' := (indivGame_mem_imputations hBL hcard).1 hzX
    have hex : ∃ i j, (i ∈ L ∧ j ∈ L ∨ i ∈ B ∧ j ∈ B) ∧ z i ≠ z j := by
      by_contra hne
      push Not at hne
      exact hzY ⟨hzX, hne⟩
    obtain ⟨i, j, hij, hzij⟩ := hex
    have hsplit : ∑ p ∈ B ∪ L, z p = ∑ p ∈ B, z p + ∑ p ∈ L, z p := Finset.sum_union hBL
    rcases L.eq_empty_or_nonempty with hL | hLne
    · exfalso
      subst hL
      have hB0 : ∑ p ∈ B, z p = 0 := by simpa using hz'.1
      have hzero : ∀ p ∈ B, z p = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
        hz'.2 p (by simpa using hp)).1 hB0
      rcases hij with ⟨hi, -⟩ | ⟨hi, hj⟩
      · exact absurd hi (Finset.notMem_empty i)
      · exact hzij (by rw [hzero i hi, hzero j hj])
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      exact (Finset.card_pos.2 hLne).trans_le hcard
    obtain ⟨s, hsL, hsmin⟩ := Finset.exists_min_image L z hLne
    obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B z hBne
    have hsB : s ∉ B := Finset.disjoint_right.1 hBL hsL
    set nL : ℝ := (L.card : ℝ) with hnL
    set nB : ℝ := (B.card : ℝ) with hnB
    have hnLpos : 0 < nL := Nat.cast_pos.2 (Finset.card_pos.2 hLne)
    have hnBpos : 0 < nB := Nat.cast_pos.2 (Finset.card_pos.2 hBne)
    have hnLB : nL ≤ nB := Nat.cast_le.2 hcard
    have hLsum : ∑ p ∈ L, (z p - z s) = ∑ p ∈ L, z p - nL * z s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hBsum : ∑ p ∈ B, (z p - z b) = ∑ p ∈ B, z p - nB * z b := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hLnn : 0 ≤ ∑ p ∈ L, (z p - z s) :=
      Finset.sum_nonneg fun p hp => sub_nonneg.2 (hsmin p hp)
    have hBnn : 0 ≤ ∑ p ∈ B, (z p - z b) :=
      Finset.sum_nonneg fun p hp => sub_nonneg.2 (hbmin p hp)
    have hstrict : 0 < ∑ p ∈ L, (z p - z s) ∨ 0 < ∑ p ∈ B, (z p - z b) := by
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left
        refine Finset.sum_pos' (fun p hp => sub_nonneg.2 (hsmin p hp)) ?_
        by_cases h : z i = z s
        · refine ⟨j, hj, sub_pos.2 (lt_of_le_of_ne (hsmin j hj) ?_)⟩
          rw [← h]
          exact hzij
        · exact ⟨i, hi, sub_pos.2 (lt_of_le_of_ne (hsmin i hi) (Ne.symm h))⟩
      · right
        refine Finset.sum_pos' (fun p hp => sub_nonneg.2 (hbmin p hp)) ?_
        by_cases h : z i = z b
        · refine ⟨j, hj, sub_pos.2 (lt_of_le_of_ne (hbmin j hj) ?_)⟩
          rw [← h]
          exact hzij
        · exact ⟨i, hi, sub_pos.2 (lt_of_le_of_ne (hbmin i hi) (Ne.symm h))⟩
    set σ : ℝ := nL - nL * z s - nB * z b with hσ
    have hσpos : 0 < σ := by
      have htot : ∑ p ∈ B, z p + ∑ p ∈ L, z p = nL := by rw [← hsplit, hz'.1]
      rcases hstrict with h | h <;> linarith
    have hzs0 : 0 ≤ z s := hz'.2 s (Finset.mem_union_right B hsL)
    have hzb0 : 0 ≤ z b := hz'.2 b (Finset.mem_union_left L hbB)
    set yb : ℝ := z b + σ / (2 * nB) with hyb
    set ys : ℝ := z s + σ / (2 * nL) with hys
    have hybpos : z b < yb := by
      rw [hyb]
      have : 0 < σ / (2 * nB) := by positivity
      linarith
    have hyspos : z s < ys := by
      rw [hys]
      have : 0 < σ / (2 * nL) := by positivity
      linarith
    have hbal : nB * yb + nL * ys = nL := by
      rw [hyb, hys, hσ]
      field_simp
      ring
    set y : U → ℝ := fun p => if p ∈ B then yb else ys with hy
    have hyB : ∀ p ∈ B, y p = yb := fun p hp => by simp only [hy, hp, ↓reduceIte]
    have hyL : ∀ p ∈ L, y p = ys := fun p hp => by
      simp only [hy, Finset.disjoint_right.1 hBL hp, ↓reduceIte]
    have hyX : y ∈ imputations (indivGame B L) := by
      refine (indivGame_mem_imputations hBL hcard).2 ⟨?_, fun p hp => ?_⟩
      · rw [Finset.sum_union hBL, Finset.sum_congr rfl hyB, Finset.sum_congr rfl hyL,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hnB, ← hnL, hbal]
      · rcases Finset.mem_union.1 hp with hpB | hpL
        · rw [hyB p hpB]
          linarith
        · rw [hyL p hpL]
          linarith
    have hyY : y ∈ indivEqualTreatment B L := by
      refine ⟨hyX, fun p q hpq => ?_⟩
      rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hyL p hp, hyL q hq]
      · rw [hyB p hp, hyB q hq]
    have hsb : s ≠ b := fun h => hsB (h ▸ hbB)
    have hinterB : ({s, b} : Finset U) ∩ B = {b} := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hp⟩
        · exact absurd hp hsB
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hbB⟩
    have hinterL : ({s, b} : Finset U) ∩ L = {s} := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hp⟩
        · rfl
        · exact absurd hbB (Finset.disjoint_right.1 hBL hp)
      · rintro rfl
        exact ⟨Or.inl rfl, hsL⟩
    have hv : (indivGame B L).v {s, b} = 1 := by
      simp only [indivGame, hinterB, hinterL, Finset.card_singleton, min_self, Nat.cast_one]
    have hyb0 : 0 ≤ yb := hzb0.trans hybpos.le
    have hsum_le : ys + yb ≤ 1 := by
      have h1 : 0 ≤ (nB - nL) * yb := mul_nonneg (sub_nonneg.2 hnLB) hyb0
      have h2 : nL * (ys + yb) ≤ nL * 1 := by nlinarith
      exact le_of_mul_le_mul_left h2 hnLpos
    refine ⟨y, hyY, {s, b}, ⟨Finset.insert_nonempty _ _, ?_⟩, hyX, hzX, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Finset.mem_union_right B hsL
      · rw [Finset.mem_singleton.1 hp]
        exact Finset.mem_union_left L hbB
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hyL p hsL]
        exact hyspos
      · rw [Finset.mem_singleton.1 hp, hyB b hbB]
        exact hybpos
    · rw [Finset.sum_pair hsb, hyL s hsL, hyB b hbB, hv]
      exact hsum_le

/-! ### Exercise 280.5: stable sets for an arbitrary relation -/

/-- **Exercise 280.5** (O&R, pp. 280–281). Stable sets for an arbitrary set `X` of outcomes and
a binary relation `D` on `X` (`x D y`: `x` is an objection of some coalition to `y`): `Y ⊆ X`
with internal stability (no `z ∈ Y` with `z D y` for `y ∈ Y`) and external stability (every
`z ∈ X \ Y` has some `y ∈ Y` with `y D z`). -/
def IsAbstractStable {α : Type*} (X : Set α) (D : α → α → Prop) (Y : Set α) : Prop :=
  Y ⊆ X ∧ (∀ y ∈ Y, ¬ ∃ z ∈ Y, D z y) ∧ ∀ z ∈ X \ Y, ∃ y ∈ Y, D y z

/-- The `D`-undominated outcomes of `X` (the analogue of the core, claim 14.2 b). -/
def abstractCore {α : Type*} (X : Set α) (D : α → α → Prop) : Set α :=
  {x | x ∈ X ∧ ¬ ∃ y ∈ X, D y x}

/-- **Exercise 280.5 (a)** (O&R, pp. 280–281). The generalized definition contains
Definition 279.1: a stable set of a TU game is a stable set for `X` the imputations and
`D = "≻_S for some coalition S"`. -/
theorem exercise_280_5_a {U : Type*} (G : TUGame U) (Y : Set (U → ℝ)) :
    IsStableSet G Y ↔ IsAbstractStable (imputations G) (fun x y => ∃ S, Dominates G S x y) Y := by
  rw [definition_279_1]
  constructor
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy ⟨z, hz, S, hd⟩ => hint y hy ⟨z, hz, S, hd⟩, fun z hz => hext z hz⟩
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy ⟨z, hz, S, hd⟩ => hint y hy ⟨z, hz, S, hd⟩, fun z hz => hext z hz⟩

/-- For cohesive games the undominated imputations (`abstractCore` for the relation of
Exercise 280.5 (a)) are the core (claim 14.2 b). -/
theorem abstractCore_imputations {U : Type*} [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    abstractCore (imputations G) (fun x y => ∃ S, Dominates G S x y) = G.core := by
  rw [claim_14_2_b hG]
  ext y
  simp only [abstractCore, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hnd⟩
    exact ⟨hy, fun ⟨S, x, hx, hd⟩ => hnd ⟨x, hx, S, hd⟩⟩
  · rintro ⟨hy, hnd⟩
    exact ⟨hy, fun ⟨x, hx, S, hd⟩ => hnd ⟨S, x, hx, hd⟩⟩

/-- Proposition 279.2 (a) for Exercise 280.5: the undominated outcomes lie in every stable set. -/
theorem abstract_core_subset {α : Type*} {X : Set α} {D : α → α → Prop} {Y : Set α}
    (hY : IsAbstractStable X D Y) : abstractCore X D ⊆ Y := by
  rintro x ⟨hx, hnd⟩
  by_contra hxY
  obtain ⟨y, hy, hd⟩ := hY.2.2 x ⟨hx, hxY⟩
  exact hnd ⟨y, hY.1 hy, hd⟩

/-- Proposition 279.2 (b) for Exercise 280.5: no stable set is a proper subset of another. -/
theorem abstract_eq_of_subset {α : Type*} {X : Set α} {D : α → α → Prop} {Y Y' : Set α}
    (hY : IsAbstractStable X D Y) (hY' : IsAbstractStable X D Y') (h : Y ⊆ Y') : Y = Y' := by
  refine Set.Subset.antisymm h fun z hz => ?_
  by_contra hzY
  obtain ⟨y, hy, hd⟩ := hY.2.2 z ⟨hY'.1 hz, hzY⟩
  exact hY'.2.1 z hz ⟨y, h hy, hd⟩

/-- Proposition 279.2 (c) for Exercise 280.5: if the undominated outcomes form a stable set, it
is the only stable set. -/
theorem abstract_eq_core {α : Type*} {X : Set α} {D : α → α → Prop}
    (hc : IsAbstractStable X D (abstractCore X D)) {Y : Set α} (hY : IsAbstractStable X D Y) :
    Y = abstractCore X D :=
  (abstract_eq_of_subset hc hY (abstract_core_subset hY)).symm

/-- **Exercise 280.5 (b)** (O&R, p. 281). The outcomes `X` of an exchange economy: allocations
that every agent weakly prefers to his endowment. -/
def exchIR {ι : Type*} [Fintype ι] {ℓ : ℕ} (E : ExchangeEconomy ι ℓ) :
    Set (ι → Fin ℓ → ℝ) :=
  {x | E.IsAllocation x ∧ ∀ i, E.pref i (x i) (E.ω i)}

/-- **Exercise 280.5 (b)** (O&R, p. 281). The relation `x D y`: every agent prefers `x` to
`y`. -/
def exchDom {ι : Type*} [Fintype ι] {ℓ : ℕ} (E : ExchangeEconomy ι ℓ)
    (x y : ι → Fin ℓ → ℝ) : Prop :=
  ∀ i, Kreps.PreferenceProperties.Strict (E.pref i) (x i) (y i)

/-- In a two-agent exchange economy the core is the set of `D`-undominated outcomes in `X`
(through ORCore's `claim_13_6_h`). -/
theorem exch_core_eq_abstractCore {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) :
    E.core = abstractCore (exchIR E) (exchDom E) := by
  ext x
  rw [claim_13_6_h E (Fintype.card_fin 2)]
  constructor
  · rintro ⟨hal, hir, hpo⟩
    exact ⟨⟨hal, hir⟩, fun ⟨y, hy, hd⟩ => hpo ⟨y, hy.1, hd⟩⟩
  · rintro ⟨⟨hal, hir⟩, hnd⟩
    refine ⟨hal, hir, fun ⟨y, hy, hd⟩ => hnd ⟨y, ⟨hy, fun i => ?_⟩, hd⟩⟩
    exact (E.pref_rational i).2 _ (hy.1 i) _ (hal.1 i) _ (E.ω_mem i) (hd i).1 (hir i)

/-- **Exercise 280.5 (b)** (O&R, p. 281), existence: in a two-agent exchange economy the core
is a stable set for `X` = individually rational allocations and `D` = "both agents prefer".
External stability: if `z ∈ X` is not in the core, some allocation `w` is strictly better for
both agents; a `≿₁`-best allocation among those that agent 2 weakly prefers to `w` (it exists by
continuity, the set being compact) is in the core and is better than `z` for both agents. -/
theorem exercise_280_5_b_core {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) :
    IsAbstractStable (exchIR E) (exchDom E) E.core := by
  have htr : ∀ i : Fin 2, ∀ a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
      ∀ b ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ c ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
      E.pref i a b → E.pref i b c → E.pref i a c := fun i => (E.pref_rational i).2
  refine ⟨fun x hx => ⟨((E.mem_core_iff x).1 hx).1, E.core_pref_endowment hx⟩,
    fun y hy ⟨z, hz, hd⟩ => E.core_not_dominated hy ⟨z, ((E.mem_core_iff z).1 hz).1, hd⟩, ?_⟩
  rintro z ⟨⟨hzal, hzir⟩, hzc⟩
  have hw : ∃ w, E.IsAllocation w ∧
      ∀ j, Kreps.PreferenceProperties.Strict (E.pref j) (w j) (z j) := by
    by_contra h
    exact hzc ((claim_13_6_h E (Fintype.card_fin 2) z).2 ⟨hzal, hzir, h⟩)
  obtain ⟨w, ⟨hw0, hwsum⟩, hwz⟩ := hw
  set T : Fin ℓ → ℝ := E.ω 0 + E.ω 1 with hT
  have hwT : w 0 + w 1 = T := by simpa [Fin.sum_univ_two] using hwsum
  set K : Set (Fin ℓ → ℝ) := {a | a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧
    T - a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ E.pref 1 (T - a) (w 1)} with hK
  have hTw : T - w 0 = w 1 := by rw [← hwT]; abel
  have hwK : w 0 ∈ K := ⟨hw0 0, by rw [hTw]; exact hw0 1, by
    rw [hTw]
    exact ((E.pref_rational 1).1 _ (hw0 1) _ (hw0 1)).elim id id⟩
  have hKsub : K ⊆ MWG.ConsumerChoice.nonnegOrthant ℓ := fun a ha => ha.1
  have hKclosed : IsClosed K := by
    refine IsSeqClosed.isClosed fun {as} {a} has hlim => ?_
    have hlim' : Filter.Tendsto (fun n => T - as n) Filter.atTop (nhds (T - a)) :=
      tendsto_const_nhds.sub hlim
    have ha0 : a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
      MWG.WelfareTheorems.isClosed_nonnegOrthant.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n => (has n).1)
    have ha1 : T - a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
      MWG.WelfareTheorems.isClosed_nonnegOrthant.mem_of_tendsto hlim'
        (Filter.Eventually.of_forall fun n => (has n).2.1)
    exact ⟨ha0, ha1, E.pref_cont 1 (fun n => T - as n) (fun _ => w 1) (T - a) (w 1)
      (fun n => (has n).2.1) (fun _ => hw0 1) ha1 (hw0 1) (fun n => (has n).2.2) hlim'
      tendsto_const_nhds⟩
  have hKcpt : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Fin ℓ → ℝ)) (b := T)).of_isClosed_subset hKclosed ?_
    intro a ha
    refine ⟨fun k => ha.1 k, fun k => ?_⟩
    have h := ha.2.1 k
    simp only [Pi.sub_apply, sub_nonneg] at h
    exact h
  obtain ⟨m, hmK, hmax⟩ := MWG.PositiveEquilibriumTheory.bb_exists_maximal (E.pref_rational 0)
    (E.pref_cont 0) hKcpt hKsub ⟨w 0, hwK⟩
  set y : Fin 2 → Fin ℓ → ℝ := ![m, T - m] with hy
  have hy0 : y 0 = m := rfl
  have hy1 : y 1 = T - m := rfl
  have hymem : ∀ i, y i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
    intro i
    fin_cases i
    · exact hmK.1
    · exact hmK.2.1
  have hyal : E.IsAllocation y := by
    refine ⟨hymem, ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hy0, hy1, ← hT]
    abel
  have hyw : ∀ i, E.pref i (y i) (w i) := by
    intro i
    fin_cases i
    · exact hmax (w 0) hwK
    · exact hmK.2.2
  have hyz : exchDom E y z := fun i =>
    E.strict_of_pref_of_strict i (hymem i) (hw0 i) (hzal.1 i) (hyw i) (hwz i)
  refine ⟨y, ?_, hyz⟩
  refine (claim_13_6_h E (Fintype.card_fin 2) y).2 ⟨hyal, fun i => ?_, ?_⟩
  · exact htr i _ (hymem i) _ (hzal.1 i) _ (E.ω_mem i) (hyz i).1 (hzir i)
  · rintro ⟨x, ⟨hx0, hxsum⟩, hxy⟩
    have hxT : T - x 0 = x 1 := by
      have : x 0 + x 1 = T := by simpa [Fin.sum_univ_two] using hxsum
      rw [← this]
      abel
    have hxK : x 0 ∈ K := ⟨hx0 0, by rw [hxT]; exact hx0 1, by
      rw [hxT]
      exact htr 1 _ (hx0 1) _ (hymem 1) _ (hw0 1) (hxy 1).1 (hyw 1)⟩
    exact (hxy 0).2 (hmax (x 0) hxK)

/-- **Exercise 280.5 (b)** (O&R, p. 281). In an exchange economy with two agents, with `X` the
allocations that both agents weakly prefer to their endowments and `x D y` iff both agents
prefer `x` to `y`, the core is the only (generalized) stable set. (The book has two goods; the
proof works for any number `ℓ` of goods.) -/
theorem exercise_280_5_b {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) (Y : Set (Fin 2 → Fin ℓ → ℝ)) :
    IsAbstractStable (exchIR E) (exchDom E) Y ↔ Y = E.core := by
  constructor
  · intro hY
    have hc := exercise_280_5_b_core E
    rw [exch_core_eq_abstractCore] at hc ⊢
    exact abstract_eq_core hc hY
  · rintro rfl
    exact exercise_280_5_b_core E

end OR.StableSetsNucleolus
