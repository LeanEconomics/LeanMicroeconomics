/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.ShapleyValue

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
