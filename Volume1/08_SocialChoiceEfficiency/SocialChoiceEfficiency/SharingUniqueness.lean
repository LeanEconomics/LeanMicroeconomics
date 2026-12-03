/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingResources

/-!
# Uniqueness of optimal sharing

Kreps I, p. 191, first conclusion and Problem 8.10. If all households except
possibly one have strictly concave utilities, any two optimal sharing rules agree.
This is an at-most-one theorem: unrestricted feasible sets need not attain maxima.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

omit [Fintype S] in
/-- Two maxima agree at every positively weighted strictly concave coordinate. -/
theorem state_maxima_agree_coordinate (U : H → ℝ → ℝ) (c : H → ℝ)
    (hc : ∀ h, 0 ≤ c h) (hU : ∀ h, ConcaveOn ℝ Set.univ (U h))
    {i : H} (hi : 0 < c i) (hUi : StrictConcaveOn ℝ Set.univ (U i))
    (w : ℝ) (b : Prop) {v z : H → ℝ} (hv : v ∈ StateFeasible w b)
    (hz : z ∈ StateFeasible w b)
    (hmv : ∀ t ∈ StateFeasible w b, (∑ h, c h * U h (t h)) ≤ ∑ h, c h * U h (v h))
    (hmz : ∀ t ∈ StateFeasible w b, (∑ h, c h * U h (t h)) ≤ ∑ h, c h * U h (z h)) :
    v i = z i := by
  by_contra hn
  let m : H → ℝ := fun h => (1 / 2 : ℝ) * v h + (1 / 2 : ℝ) * z h
  have hm : m ∈ StateFeasible w b := by
    constructor
    · dsimp [m]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hv.1, hz.1]
    · intro hb h
      dsimp [m]
      linarith [hv.2 hb h, hz.2 hb h]
  have he := le_antisymm (hmv z hz) (hmz v hv)
  have hlt : (∑ h, ((1 / 2 : ℝ) * (c h * U h (v h)) +
      (1 / 2 : ℝ) * (c h * U h (z h)))) < (∑ h, c h * U h (m h)) := by
    apply Finset.sum_lt_sum
    · intro h _
      have hh := mul_le_mul_of_nonneg_left ((hU h).2 (Set.mem_univ (v h))
        (Set.mem_univ (z h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)) (hc h)
      dsimp only [smul_eq_mul] at hh
      dsimp [m]
      nlinarith only [hh]
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      have hh := mul_lt_mul_of_pos_left (hUi.2 (Set.mem_univ _) (Set.mem_univ _)
        hn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) hi
      dsimp only [smul_eq_mul] at hh
      dsimp [m]
      nlinarith only [hh]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he] at hlt
  linarith [hmv m hm]

/-- **Problem 8.10**, all but at most one strictly risk-averse member give at most one optimum. -/
theorem sharing_maximum_unique [Nonempty S] (w : S → ℝ) (U : H → ℝ → ℝ)
    (π : H → S → ℝ) (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s) (b : Prop)
    (k : H) (hUs : ∀ h, h ≠ k → StrictConcaveOn ℝ Set.univ (U h))
    {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    {x y : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b)
    (hy : y ∈ SharingDomain w b)
    (hmx : ∀ z ∈ SharingDomain w b, SyndicateWelfare U π a z ≤ SyndicateWelfare U π a x)
    (hmy : ∀ z ∈ SharingDomain w b, SyndicateWelfare U π a z ≤ SyndicateWelfare U π a y) :
    x = y := by
  classical
  have hsame : ∀ s h, h ≠ k → x s h = y s h := by
    intro s h hhk
    by_cases hz : a h = 0
    · by_cases hb : b
      · have he : b = True := propext ⟨fun _ => trivial, fun _ => hb⟩
        subst he
        rw [zero_weight_zero_consumption w U π hUm hπ ha hne hz hx hmx s,
          zero_weight_zero_consumption w U π hUm hπ ha hne hz hy hmy s]
      · have he : b = False := propext ⟨hb, False.elim⟩
        subst he
        exact (problem_8_8a w U π hUm hπ ha hne hz hx hmx).elim
    · exact state_maxima_agree_coordinate U (fun j => a j * π j s)
        (fun j => mul_nonneg (ha j) (hπ j s).le) hUc
        (mul_pos (lt_of_le_of_ne (ha h) (Ne.symm hz)) (hπ h s)) (hUs h hhk)
        (w s) b (hx s) (hy s) ((proposition_8_12 w U π a b hx).mp hmx s)
        ((proposition_8_12 w U π a b hy).mp hmy s)
  have hxs := sharing_maximum_binding w U π hUm hπ b ha hne hx hmx
  have hys := sharing_maximum_binding w U π hUm hπ b ha hne hy hmy
  funext s h
  by_cases hh : h = k
  · subst h
    have he : (∑ j ∈ Finset.univ.erase k, x s j) = ∑ j ∈ Finset.univ.erase k, y s j :=
      Finset.sum_congr rfl fun j hj => hsame s j (Finset.ne_of_mem_erase hj)
    have he1 := Finset.sum_erase_add Finset.univ (fun j => x s j) (Finset.mem_univ k)
    have he2 := Finset.sum_erase_add Finset.univ (fun j => y s j) (Finset.mem_univ k)
    linarith [hxs s, hys s]
  · exact hsame s h hh

end Kreps.SocialChoiceEfficiency
