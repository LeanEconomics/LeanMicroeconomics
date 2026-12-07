/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Borda
import SocialChoiceEfficiency.SocialPreference

/-!
# The exact Kreps Borda convention and tie example

Kreps I, p. 172 and its footnote. The printed descending scores equal the number
of alternatives plus one minus the reused ascending average ranks. This affine
conversion preserves the social ranking and handles tied ranks exactly.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*}

/-- Kreps's descending average Borda score, with the highest rank receiving `N`. -/
noncomputable def KrepsBordaScore [Fintype X] (r : X → X → Prop) (x : X) : ℚ :=
  Fintype.card X + 1 - bordaPoints r x

/-- The book's score-sum comparison agrees exactly with the imported average-rank convention. -/
theorem kreps_borda_score_bridge [Fintype H] [Fintype X] (p : Profile H X) (x y : X) :
    (∑ h, KrepsBordaScore (p h) y) ≤ (∑ h, KrepsBordaScore (p h) x) ↔ bordaSWF p x y := by
  simp only [KrepsBordaScore, Finset.sum_sub_distrib, bordaSWF]
  exact sub_le_sub_iff_left _

/-- The literal six-alternative footnote assigns scores 6, 4, 4, 4, 1.5, 1.5. -/
theorem kreps_borda_tie_example : ∀ x : Fin 6,
    KrepsBordaScore (natPref (![5, 4, 4, 4, 1, 1] : Fin 6 → ℕ)) x =
      (![6, 4, 4, 4, 3 / 2, 3 / 2] : Fin 6 → ℚ) x := by
  intro x
  fin_cases x <;>
    simp only [KrepsBordaScore, bordaPoints_natPref, Finset.card_filter, Fin.sum_univ_succ] <;>
    norm_num

/-- Reordering people preserves all Borda comparisons. -/
theorem borda_permute [Fintype H] [Fintype X] (p : Profile H X) (e : Equiv.Perm H) :
    bordaSWF (fun h => p (e h)) = bordaSWF p := by
  funext x y
  unfold bordaSWF
  rw [Equiv.sum_comp e (fun h => bordaPoints (p h) x),
    Equiv.sum_comp e (fun h => bordaPoints (p h) y)]

/-- Borda has no dictator whenever society and the alternative set each contain two members. -/
theorem kreps_borda_nondictatorial [Fintype H] [Nontrivial H] [Fintype X]
    {x y : X} (hxy : x ≠ y) : ¬Dictatorship (bordaSWF (ι := H) (X := X)) := by
  classical
  rintro ⟨i, hi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  let p : Profile H X := fun h => natPref (fun z =>
    if h = i then (if z = x then 1 else 0) else if h = j then (if z = y then 1 else 0) else 0)
  have hp : p ∈ RationalProfiles H X := fun _ => natPref_rational _
  have hiStrict : Strict (p i) x y := by simp [p, Strict, natPref, hxy.symm]
  have hjStrict : Strict (p j) y x := by simp [p, Strict, natPref, hji, hxy]
  have hs₁ := hi p hp x y hiStrict
  have hs₂ := hi (fun h => p (Equiv.swap i j h)) (fun h => hp _) y x
    (by simpa using hjStrict)
  rw [borda_permute p (Equiv.swap i j)] at hs₂
  exact hs₁.2 hs₂.1

/-- Changing the cardinal scores to their squares can change the social comparison (p. 174). -/
theorem borda_cardinalization_matters :
    let p : Profile (Fin 2) (Fin 4) := fun h => natPref (![![4, 3, 2, 1], ![1, 2, 4, 3]] h)
    (∑ h, KrepsBordaScore (p h) 0) = (∑ h, KrepsBordaScore (p h) 1) ∧
      (∑ h, (KrepsBordaScore (p h) 1) ^ 2) < (∑ h, (KrepsBordaScore (p h) 0) ^ 2) := by
  intro p
  simp only [p, KrepsBordaScore, bordaPoints_natPref,
    Finset.card_filter, Fin.sum_univ_succ]
  norm_num

end Kreps.SocialChoiceEfficiency
