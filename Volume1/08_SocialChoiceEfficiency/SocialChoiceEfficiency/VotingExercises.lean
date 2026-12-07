/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.MajorityProperties

/-!
# Remaining voting exercises

Kreps I, Problems 8.1(c) and 8.3(b), p. 195. A pure dictator who preserves ties
is not a full sequential dictatorship in any ordering. A nine-person single-peaked
profile has a different plurality winner and pairwise-majority winner.
-/

namespace Kreps.SocialChoiceEfficiency

/-- A pure dictator need not coincide with any ordering of the full two-person sequence. -/
theorem pure_dictator_not_full_sequence (e : Equiv.Perm (Fin 2)) :
    ∃ p ∈ RationalProfiles (Fin 2) (Fin 4),
      dictatorSWF 0 p ≠ lexRel (fun h => p (e h)) := by
  let p : Profile (Fin 2) (Fin 4) := fun h => natPref (fun z => if h = 0 then 0 else z.val)
  refine ⟨p, fun _ => natPref_rational _, ?_⟩
  intro he
  have hd : dictatorSWF 0 p 0 1 := by simp [dictatorSWF, p, natPref]
  rw [he] at hd
  have hbad := hd (e.symm 1) (fun l hl => by
    have hlne : e l ≠ 1 := by
      intro h
      have heq : l = e.symm 1 := by simpa using congrArg e.symm h
      exact (ne_of_lt hl) heq
    have hlzero : e l = 0 := by omega
    simp [p, hlzero, natPref, Indifferent])
  simp [p, natPref] at hbad

/-- **Problem 8.1(c)**, the printed axioms do not force a full sequential dictatorship. -/
theorem problem_8_1c :
    ∃ F : Profile (Fin 2) (Fin 4) → Fin 4 → Fin 4 → Prop,
      SocialPreference F ∧ Unanimity F ∧ PrintedIIA F ∧
        ∀ e : Equiv.Perm (Fin 2), ∃ p ∈ RationalProfiles (Fin 2) (Fin 4),
          F p ≠ lexRel (fun h => p (e h)) :=
  ⟨dictatorSWF 0, (problem_8_1a 0).1, (problem_8_1a 0).2.1,
    (problem_8_1a 0).2.2, pure_dictator_not_full_sequence⟩

/-- Four voters peak at 0, three at 1, and two at 2; all rankings are single-peaked. -/
def PluralityExample : Profile (Fin 9) (Fin 3) := fun h =>
  natPref (if h.val < 4 then ![3, 2, 1] else if h.val < 7 then ![2, 3, 1] else ![1, 2, 3])

/-- Every ranking in the plurality example is rational, strict and single-peaked. -/
theorem plurality_example_domain : ∀ h,
    Rational (PluralityExample h) ∧ NoIndifference (PluralityExample h) ∧
      NoValley (PluralityExample h) := by
  intro h
  refine ⟨natPref_rational _, ?_, ?_⟩
  · unfold NoIndifference PluralityExample natPref
    fin_cases h <;> decide
  · unfold NoValley PluralityExample natPref Strict
    fin_cases h <;> decide

/-- Count voters who rank a given alternative weakly above every alternative. -/
noncomputable def PluralityVotes {H X : Type*} [Fintype H] (p : Profile H X) (x : X) : ℕ :=
  by classical exact (Finset.univ.filter fun h => ∀ y, p h x y).card

/-- Numerical rankings allow finite plurality counts to be computed by ordinary decidability. -/
theorem pluralityVotes_nat {H X : Type*} [Fintype H] [Fintype X]
    (u : H → X → ℕ) (x : X) :
    PluralityVotes (fun h => natPref (u h)) x =
      (Finset.univ.filter fun h => ∀ y, u h y ≤ u h x).card := by
  unfold PluralityVotes natPref
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ _ _)

/-- Numerical rankings also give a computable expression for the printed majority rule. -/
theorem krepsMajority_nat {H X : Type*} [Fintype H] (u : H → X → ℕ) (x y : X) :
    KrepsMajority (fun h => natPref (u h)) x y ↔
      Fintype.card H ≤ 2 * (Finset.univ.filter fun h => u h y ≤ u h x).card := by
  unfold KrepsMajority natPref
  rw [Finset.filter_congr_decidable]

/-- The vote totals are four, three and two, so alternative 0 wins plurality uniquely. -/
theorem plurality_example_counts : PluralityVotes PluralityExample 0 = 4 ∧
    PluralityVotes PluralityExample 1 = 3 ∧ PluralityVotes PluralityExample 2 = 2 := by
  unfold PluralityExample
  simp only [pluralityVotes_nat]
  decide

/-- Alternative 1 strictly defeats each other alternative in a pairwise vote. -/
theorem plurality_example_majority : Strict (KrepsMajority PluralityExample) 1 0 ∧
    Strict (KrepsMajority PluralityExample) 1 2 := by
  unfold Strict PluralityExample
  simp only [krepsMajority_nat]
  decide

/-- The plurality winner ranks second, exactly as requested in the paragraph on p. 173. -/
theorem plurality_example_second : Strict (KrepsMajority PluralityExample) 0 2 := by
  unfold Strict PluralityExample
  simp only [krepsMajority_nat]
  decide

/-- **Problem 8.3(b)**, unique plurality and pairwise-majority winners differ. -/
theorem problem_8_3b :
    (∀ y : Fin 3, y ≠ 0 → PluralityVotes PluralityExample y <
      PluralityVotes PluralityExample 0) ∧
      (∀ y : Fin 3, y ≠ 1 → Strict (KrepsMajority PluralityExample) 1 y) := by
  constructor
  · intro y hy
    fin_cases y <;> simp_all [plurality_example_counts.1, plurality_example_counts.2.1,
      plurality_example_counts.2.2]
  · intro y hy
    fin_cases y
    · exact plurality_example_majority.1
    · exact (hy rfl).elim
    · exact plurality_example_majority.2

end Kreps.SocialChoiceEfficiency
