/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SinglePeakedDomain
import SocialChoiceEfficiency.SocialPreference

/-!
# Literal voting and betting examples

Kreps I, pp. 171–172 and 193. The four alternatives in the Borda example are
`a,b,c,d = 0,1,2,3`. The pillow example uses the printed subjective probabilities,
terminal payments and replacement cost. Risk neutrality supplies a concrete instance
of the stated favorable utility comparisons.
-/

namespace Kreps.SocialChoiceEfficiency

/-- The three rankings in the printed Condorcet example on p. 171. -/
def KrepsCondorcet : Fin 3 → Fin 3 → ℕ := ![![3, 2, 1], ![1, 3, 2], ![2, 1, 3]]

/-- The literal weak-vote rule produces the three strict comparisons of Condorcet's cycle. -/
theorem kreps_condorcet_cycle :
    Strict (KrepsMajority fun h => natPref (KrepsCondorcet h)) 0 1 ∧
      Strict (KrepsMajority fun h => natPref (KrepsCondorcet h)) 1 2 ∧
      Strict (KrepsMajority fun h => natPref (KrepsCondorcet h)) 2 0 := by
  have hr (h : Fin 3) : Rational (natPref (KrepsCondorcet h)) := natPref_rational _
  have hn (h : Fin 3) : NoIndifference (natPref (KrepsCondorcet h)) := by
    apply (natPref_mem_strict (u := KrepsCondorcet h) ?_).2
    fin_cases h <;> decide
  simp only [Strict, krepsMajority_iff hr hn, majorityRel_natPref]
  unfold KrepsCondorcet
  decide

/-- First printed Borda profile, `a > b > c > d` and `b > c > a > d`. -/
def KrepsBordaFirst : Fin 2 → Fin 4 → ℕ := ![![4, 3, 2, 1], ![2, 4, 3, 1]]

/-- Second printed Borda profile, `a > c > d > b` and `b > c > a > d`. -/
def KrepsBordaSecond : Fin 2 → Fin 4 → ℕ := ![![4, 1, 3, 2], ![2, 4, 3, 1]]

/-- Both profiles give each voter identical ordinal comparisons between `a` and `b`. -/
theorem kreps_borda_pair_agreement (h : Fin 2) :
    (natPref (KrepsBordaFirst h) 0 1 ↔ natPref (KrepsBordaSecond h) 0 1) ∧
      (natPref (KrepsBordaFirst h) 1 0 ↔ natPref (KrepsBordaSecond h) 1 0) := by
  fin_cases h <;> norm_num [natPref, KrepsBordaFirst, KrepsBordaSecond]

/-- The literal four-state example reverses the social ranking under Borda aggregation. -/
theorem kreps_borda_reversal :
    Strict (bordaSWF fun h => natPref (KrepsBordaFirst h)) 1 0 ∧
      Strict (bordaSWF fun h => natPref (KrepsBordaSecond h)) 0 1 := by
  simp only [Strict, bordaSWF, bordaPoints_natPref,
    Finset.card_filter, Fin.sum_univ_succ, KrepsBordaFirst, KrepsBordaSecond]
  norm_num

/-- The literal printed example violates pairwise independence. -/
theorem kreps_borda_not_independent :
    ¬PairwiseIndependent (RationalProfiles (Fin 2) (Fin 4)) bordaSWF := by
  intro hI
  have h := hI (fun h => natPref (KrepsBordaFirst h)) (fun _ => natPref_rational _)
    (fun h => natPref (KrepsBordaSecond h)) (fun _ => natPref_rational _)
    0 1 kreps_borda_pair_agreement
  exact kreps_borda_reversal.1.2 (h.1.mpr kreps_borda_reversal.2.1)

/-- Bob's printed bet has expected net gain 100 under his probability of natural down. -/
theorem pillow_bob_expected_gain : (1 / 5 : ℝ) * (-100) + (4 / 5) * 150 = 100 := by
  norm_num

/-- Joe's printed bet has expected net gain 25 under his probability of natural down. -/
theorem pillow_joe_expected_gain : (9 / 10 : ℝ) * 50 + (1 / 10) * (-200) = 25 := by
  norm_num

/-- In either realized state the joint monetary loss equals the pillow replacement cost. -/
theorem pillow_realized_cost : (-100 : ℝ) + 50 = -50 ∧ (150 : ℝ) + (-200) = -50 := by
  norm_num

/-- A sequential dictatorship need not satisfy the one-direction axiom literally printed. -/
theorem sequential_not_printedIIA :
    ¬PrintedIIA (lexRel (n := 2) (X := Fin 2)) := by
  let p : Profile (Fin 2) (Fin 2) := fun h => natPref (![![1, 1], ![0, 1]] h)
  let q : Profile (Fin 2) (Fin 2) := fun h => natPref (![![1, 0], ![0, 1]] h)
  intro hI
  have he := hI p (fun _ => natPref_rational _) q (fun _ => natPref_rational _) 0 1
    (by intro h; fin_cases h <;> norm_num [p, q, natPref])
  have hq : lexRel q 0 1 := by
    intro h hh
    fin_cases h
    · norm_num [q, natPref]
    · have hbad := hh 0 (by decide)
      norm_num [q, natPref, Indifferent] at hbad
  have hp := he.mpr hq
  have hbad := hp 1 (by
    intro j hj
    have : j = 0 := by omega
    subst this
    norm_num [p, natPref, Indifferent])
  norm_num [p, natPref] at hbad

end Kreps.SocialChoiceEfficiency
