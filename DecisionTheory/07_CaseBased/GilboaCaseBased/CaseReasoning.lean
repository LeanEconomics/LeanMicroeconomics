/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.TheoremTen

/-!
# Classification from cases, and violations of Combination

Gilboa, sections 19.3 and 19.4 (pp. 247-250). For a prediction with two outcomes, from past cases
with the same two outcomes, Theorem 10 gives a sum over the cases. The text concludes that the
prediction compares the total similarity of the cases with one outcome to that of the cases with
the other. This needs more than the axioms: exchanging the two outcomes in all cases must reverse
the ranking. The module proves the conclusion with this added condition and shows that it fails
without it. It then gives examples for the two classes of violations of Combination: a reasoner who
learns the similarity function from the data, and one who looks for a trend.
-/

namespace Gilboa.CaseBased

variable {Z : Type*}

/-- Exchange the outcome of a case. -/
def swapOutcome (e : Z × Bool) : Z × Bool := (e.1, !e.2)

/-- Total similarity of the cases in a database that have a given outcome. -/
noncomputable def outcomeWeight (s : Z → ℝ) (y : Bool) (I : Database (Z × Bool)) : ℝ :=
  total (fun e => if e.2 = y then s e.1 else 0) I

/-- **The physician's prediction** (Gilboa, p. 248). The two alternatives are the two outcomes and a
case is a patient with an outcome. If the rankings satisfy A1 to A4, exchanging the outcomes of all
cases reverses the ranking, and a single case never speaks against its own outcome, then there is a
similarity function such that an outcome is at least as likely as the other one exactly when the
past cases with this outcome have at least the total similarity of the cases with the other. -/
theorem claim_19_3_physician {r : RankingFamily Bool (Z × Bool)} (h1 : OrderAxiom r)
    (h2 : CombinationAxiom r) (h3 : ArchimedeanAxiom r) (h4 : DiversityAxiom r)
    (hswap : ∀ I a b, r I a b ↔ r (I.mapDomain swapOutcome) (!a) (!b))
    (hown : ∀ z, r (Finsupp.single (z, true) 1) true false) :
    ∃ s : Z → ℝ, (∀ z, 0 ≤ s z) ∧
      ∀ I a b, r I a b ↔ outcomeWeight s b I ≤ outcomeWeight s a I := by
  have hl := listDiversity_of_diversity h1 h4
  obtain ⟨E, hE⟩ := hl [true, false] (by simp) (by simp)
  obtain ⟨F, hF⟩ := hl [false, true] (by simp) (by simp)
  have hE' : StrictAt r E true false := by simpa using hE
  have hF' : StrictAt r F false true := by simpa using hF
  obtain ⟨t, ht⟩ := pair_exists h1 h2 h3 hE' hF'
  have hmap : ∀ I : Database (Z × Bool),
      total t (I.mapDomain swapOutcome) = total (fun e => t (swapOutcome e)) I := fun I =>
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)
  have ht' : RepresentsPair (fun e => t (swapOutcome e)) r false true := by
    intro I
    rw [← hmap, hswap I false true, hswap I true false]
    exact ht _
  obtain ⟨l, hl0, hlt⟩ := pair_unique (pair_neg ht') ht hE' hF'
  have hinv : ∀ e : Z × Bool, swapOutcome (swapOutcome e) = e := fun e => by simp [swapOutcome]
  have hl1 : l = 1 := by
    have hne : ∃ e, t e ≠ 0 := by
      by_contra hc
      push Not at hc
      have h5 := (pair_strict ht E).mp hE'
      simp [total, hc] at h5
    obtain ⟨e, he⟩ := hne
    have h5 := hlt e
    have h6 := hlt (swapOutcome e)
    rw [hinv] at h6
    have h7 : (l * l - 1) * t e = 0 := by
      rw [h6] at h5
      linarith
    have h8 := (mul_eq_zero.mp h7).resolve_right he
    nlinarith
  have hanti : ∀ z, t (z, false) = -t (z, true) := by
    intro z
    have h5 := hlt (z, false)
    rw [hl1] at h5
    simpa [swapOutcome] using h5
  have hdiff : ∀ I, outcomeWeight (fun z => t (z, true)) true I -
      outcomeWeight (fun z => t (z, true)) false I = total t I := by
    intro I
    rw [outcomeWeight, outcomeWeight, ← total_sub_fun]
    congr 1
    funext e
    obtain ⟨z, y⟩ := e
    cases y <;> simp [hanti]
  refine ⟨fun z => t (z, true), fun z => ?_, fun I a b => ?_⟩
  · simpa using (ht _).1.mp (hown z)
  · have hrefl : ∀ c, r I c c := Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1
    have h5 := hdiff I
    cases a <;> cases b
    · simpa using hrefl false
    · rw [(ht I).2]
      constructor <;> intro h <;> linarith
    · rw [(ht I).1]
      constructor <;> intro h <;> linarith
    · simpa using hrefl true

/-- The conditions of `claim_19_3_physician` hold for the rankings by the number of cases with each
outcome. -/
theorem claim_19_3_physician_instance :
    ∃ r : RankingFamily Bool (Unit × Bool), OrderAxiom r ∧ CombinationAxiom r ∧
      ArchimedeanAxiom r ∧ DiversityAxiom r ∧
      (∀ I a b, r I a b ↔ r (I.mapDomain swapOutcome) (!a) (!b)) ∧
        ∀ z, r (Finsupp.single (z, true) 1) true false := by
  let v : Bool → Unit × Bool → ℝ := fun a e => if e.2 = a then 1 else 0
  have hd : Diversified v := by
    rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h ((), a)
    simp only [v, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_10 (matrixRanking v)).mpr
    ⟨v, hd, represents_matrixRanking v⟩
  have hmap : ∀ (I : Database (Unit × Bool)) a,
      total (v (!a)) (I.mapDomain swapOutcome) = total (v a) I := by
    intro I a
    rw [total, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [v, swapOutcome]
  refine ⟨matrixRanking v, h1, h2, h3, h4, fun I a b => ?_, fun z => ?_⟩
  · change _ ↔ total _ _ ≤ total _ _
    rw [hmap, hmap]
    rfl
  · change total _ _ ≤ total _ _
    simp [v]

/-- **The axioms alone do not give a similarity function** (Gilboa, p. 248). When a case with a bad
outcome counts twice as much as a case with a good one, A1 to A4 hold, but no function of the
patient alone gives the ranking by total similarity. -/
theorem claim_19_3_physician_needs_symmetry :
    ∃ r : RankingFamily Bool (Unit × Bool), OrderAxiom r ∧ CombinationAxiom r ∧
      ArchimedeanAxiom r ∧ DiversityAxiom r ∧
        ¬ ∃ s : Unit → ℝ, ∀ I a b, r I a b ↔ outcomeWeight s b I ≤ outcomeWeight s a I := by
  let v : Bool → Unit × Bool → ℝ := fun a e => if e.2 = a then (if a then 1 else 2) else 0
  have hd : Diversified v := by
    rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h ((), a)
    simp only [v, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
    cases a <;> norm_num at h1
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_10 (matrixRanking v)).mpr
    ⟨v, hd, represents_matrixRanking v⟩
  refine ⟨matrixRanking v, h1, h2, h3, h4, ?_⟩
  rintro ⟨s, hs⟩
  have h5 := (hs (Finsupp.single ((), true) 1 + Finsupp.single ((), false) 1) true false).mpr
    (by simp [outcomeWeight])
  change total _ _ ≤ total _ _ at h5
  norm_num [v] at h5

/-- The co-movement of the two coordinates in a database of points: the sample covariance times
the square of the number of points. -/
noncomputable def trendIndex (I : Database (ℝ × ℝ)) : ℝ :=
  total (fun _ => 1) I * total (fun e => e.1 * e.2) I -
    total (fun e => e.1) I * total (fun e => e.2) I

/-- The rankings of a reasoner who looks for a trend: a rising trend (`true`) is at least as likely
as a falling one when the co-movement is not negative, and conversely. -/
def trendRanking : RankingFamily Bool (ℝ × ℝ) :=
  fun I a b =>
    (if b then trendIndex I else -trendIndex I) ≤ if a then trendIndex I else -trendIndex I

/-- **Trends violate Combination** (Gilboa, p. 249). Every single observation leaves the two trends
equally likely, but two observations together can show a rising trend. The rankings satisfy A1 and
violate Combination. -/
theorem claim_19_4_trend :
    OrderAxiom trendRanking ∧
      (∀ (e : ℝ × ℝ) (n : ℕ) (a b : Bool), trendRanking (Finsupp.single e n) a b) ∧
      StrictAt trendRanking (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) true false ∧
        ¬ CombinationAxiom trendRanking := by
  have hsingle : ∀ (e : ℝ × ℝ) (n : ℕ), trendIndex (Finsupp.single e n) = 0 := by
    intro e n
    simp only [trendIndex, total_single]
    ring
  have hone : ∀ (e : ℝ × ℝ) (n : ℕ) (a b : Bool), trendRanking (Finsupp.single e n) a b := by
    intro e n a b
    simp [trendRanking, hsingle]
  have htwo : trendIndex (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) = 1 := by
    simp only [trendIndex, total_add, total_single]
    norm_num
  have hstrict : StrictAt trendRanking (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)
      true false := by
    constructor
    · simp only [trendRanking, htwo]; norm_num
    · simp only [trendRanking, htwo]; norm_num
  exact ⟨fun I => ⟨fun a b => le_total _ _, fun a b c h h' => h'.trans h⟩, hone, hstrict,
    fun h => hstrict.2 ((h _ _ false true).1 (hone _ _ _ _) (hone _ _ _ _))⟩

/-- A case with two binary features and a binary outcome. -/
abbrev FeatureCase := Bool × Bool × Bool

/-- One of the two features of a case. -/
def caseFeature (j : Bool) (e : FeatureCase) : Bool := if j then e.1 else e.2.1

/-- How often a feature agrees with the outcome in a database. -/
noncomputable def featureFit (j : Bool) (I : Database FeatureCase) : ℝ :=
  total (fun e => if caseFeature j e = e.2.2 then 1 else 0) I

/-- The number of cases with an outcome among those that share a feature with a new case that has
both features. -/
noncomputable def featureVotes (j y : Bool) (I : Database FeatureCase) : ℝ :=
  total (fun e => if caseFeature j e = true ∧ e.2.2 = y then 1 else 0) I

/-- The feature that a reasoner learns from a database: the first one, unless the second one fits
strictly better. -/
noncomputable def learnedFeature (I : Database FeatureCase) : Bool :=
  open Classical in if featureFit false I ≤ featureFit true I then true else false

/-- The rankings of the two outcomes by a similarity function that is itself learned from the
database (second-order induction). -/
def learnedRanking : RankingFamily Bool FeatureCase :=
  fun I a b => featureVotes (learnedFeature I) b I ≤ featureVotes (learnedFeature I) a I

/-- With a fixed feature the rankings satisfy Combination. -/
theorem claim_19_4_fixed_similarity (j : Bool) :
    CombinationAxiom fun I a b => featureVotes j b I ≤ featureVotes j a I :=
  claim_19_1_combination (v := fun y e => if caseFeature j e = true ∧ e.2.2 = y then 1 else 0)
    fun _ _ _ => Iff.rfl

/-- The first database of the example. -/
noncomputable def learnedFirst : Database FeatureCase :=
  Finsupp.single (true, false, true) 1 + Finsupp.single (false, true, false) 3

/-- The second database of the example. -/
noncomputable def learnedSecond : Database FeatureCase :=
  Finsupp.single (true, false, false) 2 + Finsupp.single (false, true, true) 1

/-- The features learned in the example: the first one from the first database and from the union,
the second one from the second database. -/
theorem learnedFeature_values : learnedFeature learnedFirst = true ∧
    learnedFeature learnedSecond = false ∧
      learnedFeature (learnedFirst + learnedSecond) = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [learnedFeature, featureFit, learnedFirst, learnedSecond, caseFeature]

/-- **Learning the similarity function violates Combination** (Gilboa, p. 249). Each of the two
databases makes the outcome `true` strictly more likely, but their union makes it strictly less
likely, because the union is read with the feature learned from the first database. -/
theorem claim_19_4_learned_similarity :
    OrderAxiom learnedRanking ∧ StrictAt learnedRanking learnedFirst true false ∧
      StrictAt learnedRanking learnedSecond true false ∧
        StrictAt learnedRanking (learnedFirst + learnedSecond) false true ∧
          ¬ CombinationAxiom learnedRanking := by
  obtain ⟨h1, h2, h3⟩ := learnedFeature_values
  have s1 : StrictAt learnedRanking learnedFirst true false := by
    constructor <;> simp only [learnedRanking, h1] <;>
      norm_num [featureVotes, learnedFirst, caseFeature]
  have s2 : StrictAt learnedRanking learnedSecond true false := by
    constructor <;> simp only [learnedRanking, h2] <;>
      norm_num [featureVotes, learnedSecond, caseFeature]
  have s3 : StrictAt learnedRanking (learnedFirst + learnedSecond) false true := by
    constructor <;> simp only [learnedRanking, h3] <;>
      norm_num [featureVotes, learnedFirst, learnedSecond, caseFeature]
  exact ⟨fun I => ⟨fun a b => le_total _ _, fun a b c h h' => h'.trans h⟩, s1, s2, s3,
    fun h => s3.2 ((h _ _ _ _).1 s1.1 s2.1)⟩

end Gilboa.CaseBased
