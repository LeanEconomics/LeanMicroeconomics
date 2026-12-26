/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.CaseReasoning
import GilboaCaseBased.SimilarityFrequencies
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Empirical similarity

Gilboa, section 20.4 (pp. 257-259). The empirical similarity is the member of a parametrised family
of similarity functions that gives the best predictions of each case in the database from the
others. The text says that the minimising vector of weights is well defined. For its own example,
the exponential of a weighted Euclidean distance, a minimiser over all nonnegative weights need not
exist; it exists over every nonempty compact set of weights. The module also shows that prediction
with a similarity function learned from the data violates the Concatenation axiom.
-/

namespace Gilboa.CaseBased

/-- The weighted Euclidean distance (Gilboa, p. 258). -/
noncomputable def weightedDistance {m : ℕ} (w : Fin m → ℝ) (x x' : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j, w j * (x j - x' j) ^ 2)

/-- The similarity function with weights `w` (Gilboa, p. 258). -/
noncomputable def exponentialSimilarity {m : ℕ} (w : Fin m → ℝ) (x x' : Fin m → ℝ) : ℝ :=
  Real.exp (-weightedDistance w x x')

/-- The prediction of one case in the database from the other cases (Gilboa, p. 258). -/
noncomputable def leaveOneOut {n m : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ) (w : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, exponentialSimilarity w (x j) (x i) * y j) /
    ∑ j ∈ Finset.univ.erase i, exponentialSimilarity w (x j) (x i)

/-- The sum of squared errors of these predictions (Gilboa, p. 258). -/
noncomputable def similaritySSE {n m : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (w : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - leaveOneOut x y w i) ^ 2

/-- With at least two cases the sum of squared errors is a continuous function of the weights. -/
theorem similaritySSE_continuous {n m : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin m → ℝ) (y : Fin n → ℝ) :
    Continuous (similaritySSE x y) := by
  have h1 : ∀ i j, Continuous fun w : Fin m → ℝ => exponentialSimilarity w (x j) (x i) := by
    intro i j
    unfold exponentialSimilarity weightedDistance
    fun_prop
  refine continuous_finsetSum _ fun i _ => (continuous_const.sub (Continuous.div ?_ ?_ ?_)).pow 2
  · exact continuous_finsetSum _ fun j _ => (h1 i j).mul continuous_const
  · exact continuous_finsetSum _ fun j _ => h1 i j
  · intro w
    refine (Finset.sum_pos (fun j _ => Real.exp_pos _) ?_).ne'
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega

/-- **The empirical similarity exists on compact sets of weights.** With at least two cases the sum
of squared errors has a minimiser over every nonempty compact set, for instance over all weights
between zero and a fixed bound. -/
theorem claim_20_4_minimizer_compact {n m : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin m → ℝ)
    (y : Fin n → ℝ) {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ w ∈ K, ∀ u ∈ K, similaritySSE x y w ≤ similaritySSE x y u := by
  obtain ⟨w, hw, h⟩ := hK.exists_isMinOn hne (similaritySSE_continuous hn x y).continuousOn
  exact ⟨w, hw, fun u hu => h hu⟩

/-- Four cases with one characteristic: two copies of each of two points. -/
def twinPoints (i : Fin 4) (_ : Fin 1) : ℝ := ![0, 0, 1, 1] i

/-- The outcome of each case equals its characteristic. -/
def twinOutcomes (i : Fin 4) : ℝ := ![0, 0, 1, 1] i

/-- The sum of squared errors in the example with twins. -/
theorem twin_sse (w : Fin 1 → ℝ) : similaritySSE twinPoints twinOutcomes w =
    4 * (2 * Real.exp (-Real.sqrt (w 0)) / (1 + 2 * Real.exp (-Real.sqrt (w 0)))) ^ 2 := by
  have hs : ∀ i j : Fin 4, exponentialSimilarity w (twinPoints j) (twinPoints i) =
      if twinPoints j 0 = twinPoints i 0 then 1 else Real.exp (-Real.sqrt (w 0)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [exponentialSimilarity, weightedDistance, twinPoints]
  have he : ∀ i : Fin 4, ∀ f : Fin 4 → ℝ,
      ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i := by
    intro i f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
    ring
  have h0 := Real.exp_pos (-Real.sqrt (w 0))
  set e := Real.exp (-Real.sqrt (w 0)) with hedef
  have h1 : 1 + 2 * e ≠ 0 := by positivity
  simp only [similaritySSE, leaveOneOut, he, hs, Fin.sum_univ_four, twinPoints, twinOutcomes,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  rw [show 2 + e + e - 1 = 1 + 2 * e by ring, show e + e + 1 = 1 + 2 * e by ring]
  field_simp
  ring

/-- **A best similarity function need not exist** (Gilboa, p. 258). In the example with twins a
larger weight always gives smaller errors, so no vector of nonnegative weights minimises the sum
of squared errors. -/
theorem claim_20_4_minimizer_printed_false :
    ¬ ∃ w : Fin 1 → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ u : Fin 1 → ℝ, (∀ j, 0 ≤ u j) →
        similaritySSE twinPoints twinOutcomes w ≤ similaritySSE twinPoints twinOutcomes u := by
  rintro ⟨w, hw, h⟩
  have h1 := h (fun j => w j + 1) fun j => by linarith [hw j]
  rw [twin_sse, twin_sse] at h1
  have h2 : Real.exp (-Real.sqrt (w 0 + 1)) < Real.exp (-Real.sqrt (w 0)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (Real.sqrt_lt_sqrt (hw 0) (by linarith)))
  have h3 := Real.exp_pos (-Real.sqrt (w 0 + 1))
  set a := Real.exp (-Real.sqrt (w 0))
  set b := Real.exp (-Real.sqrt (w 0 + 1))
  have h4 : 2 * b / (1 + 2 * b) < 2 * a / (1 + 2 * a) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h5 : 0 ≤ 2 * b / (1 + 2 * b) := by positivity
  nlinarith [mul_self_lt_mul_self h5 h4]

/-- The predicted probability of the outcome `true` for a new case, with the feature learned from
the database as in `learnedRanking`. -/
noncomputable def learnedProbability (I : Database FeatureCase) : ℝ :=
  featureVotes (learnedFeature I) true I /
    (featureVotes (learnedFeature I) true I + featureVotes (learnedFeature I) false I)

/-- **Learning the similarity function violates Concatenation** (Gilboa, p. 259). Two databases
each give probability one to an outcome, and their union gives it probability one third, which is
not between the two. -/
theorem claim_20_4_learned_similarity :
    learnedProbability learnedFirst = 1 ∧ learnedProbability learnedSecond = 1 ∧
      learnedProbability (learnedFirst + learnedSecond) = 1 / 3 ∧
        ¬ ∃ l : ℝ, 0 < l ∧ l < 1 ∧ learnedProbability (learnedFirst + learnedSecond) =
          l * learnedProbability learnedFirst + (1 - l) * learnedProbability learnedSecond := by
  obtain ⟨h1, h2, h3⟩ := learnedFeature_values
  have e1 : learnedProbability learnedFirst = 1 := by
    rw [learnedProbability, h1]
    norm_num [featureVotes, learnedFirst, caseFeature]
  have e2 : learnedProbability learnedSecond = 1 := by
    rw [learnedProbability, h2]
    norm_num [featureVotes, learnedSecond, caseFeature]
  have e3 : learnedProbability (learnedFirst + learnedSecond) = 1 / 3 := by
    rw [learnedProbability, h3]
    norm_num [featureVotes, learnedFirst, learnedSecond, caseFeature]
  refine ⟨e1, e2, e3, ?_⟩
  rintro ⟨l, _, _, h⟩
  rw [e1, e2, e3] at h
  linarith

end Gilboa.CaseBased
