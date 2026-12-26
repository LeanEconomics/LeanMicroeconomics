/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.TheoremTen
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Empirical frequencies, kernel classification and maximum likelihood

Gilboa, section 19.2 (pp. 244-246), Examples A, C and D. Each technique ranks alternatives by a sum
over the cases, as in (27). Ranking by empirical frequency satisfies all four axioms for every set
of outcomes. Kernel classification does so exactly when the similarity to the new point is not
identically zero. Maximum likelihood satisfies A1 to A3 when all densities are positive; it need
not satisfy A4 (see `KernelEstimation` for the mean of a normal distribution), and without
positivity A2 and A3 can fail as well.
-/

namespace Gilboa.CaseBased

variable {A X Z : Type*}

/-- The matrix of **Example A** (Gilboa, p. 244): the indicator that the observation is the
alternative. -/
def frequencyMatrix [DecidableEq X] (a x : X) : ℝ := if x = a then 1 else 0

/-- The relative frequency of an outcome in a database. -/
noncomputable def relativeFrequency (I : Database X) (a : X) : ℝ :=
  (I a : ℝ) / I.sum fun _ n => (n : ℝ)

/-- The sum of the indicators over a database is the number of occurrences. -/
theorem total_frequencyMatrix [DecidableEq X] (I : Database X) (a : X) :
    total (frequencyMatrix a) I = I a := by
  rw [total, Finsupp.sum_eq_single a]
  · simp [frequencyMatrix]
  · intro x _ hx
    simp [frequencyMatrix, hx]
  · simp

/-- **Example A** (Gilboa, p. 244): ranking the outcomes by relative frequency is the special
case of (27) with the indicator matrix. -/
theorem claim_19_2_empirical_frequency [DecidableEq X] :
    RepresentsRankings frequencyMatrix
      fun (I : Database X) a b => relativeFrequency I b ≤ relativeFrequency I a := by
  intro I a b
  rw [total_frequencyMatrix, total_frequencyMatrix]
  rcases (show 0 ≤ I.sum fun _ n => (n : ℝ) from
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).lt_or_eq with h | h
  · exact div_le_div_iff_of_pos_right h
  · have h0 : ∀ x, (I x : ℝ) = 0 := by
      intro x
      by_cases hx : x ∈ I.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).mp h.symm x hx
      · simpa using hx
    simp [relativeFrequency, h0]

/-- The indicator matrix is diversified. -/
theorem frequencyMatrix_diversified [DecidableEq X] :
    Diversified (frequencyMatrix : X → X → ℝ) := by
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
  have h1 := h a
  simp only [frequencyMatrix, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero] at h1
  linarith

/-- Ranking by relative frequency satisfies A1 to A4, for every set of outcomes. -/
theorem claim_19_2_empirical_frequency_axioms (X : Type*) :
    let r : RankingFamily X X := fun I a b => relativeFrequency I b ≤ relativeFrequency I a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  classical
  exact (theorem_10 _).mpr
    ⟨frequencyMatrix, frequencyMatrix_diversified, claim_19_2_empirical_frequency⟩

/-- **Kernel classification**, Example C (Gilboa, p. 245): the index of a class for a new point is
the total similarity of the new point to the examples of that class. -/
def classIndex [DecidableEq A] (s : Z → Z → ℝ) (w : Z) (l : List (Z × A)) (a : A) : ℝ :=
  ((l.filter fun e => e.2 = a).map fun e => s w e.1).sum

/-- The matrix of Example C (Gilboa, p. 246). -/
def classMatrix [DecidableEq A] (s : Z → Z → ℝ) (w : Z) (a : A) (e : Z × A) : ℝ :=
  s w e.1 * if e.2 = a then 1 else 0

/-- **Example C** (Gilboa, p. 246): the class index is the sum of the matrix over the examples, so
that (27) becomes kernel classification. -/
theorem claim_19_2_kernel_classification [DecidableEq A] (s : Z → Z → ℝ) (w : Z)
    (l : List (Z × A)) (a : A) :
    classIndex s w l a = total (classMatrix s w a) (countVector l) := by
  rw [total_countVector]
  induction l with
  | nil => simp [classIndex]
  | cons e l ih =>
    rw [classIndex] at ih
    by_cases h : e.2 = a <;> simp [classIndex, classMatrix, h, ih]

/-- The chosen class is one that is ranked weakly above every other class. -/
theorem claim_19_2_classification_argmax [DecidableEq A] (s : Z → Z → ℝ) (w : Z)
    (l : List (Z × A)) (a : A) :
    (∀ b, classIndex s w l b ≤ classIndex s w l a) ↔
      ∀ b, matrixRanking (classMatrix s w) (countVector l) a b := by
  simp only [claim_19_2_kernel_classification]
  rfl

/-- **Example C and Diversity.** With at least two classes and a nonnegative similarity, the
matrix of kernel classification is diversified, so that A1 to A4 hold, exactly when the new point
has a positive similarity to some point. -/
theorem claim_19_2_classification_diversity [DecidableEq A] [Nontrivial A] {s : Z → Z → ℝ}
    (hs : ∀ w z, 0 ≤ s w z) (w : Z) :
    DiversityAxiom (matrixRanking (classMatrix (A := A) s w)) ↔ ∃ z, 0 < s w z := by
  rw [claim_19_1_diversity_iff (represents_matrixRanking _)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    refine diversified_two h hab.symm fun e => ?_
    have h1 : s w e.1 = 0 := le_antisymm (hc _) (hs _ _)
    simp [classMatrix, h1]
  · rintro ⟨z, hz⟩ ⟨a, b, c, d, l, m, t, hb, hc, hd, _, h⟩
    have h1 := h (z, a)
    simp only [classMatrix, hb.symm, hc.symm, hd.symm, ↓reduceIte, mul_zero, add_zero,
      mul_one] at h1
    linarith

/-- The likelihood of a parameter given a database (Gilboa, p. 246). -/
noncomputable def likelihood (f : X → A → ℝ) (I : Database X) (a : A) : ℝ :=
  I.prod fun x n => f x a ^ n

/-- Maximum likelihood extended to a ranking of all parameters (Gilboa, p. 246). -/
def likelihoodRanking (f : X → A → ℝ) : RankingFamily A X :=
  fun I a b => likelihood f I b ≤ likelihood f I a

/-- The likelihood of a sample is the product of the densities of its elements. -/
theorem likelihood_countVector (f : X → A → ℝ) (l : List X) (a : A) :
    likelihood f (countVector l) a = (l.map fun x => f x a).prod := by
  classical
  induction l with
  | nil => simp [likelihood, countVector]
  | cons y l ih =>
    have h : countVector (y :: l) = Finsupp.single y 1 + countVector l := by simp [countVector]
    rw [h, likelihood, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), pow_one, List.map_cons, List.prod_cons, ← ih]
    rfl

/-- **Example D** (Gilboa, p. 246): with positive densities the likelihood ranking is the special
case of (27) with the logarithm of the density. Positivity is needed; see
`claim_19_2_likelihood_zero_density`. -/
theorem claim_19_2_maximum_likelihood {f : X → A → ℝ} (hf : ∀ x a, 0 < f x a) :
    RepresentsRankings (fun a x => Real.log (f x a)) (likelihoodRanking f) := by
  have hpos : ∀ I a, 0 < likelihood f I a := fun I a =>
    Finset.prod_pos fun x _ => pow_pos (hf x a) _
  have hlog : ∀ I a, Real.log (likelihood f I a) = total (fun x => Real.log (f x a)) I := by
    intro I a
    rw [likelihood, Finsupp.prod, Real.log_prod fun x _ => (pow_pos (hf x a) _).ne']
    exact Finset.sum_congr rfl fun x _ => Real.log_pow _ _
  intro I a b
  rw [← hlog, ← hlog, Real.log_le_log_iff (hpos I b) (hpos I a)]
  rfl

/-- With positive densities the likelihood ranking satisfies A1, A2 and A3. -/
theorem claim_19_2_likelihood_axioms {f : X → A → ℝ} (hf : ∀ x a, 0 < f x a) :
    OrderAxiom (likelihoodRanking f) ∧ CombinationAxiom (likelihoodRanking f) ∧
      ArchimedeanAxiom (likelihoodRanking f) :=
  ⟨claim_19_1_order (claim_19_2_maximum_likelihood hf),
    claim_19_1_combination (claim_19_2_maximum_likelihood hf),
    claim_19_1_archimedean (claim_19_2_maximum_likelihood hf)⟩

/-- A statistical model on `n` outcomes with `n` parameters: under parameter `a` the outcome `a` is
twice as likely as each other outcome. -/
noncomputable def peakedModel (n : ℕ) (x a : Fin n) : ℝ :=
  (if x = a then 2 else 1) / (n + 1)

/-- The peaked model consists of probability distributions with positive weights. -/
theorem peakedModel_distribution (n : ℕ) (a : Fin n) :
    (∀ x, 0 < peakedModel n x a) ∧ ∑ x, peakedModel n x a = 1 := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun x => div_pos (by split_ifs <;> norm_num) h0, ?_⟩
  have h1 : ∀ x : Fin n, peakedModel n x a = ((if x = a then 1 else 0) + 1) / (n + 1) := by
    intro x
    rw [peakedModel]
    split_ifs <;> norm_num
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [add_comm, div_self h0.ne']

/-- For the peaked model maximum likelihood satisfies all four axioms. -/
theorem claim_19_2_likelihood_diverse (n : ℕ) :
    OrderAxiom (likelihoodRanking (peakedModel n)) ∧
      CombinationAxiom (likelihoodRanking (peakedModel n)) ∧
      ArchimedeanAxiom (likelihoodRanking (peakedModel n)) ∧
      DiversityAxiom (likelihoodRanking (peakedModel n)) := by
  have hf : ∀ x a, 0 < peakedModel n x a := fun x a => (peakedModel_distribution n a).1 x
  refine (theorem_10 _).mpr ⟨_, ?_, claim_19_2_maximum_likelihood hf⟩
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, h⟩
  have h1 := h a
  have h0 : (0 : ℝ) < n + 1 := by positivity
  simp only [peakedModel, hb.symm, hc.symm, hd.symm, ↓reduceIte] at h1
  rw [← add_mul, ← add_mul, hsum, one_mul] at h1
  exact absurd h1 (not_le.mpr (Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_right (by norm_num) h0)))

/-- A model with three outcomes and two parameters, in which each parameter excludes an outcome
that the other one allows. -/
noncomputable def excludingModel (x : Fin 3) (a : Bool) : ℝ :=
  if a then ![2 / 3, 1 / 3, 0] x else ![1 / 3, 0, 2 / 3] x

/-- The excluding model consists of probability distributions. -/
theorem excludingModel_distribution (a : Bool) :
    (∀ x, 0 ≤ excludingModel x a) ∧ ∑ x, excludingModel x a = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · cases a <;> fin_cases x <;> norm_num [excludingModel]
  · cases a <;> norm_num [excludingModel, Fin.sum_univ_three]

/-- **Example D fails when a density vanishes** (Gilboa, pp. 243 and 246). If one observation can
exclude a parameter, maximum likelihood violates the strict part of Combination and the
Archimedean axiom, so no matrix represents it through (27). -/
theorem claim_19_2_likelihood_zero_density :
    ¬ CombinationAxiom (likelihoodRanking excludingModel) ∧
      ¬ ArchimedeanAxiom (likelihoodRanking excludingModel) ∧
        ¬ ∃ v, RepresentsRankings v (likelihoodRanking excludingModel) := by
  have hval : ∀ (l : List (Fin 3)) (a : Bool),
      likelihood excludingModel (countVector l) a = (l.map fun x => excludingModel x a).prod :=
    fun l a => likelihood_countVector _ l a
  have hstrict : StrictAt (likelihoodRanking excludingModel) (countVector [0]) true false := by
    refine ⟨?_, ?_⟩
    · change likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel]
    · change ¬ likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel]
  have h2 : ¬ CombinationAxiom (likelihoodRanking excludingModel) := by
    intro h
    have h1 := (h (countVector [0]) (countVector [1, 2]) true false).2 hstrict (by
      change likelihood _ _ _ ≤ likelihood _ _ _
      rw [hval, hval]
      norm_num [excludingModel])
    refine h1.2 ?_
    change likelihood _ _ _ ≤ likelihood _ _ _
    rw [← claim_19_1_union, hval, hval]
    norm_num [excludingModel]
  refine ⟨h2, fun h => ?_, fun ⟨v, hv⟩ => h2 (claim_19_1_combination hv)⟩
  obtain ⟨l, _, hl⟩ := h (countVector [0]) (countVector [2]) true false hstrict
  refine hl.2 ?_
  have h3 : l • countVector [(0 : Fin 3)] = countVector (List.replicate l 0) := by
    simp [countVector]
  change likelihood _ _ _ ≤ likelihood _ _ _
  rw [h3, ← claim_19_1_union, hval, hval]
  have h5 : ((List.replicate l (0 : Fin 3) ++ [2]).map
      fun x => excludingModel x true).prod = 0 := by
    simp [excludingModel]
  rw [h5]
  refine List.prod_nonneg fun y hy => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact (excludingModel_distribution false).1 x

end Gilboa.CaseBased
