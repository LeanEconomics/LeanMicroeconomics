/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.FinitePrior
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hempel's paradox of confirmation

Gilboa, Section 12.2 (pp. 166-172). Each of finitely many objects is a raven or not and black or
not, and a state describes all of them. The module proves that the rule and its contrapositive are
the same event, computes the effect of an observation on the probability of the rule and says when
it is an increase, treats the red herring, repeated tests and the ornithologist, computes Good's
variation with the printed table and a version in which the rule is not vacuous, and gives an
example against Hempel's axiom.
-/

namespace Gilboa.StatesEvidence

/-- The status of an object: the first entry says whether it is a raven, the second whether it is
black. -/
abbrev ObjectStatus := Bool × Bool

/-- The event `C_i` that object `i` is not a counterexample: it is not a raven that is not black
(Gilboa, p. 167). -/
abbrev confirmsRule {A : Type*} (i : A) (s : A → ObjectStatus) : Prop := s i ≠ (true, false)

/-- The event `C` that all ravens are black (Gilboa, p. 168). -/
abbrev ravenRule {A : Type*} (s : A → ObjectStatus) : Prop := ∀ i, confirmsRule i s

/-- **Two formulations of one event** (Gilboa, pp. 166-168). The rule `C` holds in a state exactly
when all ravens are black, and exactly when all that is not black is not a raven. -/
theorem claim_12_2_2_contrapositive {A : Type*} (s : A → ObjectStatus) :
    (ravenRule s ↔ ∀ i, (s i).1 = true → (s i).2 = true) ∧
      (ravenRule s ↔ ∀ i, ¬ (s i).2 = true → ¬ (s i).1 = true) := by
  constructor <;>
  · refine forall_congr' fun i ↦ ?_
    unfold confirmsRule
    generalize s i = x
    revert x
    decide

theorem condProb_of_imp {S : Type*} [Fintype S] (P : Prior S) (C D : S → Prop) [DecidablePred C]
    [DecidablePred D] (h : ∀ s, C s → D s) : P.condProb C D = P.prob C / P.prob D := by
  rw [Prior.condProb, P.prior_prob_congr (B := C) fun s ↦ ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, h s h1⟩⟩]

/-- An implication of a theory, when observed, cannot lower the probability of the theory, and
raises it exactly when the theory has positive probability and the observation was not certain. -/
theorem claim_12_2_3_consequence {S : Type*} [Fintype S] (P : Prior S) (C D : S → Prop)
    [DecidablePred C] [DecidablePred D] (h : ∀ s, C s → D s) :
    P.prob C ≤ P.condProb C D ∧
      (P.prob C < P.condProb C D ↔ 0 < P.prob C ∧ P.prob D < 1) := by
  rw [condProb_of_imp P C D h]
  have hCD : P.prob C ≤ P.prob D := P.prior_prob_mono h
  have hC := P.prior_prob_nonneg C
  have hD := P.prior_prob_le_one D
  rcases hC.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hD0 : 0 < P.prob D := lt_of_lt_of_le h0 hCD
    refine ⟨(le_div_iff₀ hD0).2 (by nlinarith), ?_⟩
    rw [lt_div_iff₀ hD0]
    constructor
    · intro h1
      exact ⟨h0, by nlinarith⟩
    · rintro ⟨-, h1⟩
      nlinarith

/-- **What a confirming observation does** (Gilboa, p. 168). Observing that object `i` is not a
counterexample gives the rule the probability `P(C) / P(C_i)`, which is at least `P(C)`. It is
strictly larger if and only if `P(C_i) < 1` and the rule had positive probability before. -/
theorem claim_12_2_3_confirmation {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) :
    P.condProb ravenRule (confirmsRule i) = P.prob ravenRule / P.prob (confirmsRule i) ∧
      P.prob ravenRule ≤ P.condProb ravenRule (confirmsRule i) ∧
      (P.prob ravenRule < P.condProb ravenRule (confirmsRule i) ↔
        0 < P.prob ravenRule ∧ P.prob (confirmsRule i) < 1) :=
  ⟨condProb_of_imp P _ _ fun _ h ↦ h i, claim_12_2_3_consequence P _ _ fun _ h ↦ h i⟩

/-- **A counterexample refutes the rule** (Gilboa, p. 166). -/
theorem claim_12_2_1_refutation {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) :
    P.condProb ravenRule (fun s ↦ ¬ confirmsRule i s) = 0 := by
  have h : P.prob (fun s ↦ ravenRule s ∧ ¬ confirmsRule i s) = 0 := by
    rw [P.prior_prob_congr (B := fun _ ↦ ¬ True) fun s ↦ by
      simpa using fun h : ravenRule s ↦ h i, P.prior_prob_not, P.prior_prob_true, sub_self]
  rw [Prior.condProb, h, zero_div]

/-- **More ravens tested, stronger belief** (Gilboa, p. 166). The probability of the rule given that
the objects in a set are not counterexamples increases with the set. -/
theorem claim_12_2_1_more_tests {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) {T U : Finset A} (hTU : T ⊆ U) :
    P.condProb ravenRule (fun s ↦ ∀ i ∈ T, confirmsRule i s) ≤
      P.condProb ravenRule (fun s ↦ ∀ i ∈ U, confirmsRule i s) := by
  rw [condProb_of_imp P _ _ fun s h i _ ↦ h i, condProb_of_imp P _ _ fun s h i _ ↦ h i]
  have h1 : P.prob ravenRule ≤ P.prob fun s ↦ ∀ i ∈ U, confirmsRule i s :=
    P.prior_prob_mono fun s h i _ ↦ h i
  have h2 : (P.prob fun s ↦ ∀ i ∈ U, confirmsRule i s) ≤
      P.prob fun s ↦ ∀ i ∈ T, confirmsRule i s :=
    P.prior_prob_mono fun s h i hi ↦ h i (hTU hi)
  rcases (P.prior_prob_nonneg ravenRule).eq_or_lt with h0 | h0
  · rw [← h0, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left h0.le (lt_of_lt_of_le h0 h1) h2

/-- **The red herring** (Gilboa, pp. 168-169). If object `i` is known not to be a raven, then it is
known not to be a counterexample, and observing this leaves the probability of the rule as it
was. -/
theorem claim_12_2_4_red_herring {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : P.prob (fun s ↦ (s i).1 = true) = 0) :
    P.prob (confirmsRule i) = 1 ∧
      P.condProb ravenRule (confirmsRule i) = P.prob ravenRule := by
  have h1 : P.prob (confirmsRule i) = 1 := by
    have h2 := P.prior_prob_not (confirmsRule i)
    have h3 : P.prob (fun s ↦ ¬ confirmsRule i s) ≤ P.prob (fun s ↦ (s i).1 = true) :=
      P.prior_prob_mono fun s hs ↦ by
        have h4 : s i = (true, false) := not_not.1 hs
        rw [h4]
    have h5 := P.prior_prob_nonneg fun s ↦ ¬ confirmsRule i s
    linarith
  refine ⟨h1, ?_⟩
  rw [(claim_12_2_3_confirmation P i).1, h1, div_one]

/-- The belief after learning the event `B`. -/
noncomputable def updatedPrior {S : Type*} [Fintype S] (P : Prior S) (B : S → Prop)
    [DecidablePred B] (hB : 0 < P.prob B) : Prior S where
  weight s := (if B s then P.weight s else 0) / P.prob B
  weight_nonneg s := by
    refine div_nonneg ?_ hB.le
    split_ifs
    · exact P.weight_nonneg s
    · exact le_rfl
  weight_sum := by
    rw [← Finset.sum_div, ← P.prior_prob_eq_sum_ite, div_self hB.ne']

theorem updatedPrior_prob {S : Type*} [Fintype S] (P : Prior S) (B : S → Prop)
    [DecidablePred B] (hB : 0 < P.prob B) (D : S → Prop) [DecidablePred D] :
    (updatedPrior P B hB).prob D = P.condProb D B := by
  rw [Prior.condProb, Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : D s <;> by_cases h2 : B s <;> simp [updatedPrior, h1, h2]

/-- **Testing the same raven again** (Gilboa, p. 169). After observing `C_i`, the event `C_i` has
probability one, and observing it again does not change the probability of the rule. -/
theorem claim_12_2_4_same_raven_again {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : 0 < P.prob (confirmsRule i)) :
    (updatedPrior P (confirmsRule i) h).prob (confirmsRule i) = 1 ∧
      (updatedPrior P (confirmsRule i) h).condProb ravenRule (confirmsRule i) =
        (updatedPrior P (confirmsRule i) h).prob ravenRule := by
  have h1 : (updatedPrior P (confirmsRule i) h).prob (confirmsRule i) = 1 := by
    rw [updatedPrior_prob, condProb_of_imp P _ _ fun _ h ↦ h, div_self h.ne']
  refine ⟨h1, ?_⟩
  rw [(claim_12_2_3_confirmation _ i).1, h1, div_one]

/-- **The ornithologist** (Gilboa, p. 169). Take an object known not to be black. Learning that it
is not a raven raises the probability of the rule if and only if the rule was possible and the
object might have been a raven. So testing the contrapositive is not the problem. -/
theorem claim_12_2_4_ornithologist {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : 0 < P.prob fun s ↦ (s i).2 = false) :
    (updatedPrior P (fun s ↦ (s i).2 = false) h).prob ravenRule <
        (updatedPrior P (fun s ↦ (s i).2 = false) h).condProb ravenRule (confirmsRule i) ↔
      0 < P.prob (fun s ↦ ravenRule s ∧ (s i).2 = false) ∧
        0 < P.prob (fun s ↦ s i = (true, false)) := by
  rw [(claim_12_2_3_confirmation _ i).2.2, updatedPrior_prob, updatedPrior_prob, Prior.condProb,
    Prior.condProb, div_lt_one h, div_pos_iff_of_pos_right h]
  refine and_congr Iff.rfl ?_
  have h1 := P.prior_prob_split (fun s ↦ (s i).2 = false) (confirmsRule i)
  rw [P.prior_prob_congr (A := fun s ↦ (s i).2 = false ∧ confirmsRule i s)
    (B := fun s ↦ confirmsRule i s ∧ (s i).2 = false) fun s ↦ and_comm,
    P.prior_prob_congr (A := fun s ↦ (s i).2 = false ∧ ¬ confirmsRule i s)
    (B := fun s ↦ s i = (true, false)) fun s ↦ by
      unfold confirmsRule
      generalize s i = x
      revert x
      decide] at h1
  constructor <;> intro _ <;> linarith

/-- The prior of the point `f i` when `i` is drawn from `P`. -/
def imagePrior {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (P : Prior I) (f : I → S) :
    Prior S where
  weight s := P.prob fun i ↦ f i = s
  weight_nonneg s := P.prior_prob_nonneg _
  weight_sum := by
    simp only [Prior.prior_prob_eq_sum_ite]
    rw [Finset.sum_comm]
    simp [P.weight_sum]

theorem imagePrior_prob {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (P : Prior I)
    (f : I → S) (D : S → Prop) [DecidablePred D] :
    (imagePrior P f).prob D = P.prob fun i ↦ D (f i) := by
  rw [Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite]
  simp only [imagePrior, Prior.prior_prob_eq_sum_ite]
  calc ∑ s, (if D s then ∑ i, (if f i = s then P.weight i else 0) else 0) =
      ∑ s, ∑ i, if f i = s then (if D (f i) then P.weight i else 0) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : D s
        · simp only [h, ite_true]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : f i = s
          · subst h1
            simp [h]
          · simp [h1]
        · simp only [h, ite_false]
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
          by_cases h1 : f i = s
          · subst h1
            simp [h]
          · simp [h1]
    _ = _ := by
        rw [Finset.sum_comm]
        simp

/-- Good's prior (Gilboa, p. 170). The states of positive probability are: (black raven, red raven)
and (red raven, black raven), each with probability 1/4, and two red herrings, with probability
1/2. -/
noncomputable def goodPrior : Prior (Fin 2 → ObjectStatus) :=
  imagePrior
    (⟨![1 / 4, 1 / 4, 1 / 2], fun i ↦ by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_three]⟩ : Prior (Fin 3))
    ![![(true, true), (true, false)], ![(true, false), (true, true)],
      ![(false, false), (false, false)]]

theorem goodPrior_prob (D : (Fin 2 → ObjectStatus) → Prop) [DecidablePred D] :
    goodPrior.prob D = (if D ![(true, true), (true, false)] then 1 / 4 else 0) +
      (if D ![(true, false), (true, true)] then 1 / 4 else 0) +
      if D ![(false, false), (false, false)] then 1 / 2 else 0 := by
  rw [goodPrior, imagePrior_prob, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_three]
  rfl

/-- **Good's table** (Gilboa, p. 170): there are 16 states, and the three entries that are not blank
are 0.25, 0.25 and 0.50. -/
theorem claim_12_2_5_table :
    Fintype.card (Fin 2 → ObjectStatus) = 16 ∧
      goodPrior.weight ![(true, true), (true, false)] = 0.25 ∧
      goodPrior.weight ![(true, false), (true, true)] = 0.25 ∧
      goodPrior.weight ![(false, false), (false, false)] = 0.5 := by
  have h : ∀ s, goodPrior.weight s = goodPrior.prob fun t ↦ t = s := by
    intro s
    rw [Prior.prior_prob_eq_sum_ite]
    simp
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> rw [h, goodPrior_prob] <;>
    simp (decide := true) only [ite_true, ite_false] <;> norm_num

/-- **Good's variation** (Gilboa, pp. 170-171). The rule has prior probability 1/2; given only that
object 1 does not contradict it, the probability is 2/3; given that object 1 is a black raven, it
is 0; and it is already 0 given that object 1 is a raven. -/
theorem claim_12_2_5_good :
    goodPrior.prob ravenRule = 1 / 2 ∧
      goodPrior.condProb ravenRule (confirmsRule 0) = 2 / 3 ∧
      goodPrior.condProb ravenRule (fun s ↦ s 0 = (true, true)) = 0 ∧
      goodPrior.condProb ravenRule (fun s ↦ (s 0).1 = true) = 0 := by
  have h1 : ¬ ravenRule ![((true, true) : ObjectStatus), (true, false)] := by decide
  have h2 : ¬ ravenRule ![((true, false) : ObjectStatus), (true, true)] := by decide
  have h3 : ravenRule ![((false, false) : ObjectStatus), (false, false)] := by decide
  have h4 : confirmsRule 0 ![((true, true) : ObjectStatus), (true, false)] := by decide
  have h5 : ¬ confirmsRule 0 ![((true, false) : ObjectStatus), (true, true)] := by decide
  have h6 : confirmsRule 0 ![((false, false) : ObjectStatus), (false, false)] := by decide
  simp only [Prior.condProb, goodPrior_prob, h1, h2, h5]
  norm_num

/-- A version of Good's example with three objects (Gilboa, footnote 91, p. 170): with probability
1/2 one object is a black raven and two are red herrings, and with probability 1/2 two are black
ravens and one is a red raven; the position of the single object is random. -/
noncomputable def goodPriorThree : Prior (Fin 3 → ObjectStatus) :=
  imagePrior
    (⟨fun _ ↦ 1 / 6, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_succ]⟩ : Prior (Fin 6))
    ![![(true, true), (false, false), (false, false)],
      ![(false, false), (true, true), (false, false)],
      ![(false, false), (false, false), (true, true)],
      ![(true, false), (true, true), (true, true)],
      ![(true, true), (true, false), (true, true)],
      ![(true, true), (true, true), (true, false)]]

theorem goodPriorThree_prob (D : (Fin 3 → ObjectStatus) → Prop) [DecidablePred D] :
    goodPriorThree.prob D =
      (if D ![(true, true), (false, false), (false, false)] then 1 / 6 else 0) +
        (if D ![(false, false), (true, true), (false, false)] then 1 / 6 else 0) +
        (if D ![(false, false), (false, false), (true, true)] then 1 / 6 else 0) +
        (if D ![(true, false), (true, true), (true, true)] then 1 / 6 else 0) +
        (if D ![(true, true), (true, false), (true, true)] then 1 / 6 else 0) +
        if D ![(true, true), (true, true), (true, false)] then 1 / 6 else 0 := by
  rw [goodPriorThree, imagePrior_prob, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_six]
  rfl

/-- **The rule need not be vacuous** (Gilboa, footnote 91, p. 170). In this version there is a
raven in every state of positive probability. The rule has prior probability 1/2, it has 3/5 given
that object 1 is not a counterexample, and only 1/3 given that object 1 is a black raven. -/
theorem claim_12_2_5_not_vacuous :
    goodPriorThree.prob (fun s ↦ ∃ i, (s i).1 = true) = 1 ∧
      goodPriorThree.prob ravenRule = 1 / 2 ∧
      goodPriorThree.condProb ravenRule (confirmsRule 0) = 3 / 5 ∧
      goodPriorThree.condProb ravenRule (fun s ↦ s 0 = (true, true)) = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prior.condProb, goodPriorThree_prob] <;>
    simp (decide := true) only [ite_true, ite_false] <;> norm_num

/-- **Hempel's axiom fails for Bayesian updating** (Gilboa, pp. 171-172). There are a prior and
events `A ⊆ B` and `C` such that `C` raises the probability of `A` and lowers that of `B`. The
reason is the one in the text: `C` lowers the probability of `B \ A` by more than it raises that of
`A`. -/
theorem claim_12_2_6_hempel_axiom_fails :
    ∃ (P : Prior (Fin 3)) (A B C : Fin 3 → Prop) (_ : DecidablePred A) (_ : DecidablePred B)
      (_ : DecidablePred C), (∀ s, A s → B s) ∧ P.prob A < P.condProb A C ∧
        P.condProb B C < P.prob B ∧
        P.condProb (fun s ↦ B s ∧ ¬ A s) C < P.prob fun s ↦ B s ∧ ¬ A s := by
  refine ⟨⟨![1 / 4, 1 / 2, 1 / 4], fun i ↦ by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_three]⟩, fun s ↦ s = 0, fun s ↦ s ≠ 2, fun s ↦ s ≠ 1, inferInstance,
    inferInstance, inferInstance, by decide, ?_, ?_, ?_⟩ <;>
  simp only [Prior.condProb, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_three] <;>
  simp (decide := true) only [ite_true, ite_false, Matrix.cons_val] <;> norm_num

/-- **The decomposition behind the example** (Gilboa, p. 172). For `A ⊆ B` the change in the
probability of `B` is the sum of the changes for `A` and for `B \ A`. -/
theorem claim_12_2_6_decomposition {S : Type*} [Fintype S] (P : Prior S) (A B C : S → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (h : ∀ s, A s → B s) :
    P.condProb B C - P.prob B = (P.condProb A C - P.prob A) +
      (P.condProb (fun s ↦ B s ∧ ¬ A s) C - P.prob fun s ↦ B s ∧ ¬ A s) := by
  have h1 := P.prior_prob_split B A
  have h2 := P.prior_prob_split (fun s ↦ B s ∧ C s) A
  rw [P.prior_prob_congr (A := fun s ↦ B s ∧ A s) (B := A) fun s ↦
    ⟨fun h3 ↦ h3.2, fun h3 ↦ ⟨h s h3, h3⟩⟩] at h1
  rw [P.prior_prob_congr (A := fun s ↦ (B s ∧ C s) ∧ A s) (B := fun s ↦ A s ∧ C s) fun s ↦
    ⟨fun h3 ↦ ⟨h3.2, h3.1.2⟩, fun h3 ↦ ⟨⟨h s h3.1, h3.2⟩, h3.1⟩⟩,
    P.prior_prob_congr (A := fun s ↦ (B s ∧ C s) ∧ ¬ A s) (B := fun s ↦ (B s ∧ ¬ A s) ∧ C s)
    fun s ↦ and_right_comm] at h2
  simp only [Prior.condProb]
  rw [h1, h2]
  ring

end Gilboa.StatesEvidence
