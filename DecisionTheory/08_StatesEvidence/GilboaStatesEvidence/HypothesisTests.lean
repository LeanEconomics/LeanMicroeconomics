/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.FinitePrior
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypothesis tests and Bayesian beliefs

Gilboa, Section 6.3.6 (pp. 69-72), as far as it has mathematical content. A test of level `a` is a
rejection region whose probability under the null hypothesis is at most `a`. The module gives
evidence that rejects neither hypothesis, whichever is taken as the default; shows that a prior of
zero or one is never moved by evidence; and shows that the same evidence is compatible with a very
high posterior probability of guilt, the gap between an official declaration and a belief.
-/

namespace Gilboa.StatesEvidence

/-- The joint law of guilt (`true` is guilty) and the evidence, for the prior probability `g` of
guilt and the laws `P₁`, `P₀` of the evidence for guilty and innocent defendants. -/
def trialPrior {E : Type*} [Fintype E] (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) (P₁ P₀ : Prior E) :
    Prior (Bool × E) where
  weight s := bif s.1 then g * P₁.weight s.2 else (1 - g) * P₀.weight s.2
  weight_nonneg s := by
    rcases s with ⟨_ | _, e⟩
    · exact mul_nonneg (by linarith) (P₀.weight_nonneg e)
    · exact mul_nonneg h0 (P₁.weight_nonneg e)
  weight_sum := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← Finset.mul_sum,
      P₁.weight_sum, P₀.weight_sum]
    ring

/-- The posterior probability of guilt after the evidence `e`. -/
noncomputable def posteriorGuilt {E : Type*} [Fintype E] [DecidableEq E] (g : ℝ) (h0 : 0 ≤ g)
    (h1 : g ≤ 1) (P₁ P₀ : Prior E) (e : E) : ℝ :=
  (trialPrior g h0 h1 P₁ P₀).condProb (fun s ↦ s.1 = true) (fun s ↦ s.2 = e)

/-- **Bayes' rule in court** (Gilboa, p. 70). -/
theorem claim_6_3_6_posterior {E : Type*} [Fintype E] [DecidableEq E] {g : ℝ} (h0 : 0 ≤ g)
    (h1 : g ≤ 1) (P₁ P₀ : Prior E) (e : E) :
    posteriorGuilt g h0 h1 P₁ P₀ e =
      g * P₁.weight e / (g * P₁.weight e + (1 - g) * P₀.weight e) := by
  simp [posteriorGuilt, Prior.condProb, Prior.prior_prob_eq_sum_ite, trialPrior,
    Fintype.sum_prod_type]

/-- **A closed mind** (Gilboa, p. 70). If the prior probability of guilt is one, it stays one after
any evidence of positive probability, and if it is zero, it stays zero. -/
theorem claim_6_3_6_closed_mind {E : Type*} [Fintype E] [DecidableEq E] (P₁ P₀ : Prior E)
    (e : E) :
    (0 < P₁.weight e → posteriorGuilt 1 zero_le_one le_rfl P₁ P₀ e = 1) ∧
      posteriorGuilt 0 le_rfl zero_le_one P₁ P₀ e = 0 := by
  rw [claim_6_3_6_posterior, claim_6_3_6_posterior]
  constructor
  · intro h
    simp [h.ne']
  · simp

/-- The laws of three pieces of evidence in the example: number 0 is typical of innocence, number 2
of guilt, and number 1 is as likely under both. -/
noncomputable def innocentEvidence : Prior (Fin 3) where
  weight := ![0.89, 0.1, 0.01]
  weight_nonneg i := by fin_cases i <;> norm_num
  weight_sum := by norm_num [Fin.sum_univ_three]

/-- The law of the evidence for a guilty defendant. -/
noncomputable def guiltyEvidence : Prior (Fin 3) where
  weight := ![0.01, 0.1, 0.89]
  weight_nonneg i := by fin_cases i <;> norm_num
  weight_sum := by norm_num [Fin.sum_univ_three]

/-- A region of probability at most `a` contains no outcome of larger probability. -/
theorem not_mem_of_level {E : Type*} [Fintype E] (P : Prior E) {a : ℝ} {e : E}
    (he : a < P.weight e) (R : E → Prop) [DecidablePred R] (hR : P.prob R ≤ a) : ¬ R e := by
  intro h
  have h1 : P.weight e ≤ P.prob R := by
    rw [Prior.prob]
    exact Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) (by simp [h])
  linarith

/-- **Neither hypothesis can be rejected** (Gilboa, p. 70). In the example, tests at the 5% level
can reject innocence (after evidence 2) and can reject guilt (after evidence 0); but after
evidence 1 no test at this level rejects innocence, and with the roles exchanged none rejects
guilt. -/
theorem claim_6_3_6_neither_rejected :
    (innocentEvidence.prob (fun e ↦ e = 2) ≤ 0.05 ∧ guiltyEvidence.prob (fun e ↦ e = 0) ≤ 0.05) ∧
      (∀ (R : Fin 3 → Prop) [DecidablePred R], innocentEvidence.prob R ≤ 0.05 → ¬ R 1) ∧
      ∀ (R : Fin 3 → Prop) [DecidablePred R], guiltyEvidence.prob R ≤ 0.05 → ¬ R 1 := by
  refine ⟨⟨?_, ?_⟩, fun R _ hR ↦ ?_, fun R _ hR ↦ ?_⟩
  · simp [Prior.prior_prob_eq_sum_ite, innocentEvidence]
    norm_num
  · simp [Prior.prior_prob_eq_sum_ite, guiltyEvidence]
    norm_num
  · exact not_mem_of_level _ (by norm_num [innocentEvidence]) R hR
  · exact not_mem_of_level _ (by norm_num [guiltyEvidence]) R hR

/-- **Two questions with two answers** (Gilboa, pp. 70-71). After the inconclusive evidence, the
posterior probability of guilt equals the prior probability. So a person with other information,
with a prior of 99%, is still 99% sure of guilt, although no test at the 5% level establishes
it. -/
theorem claim_6_3_6_belief_and_declaration :
    (∀ (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1),
      posteriorGuilt g h0 h1 guiltyEvidence innocentEvidence 1 = g) ∧
      ∀ (R : Fin 3 → Prop) [DecidablePred R], innocentEvidence.prob R ≤ 0.05 → ¬ R 1 := by
  refine ⟨fun g h0 h1 ↦ ?_, claim_6_3_6_neither_rejected.2.1⟩
  rw [claim_6_3_6_posterior]
  simp only [guiltyEvidence, innocentEvidence, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

end Gilboa.StatesEvidence
