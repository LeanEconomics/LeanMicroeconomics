/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.Indifference
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Newcomb's paradox and states as functions

Gilboa, Section 12.1 (pp. 162-166). An act is `true` for Greedy (both boxes) and `false` for Modest
(the opaque box only). In the first model the state says whether the opaque box contains the
million; in the second a state is a function from acts to outcomes. This module proves dominance in
the first model and its failure in the second, what the observations say about the states, the
condition on beliefs under which Modest is better, and the counts and the explosion of
cardinalities of Section 12.1.3.
-/

namespace Gilboa.StatesEvidence

/-- The money received by act `a` when `m` says whether the million is in the opaque box. -/
def boxMoney (a m : Bool) : ℝ := (if m then 1000000 else 0) + if a then 1000 else 0

/-- A state as a function from acts to outcomes: `s a` says whether the million is found by `a`. -/
abbrev CausalState := Bool → Bool

/-- The payoff of act `a` in the causal state `s`. -/
def causalMoney (a : Bool) (s : CausalState) : ℝ := boxMoney a (s a)

/-- The state named `(g, m)` in the text: `g` for the greedy and `m` for the modest. -/
def stateOf (g m : Bool) : CausalState := fun a ↦ bif a then g else m

/-- **The first matrix** (Gilboa, p. 163), and in it Greedy dominates Modest: it pays 1000 more in
each state. -/
theorem claim_12_1_1_dominance :
    (boxMoney true true = 1001000 ∧ boxMoney true false = 1000 ∧
      boxMoney false true = 1000000 ∧ boxMoney false false = 0) ∧
      ∀ m, boxMoney false m < boxMoney true m := by
  refine ⟨by norm_num [boxMoney], fun m ↦ ?_⟩
  cases m <;> norm_num [boxMoney]

/-- **The second matrix** (Gilboa, p. 164): the payoffs in the states `(1,1)`, `(1,0)`, `(0,1)` and
`(0,0)`. -/
theorem claim_12_1_2_matrix :
    (causalMoney true (stateOf true true) = 1001000 ∧
      causalMoney true (stateOf true false) = 1001000 ∧
      causalMoney true (stateOf false true) = 1000 ∧
      causalMoney true (stateOf false false) = 1000) ∧
      causalMoney false (stateOf true true) = 1000000 ∧
      causalMoney false (stateOf true false) = 0 ∧
      causalMoney false (stateOf false true) = 1000000 ∧
      causalMoney false (stateOf false false) = 0 := by
  norm_num [causalMoney, boxMoney, stateOf]

theorem causalState_cases (s : CausalState) : s = stateOf (s true) (s false) := by
  funext a
  cases a <;> rfl

/-- **No dominance** (Gilboa, p. 165). In the second matrix Modest is better in the state `(0, 1)`,
and only there. -/
theorem claim_12_1_2_no_dominance (s : CausalState) :
    causalMoney true s < causalMoney false s ↔ s = stateOf false true := by
  constructor
  · intro h
    rw [causalState_cases s] at h ⊢
    cases hg : s true <;> cases hm : s false <;> rw [hg, hm] at h <;>
      first
        | rfl
        | (exfalso; norm_num [causalMoney, boxMoney, stateOf] at h)
  · rintro rfl
    norm_num [causalMoney, boxMoney, stateOf]

/-- **The states of the first model** (Gilboa, p. 164): they are the causal states in which the
content of the box does not depend on the act, `(1, 1)` and `(0, 0)`. -/
theorem claim_12_1_2_first_model (s : CausalState) :
    s true = s false ↔ s = stateOf true true ∨ s = stateOf false false := by
  revert s
  decide

/-- **How many states** (Gilboa, p. 164): with two acts and four outcomes there are `4² = 16`
states, and with two outcomes there are four. -/
theorem claim_12_1_2_number_of_states :
    Fintype.card (Bool → Fin 4) = 4 ^ 2 ∧ Fintype.card (Bool → Fin 4) = 16 ∧
      Fintype.card CausalState = 4 := by
  simp

/-- An observed player: the act, and whether the player found the million. The regularity of
p. 162 is that the greedy find nothing and the modest the million. -/
def FitsRegularity (d : List (Bool × Bool)) : Prop := ∀ x ∈ d, x.2 = !x.1

/-- **One state fits the observations** (Gilboa, p. 165). If the state is selected once and for all
and both acts were observed, always with the regularity, then `(0, 1)` is the only state consistent
with the data. -/
theorem claim_12_1_2_only_consistent_state {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (s : CausalState) :
    (∀ x ∈ d, s x.1 = x.2) ↔ s = stateOf false true := by
  constructor
  · intro h
    funext a
    obtain ⟨x, hx, rfl⟩ := hboth a
    rw [h x hx, hd x hx]
    cases x.1 <;> rfl
  · rintro rfl x hx
    rw [hd x hx]
    cases x.1 <;> rfl

/-- **Updating on the observations** (Gilboa, p. 165). Every prior that gives the state `(0, 1)`
positive probability gives it probability one after such data. -/
theorem claim_12_1_2_posterior_one {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (P : Prior CausalState)
    (hP : 0 < P.weight (stateOf false true)) :
    P.condProb (fun s ↦ s = stateOf false true) (fun s ↦ ∀ x ∈ d, s x.1 = x.2) = 1 := by
  have h1 : P.prob (fun s ↦ ∀ x ∈ d, s x.1 = x.2) = P.weight (stateOf false true) := by
    rw [P.prior_prob_congr (B := fun s ↦ s = stateOf false true)
      (claim_12_1_2_only_consistent_state hd hboth), Prior.prior_prob_eq_sum_ite]
    simp
  have h2 : P.prob (fun s ↦ s = stateOf false true ∧ ∀ x ∈ d, s x.1 = x.2) =
      P.weight (stateOf false true) := by
    rw [← h1]
    exact P.prior_prob_congr fun s ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨(claim_12_1_2_only_consistent_state hd hboth s).1 h, h⟩⟩
  rw [Prior.condProb, h1, h2, div_self hP.ne']

/-- The likelihood of the data when the state is drawn afresh for each player from `P`. -/
noncomputable def dataLikelihood (P : Prior CausalState) (d : List (Bool × Bool)) : ℝ :=
  (d.map fun x ↦ P.prob fun s ↦ s x.1 = x.2).prod

theorem prob_eq_one_iff_weight {S : Type*} [Fintype S] (P : Prior S) (s : S) :
    P.weight s = 1 ↔ ∀ t, t ≠ s → P.weight t = 0 := by
  classical
  have h := P.weight_sum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h
  constructor
  · intro h1 t ht
    have h2 : ∑ x ∈ Finset.univ.erase s, P.weight x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ P.weight_nonneg x).1 h2 t (by simp [ht])
  · intro h1
    rw [Finset.sum_eq_zero fun x hx ↦ h1 x (Finset.ne_of_mem_erase hx)] at h
    linarith

/-- **The likelihood of the state `(0, 1)`** (Gilboa, p. 165). If the state is drawn independently
for each player, the data have likelihood at most one, and likelihood one only for the distribution
that gives `(0, 1)` probability one. -/
theorem claim_12_1_2_maximum_likelihood {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (P : Prior CausalState) :
    dataLikelihood P d ≤ 1 ∧
      (dataLikelihood P d = 1 ↔ P.weight (stateOf false true) = 1) := by
  have hle : ∀ d : List (Bool × Bool), 0 ≤ dataLikelihood P d ∧ dataLikelihood P d ≤ 1 := by
    intro d
    induction d with
    | nil => simp [dataLikelihood]
    | cons x d ih =>
      simp only [dataLikelihood, List.map_cons, List.prod_cons] at ih ⊢
      exact ⟨mul_nonneg (P.prior_prob_nonneg _) ih.1,
        (mul_le_of_le_one_left ih.1 (P.prior_prob_le_one _)).trans ih.2⟩
  have hone : ∀ d : List (Bool × Bool), dataLikelihood P d = 1 →
      ∀ x ∈ d, P.prob (fun s ↦ s x.1 = x.2) = 1 := by
    intro d
    induction d with
    | nil => simp
    | cons x d ih =>
      intro h y hy
      have h1 := hle d
      have h2 := P.prior_prob_le_one fun s ↦ s x.1 = x.2
      have h3 := P.prior_prob_nonneg fun s ↦ s x.1 = x.2
      simp only [dataLikelihood, List.map_cons, List.prod_cons] at h h1 ih
      have h4 : P.prob (fun s ↦ s x.1 = x.2) = 1 := by nlinarith
      rw [h4, one_mul] at h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h4
      · exact ih h y hy
  refine ⟨(hle d).2, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (prob_eq_one_iff_weight P _).2 fun t ht ↦ ?_
    have h1 : ∃ a, t a ≠ stateOf false true a := by
      by_contra h2
      push Not at h2
      exact ht (funext h2)
    obtain ⟨a, ha⟩ := h1
    obtain ⟨x, hx, rfl⟩ := hboth a
    have h2 := P.prior_prob_not fun s ↦ s x.1 = x.2
    rw [hone d h x hx, sub_self, Prior.prob] at h2
    refine (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ P.weight_nonneg x).1 h2 t ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hd x hx]
    intro h3
    refine ha (h3.trans ?_)
    cases x.1 <;> rfl
  · have h0 := (prob_eq_one_iff_weight P _).1 h
    refine List.prod_eq_one fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine le_antisymm (P.prior_prob_le_one _) ?_
    rw [← h, Prior.prob]
    refine Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hd x hx]
    cases x.1 <;> rfl

/-- The advantage of Modest over Greedy in expected payoff. -/
def modestAdvantage (P : Prior CausalState) : ℝ :=
  P.expect (causalMoney false) - P.expect (causalMoney true)

theorem sum_causalState (f : CausalState → ℝ) :
    ∑ s, f s = f (stateOf true true) + f (stateOf true false) + f (stateOf false true) +
      f (stateOf false false) := by
  have h : (Finset.univ : Finset CausalState) =
      {stateOf true true, stateOf true false, stateOf false true, stateOf false false} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **When modesty pays** (Gilboa, p. 165). For a decision maker who maximizes expected money,
Modest is better exactly when the probability of `(0, 1)` exceeds that of `(1, 0)` by more than
1/1000. In particular it is worse whenever the act has no influence on the box. -/
theorem claim_12_1_2_when_modest (P : Prior CausalState) :
    (0 < modestAdvantage P ↔
      1 / 1000 < P.weight (stateOf false true) - P.weight (stateOf true false)) ∧
      ((∀ s, 0 < P.weight s → s true = s false) → modestAdvantage P = -1000) := by
  have h : modestAdvantage P = 1000000 *
      (P.weight (stateOf false true) - P.weight (stateOf true false)) - 1000 := by
    have h1 := P.weight_sum
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := claim_12_1_2_matrix
    rw [sum_causalState] at h1
    simp only [modestAdvantage, Prior.expect, sum_causalState, a1, a2, a3, a4, b1, b2, b3, b4]
    linear_combination (-1000) * h1
  rw [h]
  refine ⟨by constructor <;> intro _ <;> linarith, fun h1 ↦ ?_⟩
  have h2 : ∀ s : CausalState, s true ≠ s false → P.weight s = 0 := fun s hs ↦
    le_antisymm (not_lt.1 fun h3 ↦ hs (h1 s h3)) (P.weight_nonneg s)
  rw [h2 _ (by decide), h2 _ (by decide)]
  norm_num

/-- The mixture of two priors. -/
def mixPrior {S : Type*} [Fintype S] (P Q : Prior S) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Prior S where
  weight s := (1 - t) * P.weight s + t * Q.weight s
  weight_nonneg s := add_nonneg (mul_nonneg (by linarith) (P.weight_nonneg s))
    (mul_nonneg h0 (Q.weight_nonneg s))
  weight_sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.weight_sum, Q.weight_sum]
    ring

/-- **One comparison does not determine the probability** (Gilboa, p. 165). The probabilities on
the four states form a set of dimension three (their differences are the vectors with sum zero),
and for every probability under which Modest is better there is another one under which it is
better as well. -/
theorem claim_12_1_3_not_unique :
    Module.finrank ℝ (LinearMap.ker (∑ s : CausalState, LinearMap.proj (R := ℝ)
      (φ := fun _ : CausalState ↦ ℝ) s)) = 3 ∧
      ∀ P : Prior CausalState, 0 < modestAdvantage P →
        ∃ Q : Prior CausalState, Q.weight ≠ P.weight ∧ 0 < modestAdvantage Q := by
  constructor
  · set f : (CausalState → ℝ) →ₗ[ℝ] ℝ := ∑ s : CausalState, LinearMap.proj s with hf
    have hsurj : Function.Surjective f := by
      intro r
      refine ⟨Pi.single (stateOf true true) r, ?_⟩
      simp [hf]
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, claim_12_1_2_number_of_states.2.2] at h
    omega
  · intro P hP
    rw [(claim_12_1_2_when_modest P).1] at hP
    have hle : P.weight (stateOf false true) ≤ 1 := by
      rw [← P.weight_sum]
      exact Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) (Finset.mem_univ _)
    have hnn := P.weight_nonneg (stateOf true false)
    set D := P.weight (stateOf false true) - P.weight (stateOf true false) with hD
    refine ⟨mixPrior P (uniformPrior CausalState) ((D - 1 / 1000) / 2) (by linarith)
      (by linarith), fun h ↦ ?_, ?_⟩
    · have h1 := congrFun h (stateOf false true)
      have h2 := congrFun h (stateOf true false)
      simp only [mixPrior, uniformPrior] at h1 h2
      have h3 : (D - 1 / 1000) / 2 * D = 0 := by
        rw [hD] at h1 h2 ⊢
        linear_combination h2 - h1
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    · rw [(claim_12_1_2_when_modest _).1]
      simp only [mixPrior, uniformPrior]
      nlinarith

/-- **Conceivable acts** (Gilboa, pp. 165-166). With two acts and two outcomes there are 16
functions from states to outcomes, hence 120 comparisons, of which one is between the two actual
acts. -/
theorem claim_12_1_3_conceivable_acts :
    Fintype.card (CausalState → Bool) = 16 ∧ Nat.choose 16 2 = 120 ∧
      Nat.choose (Fintype.card Bool) 2 = 1 := by
  refine ⟨by simp, by decide, by decide⟩

/-- An actual act as a function from states to outcomes. -/
def actualAct {A X : Type*} (a : A) : (A → X) → X := fun s ↦ s a

/-- **The explosion of the model** (Gilboa, p. 166). If there are at least two outcomes, then for
any set of acts, finite or infinite, different acts remain different as functions on the states
`X^A`; there are more states than acts and more conceivable acts than states. So adding the
conceivable acts to the acts never ends. -/
theorem claim_12_1_3_explosion {A X : Type} [Nontrivial X] :
    Function.Injective (actualAct (A := A) (X := X)) ∧
      Cardinal.mk A < Cardinal.mk (A → X) ∧ Cardinal.mk (A → X) < Cardinal.mk ((A → X) → X) := by
  have key : ∀ B : Type, Cardinal.mk B < Cardinal.mk (B → X) := by
    intro B
    rw [← Cardinal.power_def]
    exact Cardinal.cantor' _ (Cardinal.one_lt_iff_nontrivial.2 inferInstance)
  refine ⟨fun a b h ↦ ?_, key A, key _⟩
  classical
  by_contra hab
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 := congrFun h fun c ↦ if c = a then x else y
  simp only [actualAct, ite_true, Ne.symm hab, ite_false] at h1
  exact hxy h1

end Gilboa.StatesEvidence
