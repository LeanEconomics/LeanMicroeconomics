/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CremerMcLean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Two agents with the same finite set of types

Tools for the examples of Börgers, *An Introduction to the Theory of Mechanism Design*, Chapter 6.
`pair i r y` is the type vector in which agent `i` has the type `r` and the other agent the type
`y`. Expectations over the type of the other agent become sums over `T`.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne sum_glue)

variable {T : Type*} {A : Type*}

/-- The type vector in which agent `i` has the type `r` and the other agent the type `y`. -/
def pair (i : Fin 2) (r y : T) : Fin 2 → T := fun j => if j = i then r else y

/-- `θ₋ᵢ` for two agents: the other agent has the type `y`. -/
def otherType (i : Fin 2) (y : T) : Others (fun _ : Fin 2 => T) i := fun _ => y

theorem pair_zero (r y : T) : pair 0 r y = ![r, y] := by
  funext j; fin_cases j <;> simp [pair]

theorem pair_one (r y : T) : pair 1 r y = ![y, r] := by
  funext j; fin_cases j <;> simp [pair]

theorem one_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

@[simp] theorem pair_self (i : Fin 2) (r y : T) : pair i r y i = r := ite_eq_left rfl

@[simp] theorem pair_other (i : Fin 2) (r y : T) : pair i r y (1 - i) = y :=
  ite_eq_right (one_sub_ne i)

/-- The type of the other agent. -/
def typeOfOther (i : Fin 2) (o : Others (fun _ : Fin 2 => T) i) : T := o ⟨1 - i, one_sub_ne i⟩

@[simp] theorem typeOfOther_otherType (i : Fin 2) (y : T) : typeOfOther i (otherType i y) = y := rfl

theorem glue_otherType (i : Fin 2) (r y : T) :
    glue (X := fun _ : Fin 2 => T) i r (otherType i y) = pair i r y := by
  funext j
  by_cases h : j = i
  · subst h; simp [pair]
  · refine (glue_ne (X := fun _ : Fin 2 => T) i r (otherType i y) ⟨j, h⟩).trans ?_
    simp [pair, h, otherType]

theorem otherType_bijective (i : Fin 2) :
    Function.Bijective (otherType i : T → Others (fun _ : Fin 2 => T) i) := by
  have hne : 1 - i ≠ i := by fin_cases i <;> decide
  constructor
  · intro y y' h
    exact congrFun h ⟨1 - i, hne⟩
  · intro o
    refine ⟨o ⟨1 - i, hne⟩, funext fun j => ?_⟩
    have hd : ∀ i j : Fin 2, j ≠ i → j = 1 - i := by decide
    have : j = ⟨1 - i, hne⟩ := Subtype.ext (hd i j j.2)
    rw [this]
    rfl

variable [Fintype T]

/-- Sums over the types of the other agent. -/
theorem sum_otherType (i : Fin 2) (f : Others (fun _ : Fin 2 => T) i → ℝ) :
    ∑ o, f o = ∑ y, f (otherType i y) :=
  ((otherType_bijective i).sum_comp f).symm

/-- Sums over all type vectors of two agents. -/
theorem sum_pair (i : Fin 2) (f : (Fin 2 → T) → ℝ) :
    ∑ θ, f θ = ∑ x, ∑ y, f (pair i x y) := by
  rw [sum_glue (X := fun _ : Fin 2 => T) i f]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_otherType]
  simp only [glue_otherType]

variable {P : SignalLaw fun _ : Fin 2 => T}

theorem marginal_two (i : Fin 2) (x : T) : P.marginal i x = ∑ y, P.p (pair i x y) := by
  rw [SignalLaw.marginal, sum_otherType]
  simp only [glue_otherType]

theorem beliefs_two (i : Fin 2) (x y : T) :
    P.beliefs i x (otherType i y) = P.p (pair i x y) / P.marginal i x := by
  change P.p (glue i x (otherType i y)) / _ = _
  rw [glue_otherType]

/-- The interim expectation times the marginal probability. -/
theorem marginal_mul_mean_two (i : Fin 2) (x : T)
    (f : Others (fun _ : Fin 2 => T) i → ℝ) :
    P.marginal i x * interimMean P i x f = ∑ y, P.p (pair i x y) * f (otherType i y) := by
  rw [marginal_mul_interimMean, sum_otherType]
  simp only [glue_otherType]

omit [Fintype T] in
/-- Payments with an added scheme, for two agents. -/
theorem addScheme_two (t : Fin 2 → (Fin 2 → T) → ℝ) (c : ℝ)
    (z : (i : Fin 2) → T → Others (fun _ : Fin 2 => T) i → ℝ) (i : Fin 2) (r y : T) :
    addScheme t c z i (pair i r y) = t i (pair i r y) + c * z i r (otherType i y) := by
  rw [← glue_otherType]
  exact addScheme_glue (Θ := fun _ : Fin 2 => T) c z i r (otherType i y)

/-- The larger of two numbers. -/
theorem iSup_two (i : Fin 2) (f : Fin 2 → ℝ) : ⨆ j, f j = max (f i) (f (1 - i)) := by
  have hd : ∀ i j : Fin 2, j = i ∨ j = 1 - i := by decide
  refine le_antisymm (ciSup_le fun j => ?_) (max_le ?_ ?_)
  · rcases hd i j with h | h
    · rw [h]; exact le_max_left _ _
    · rw [← h]; exact le_max_right _ _
  · exact le_ciSup (Finite.bddAbove_range f) i
  · exact le_ciSup (Finite.bddAbove_range f) (1 - i)

/-- Bayesian incentive compatibility for two agents, in terms of the joint probabilities. -/
theorem isBICFin_two (hP : ∀ i x, 0 < P.marginal i x) {u : Fin 2 → A → T → ℝ}
    {q : (Fin 2 → T) → A} {t : Fin 2 → (Fin 2 → T) → ℝ} :
    IsBICFin P u q t ↔ ∀ i x r,
      ∑ y, P.p (pair i x y) * (u i (q (pair i r y)) x - t i (pair i r y)) ≤
        ∑ y, P.p (pair i x y) * (u i (q (pair i x y)) x - t i (pair i x y)) := by
  refine forall₃_congr fun i x r => ?_
  rw [← mul_le_mul_iff_right₀ (hP i x), marginal_mul_mean_two, marginal_mul_mean_two]
  simp only [glue_otherType]

/-- Strict Bayesian incentive compatibility for two agents, in terms of the joint probabilities. -/
theorem isStrictBICFin_two (hP : ∀ i x, 0 < P.marginal i x) {u : Fin 2 → A → T → ℝ}
    {q : (Fin 2 → T) → A} {t : Fin 2 → (Fin 2 → T) → ℝ} :
    IsStrictBICFin P u q t ↔ ∀ i x r, r ≠ x →
      ∑ y, P.p (pair i x y) * (u i (q (pair i r y)) x - t i (pair i r y)) <
        ∑ y, P.p (pair i x y) * (u i (q (pair i x y)) x - t i (pair i x y)) := by
  refine forall₃_congr fun i x r => imp_congr_right fun _ => ?_
  rw [← mul_lt_mul_iff_right₀ (hP i x), marginal_mul_mean_two, marginal_mul_mean_two]
  simp only [glue_otherType]

/-- An interim expectation for two agents is zero if and only if the sum with the joint
probabilities is zero. -/
theorem interimMean_eq_zero_two (hP : ∀ i x, 0 < P.marginal i x) (i : Fin 2) (x : T)
    (f : Others (fun _ : Fin 2 => T) i → ℝ) :
    interimMean P i x f = 0 ↔ ∑ y, P.p (pair i x y) * f (otherType i y) = 0 := by
  rw [← marginal_mul_mean_two, mul_eq_zero, or_iff_right (hP i x).ne']

/-- An interim expectation for two agents is positive if and only if the sum with the joint
probabilities is positive. -/
theorem interimMean_pos_two (hP : ∀ i x, 0 < P.marginal i x) (i : Fin 2) (x : T)
    (f : Others (fun _ : Fin 2 => T) i → ℝ) :
    0 < interimMean P i x f ↔ 0 < ∑ y, P.p (pair i x y) * f (otherType i y) := by
  rw [← marginal_mul_mean_two, mul_pos_iff_of_pos_left (hP i x)]

end Borgers.BayesianDesign
