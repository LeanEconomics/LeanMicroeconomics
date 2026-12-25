/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.BeliefMatrices
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bayesian mechanism design: definitions

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.2 (pp. 114-115) and
Definition 6.6 (p. 118).

There are agents `ι`, a set `A` of alternatives and for each agent `i` a set `Θ i` of types. If the
alternative `a` is chosen and agent `i` pays `tᵢ`, the utility of `i` is `u i a θᵢ - tᵢ`. A direct
mechanism (Definition 6.2) is a decision rule `q : (∀ i, Θ i) → A` with payment rules
`t : ι → (∀ i, Θ i) → ℝ`; nothing is assumed about them. `Others Θ i` is `Θ₋ᵢ`, and `glue i r o` is
the type vector `(r, θ₋ᵢ)` for `θ₋ᵢ = o`.

**General types.** The belief of the type `x` of agent `i` about the types of the others is a
measure `β i x` on `Θ₋ᵢ`. The definitions of incentive compatibility and individual rationality use
beliefs only, so they also make sense without a common prior. `IsConditional μ β` says that the
beliefs are the conditional distributions `μ(· ∣ θᵢ)` of a common prior `μ`.

**Finitely many types.** The prior is a `SignalLaw Θ` (project on Krishna, Chapter 10), that is a
vector of probabilities `P.p θ`; the beliefs are the matrices `P.beliefs i x o = μ(o ∣ x)`. The
versions with the suffix `Fin` are written with sums. `isBICFin_iff`, `isIRFin_iff`,
`isExAnteBBFin_iff`, `isEquivalentFin_iff`, `isConditional_finite` show that they are the general
definitions for the measures that belong to `P`.

**Two meanings of "equivalent".** `IsEquivalent` (p. 118) asks for equal interim payments for every
type *and every report*. `IsInterimEquivalent` (statement of Proposition 6.4, p. 121) asks for this
only for truthful reports.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open Krishna.InterdependentMechanisms (SignalLaw glue sum_glue glue_self glue_ne glue_eta
  glue_update OthersSignals)

variable {ι A : Type*} {Θ : ι → Type*}

/-! ## Type vectors without the type of one agent -/

/-- The set `Θ₋ᵢ` of the type vectors of the agents other than `i` (Börgers, p. 114). -/
abbrev Others (Θ : ι → Type*) (i : ι) : Type _ := OthersSignals Θ i

/-- The vector `θ₋ᵢ` obtained from `θ` by leaving out the type of `i` (Börgers, p. 114). -/
def others (i : ι) (θ : (j : ι) → Θ j) : Others Θ i := fun j => θ j

@[simp]
theorem others_glue [DecidableEq ι] (i : ι) (r : Θ i) (o : Others Θ i) :
    others i (glue i r o) = o :=
  funext fun j => glue_ne i r o j

@[simp]
theorem glue_others [DecidableEq ι] (i : ι) (θ : (j : ι) → Θ j) :
    glue i (θ i) (others i θ) = θ := glue_eta i θ

/-- The type vector `(r, θ₋ᵢ)` is `θ` with the type of `i` replaced by `r`. -/
theorem glue_eq_update [DecidableEq ι] (i : ι) (r : Θ i) (θ : (j : ι) → Θ j) :
    glue i r (others i θ) = Function.update θ i r := by
  conv_rhs => rw [← glue_others i θ, glue_update]

theorem measurable_others [∀ i, MeasurableSpace (Θ i)] (i : ι) :
    Measurable (others i : ((j : ι) → Θ j) → Others Θ i) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (j : ι)

theorem measurable_glue [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] (i : ι) :
    Measurable fun p : Θ i × Others Θ i => glue i p.1 p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h
    simpa only [glue_self] using measurable_fst
  · have : (fun p : Θ i × Others Θ i => glue i p.1 p.2 j) = fun p => p.2 ⟨j, h⟩ :=
      funext fun p => glue_ne i p.1 p.2 ⟨j, h⟩
    rw [this]
    exact (measurable_pi_apply (⟨j, h⟩ : {j // j ≠ i})).comp measurable_snd

theorem measurable_glue_right [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] (i : ι) (r : Θ i) :
    Measurable fun o : Others Θ i => glue i r o :=
  (measurable_glue i).comp measurable_prodMk_left

/-! ## Beliefs and priors -/

variable [∀ i, MeasurableSpace (Θ i)] in
/-- The beliefs `β i x` are the conditional distributions `μ(· ∣ θᵢ = x)` of the common prior `μ`
(Börgers, p. 114): each is a probability measure, they depend measurably on the type, and
integrating them over the type of agent `i` gives back `μ`. -/
structure IsConditional (μ : Measure (∀ i, Θ i)) (β : ∀ i, Θ i → Measure (Others Θ i)) : Prop where
  prob : ∀ i x, IsProbabilityMeasure (β i x)
  measurable : ∀ i, Measurable (β i)
  disintegrates : ∀ i (S : Set (Θ i)) (E : Set (Others Θ i)), MeasurableSet S → MeasurableSet E →
    μ {θ | θ i ∈ S ∧ others i θ ∈ E} = ∫⁻ x in S, β i x E ∂(μ.map fun θ => θ i)

/-- **Definition 6.1** (Börgers, p. 114). Types are independent: for every agent `i` and every type
of `i` the belief about the others is the marginal distribution of `θ₋ᵢ`. -/
def TypesIndependent [∀ i, MeasurableSpace (Θ i)] (μ : Measure ((i : ι) → Θ i))
    (β : (i : ι) → Θ i → Measure (Others Θ i)) : Prop :=
  ∀ i x, β i x = μ.map (others i)

/-! ## Direct mechanisms -/

/-- The expected utility of agent `i` with type `x` from the report `r` when the others report
truthfully (Börgers, p. 115, both sides of Definition 6.3). -/
noncomputable def interimUtility [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (x r : Θ i) : ℝ :=
  ∫ o, (u i (q (glue i r o)) x - t i (glue i r o)) ∂β i x

/-- **Definition 6.3** (Börgers, p. 115). The direct mechanism `(q, t)` is Bayesian
incentive-compatible: no type of any agent gains in expected utility by reporting another type. -/
def IsBIC [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i (x r : Θ i), interimUtility β u q t i x r ≤ interimUtility β u q t i x x

/-- **Definition 6.4** (Börgers, p. 115). The direct mechanism `(q, t)` is individually rational
with the outside options `αᵢ ∈ Δ(A)`. -/
def IsIR [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (α : ι → ProbabilityMeasure A) : Prop :=
  ∀ i x, ∫ a, u i a x ∂(α i : Measure A) ≤ interimUtility β u q t i x x

/-- **Definition 6.5** (Börgers, p. 115). The direct mechanism is ex post budget balanced: the
payments add up to zero at every type vector. -/
def IsExPostBB [Fintype ι] (t : ι → ((i : ι) → Θ i) → ℝ) : Prop := ∀ θ, ∑ i, t i θ = 0

/-- **Definition 6.6** (Börgers, p. 118). The direct mechanism is ex ante budget balanced: the
expected sum of the payments is zero. -/
def IsExAnteBB [Fintype ι] [∀ i, MeasurableSpace (Θ i)] (μ : Measure ((i : ι) → Θ i))
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∫ θ, ∑ i, t i θ ∂μ = 0

/-- The expected payment of agent `i` with type `x` who reports `r`. For `r = x` this is `Tᵢ(x)` of
(6.2) (Börgers, p. 116). -/
noncomputable def interimPayment [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι)
    (x r : Θ i) : ℝ :=
  ∫ o, t i (glue i r o) ∂β i x

/-- **Equivalent mechanisms** (Börgers, p. 118; Definition 3.7): the decision rules are the same,
and for all types `θᵢ` and all reports `θᵢ'` the expected payments of agent `i` are the same. -/
def IsEquivalent [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (q' : ((i : ι) → Θ i) → A) (t' : ι → ((i : ι) → Θ i) → ℝ) :
    Prop :=
  q' = q ∧ ∀ i x r, interimPayment β t' i x r = interimPayment β t i x r

/-- **Equivalent mechanisms, weaker meaning** (Börgers, Proposition 6.4, p. 121): the decision rules
are the same, and the interim expected payments of truthful agents are the same. -/
def IsInterimEquivalent [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (q' : ((i : ι) → Θ i) → A) (t' : ι → ((i : ι) → Θ i) → ℝ) :
    Prop :=
  q' = q ∧ ∀ i x, interimPayment β t' i x x = interimPayment β t i x x

/-- The expectations of the utility of the decision in Definition 6.3 exist. -/
def HasInterimUtility [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) : Prop :=
  ∀ i (x r : Θ i), Integrable (fun o => u i (q (glue i r o)) x) (β i x)

/-- The expected payments in Definition 6.3 exist, for every type and every report. -/
def HasInterimPayments [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    (β : (i : ι) → Θ i → Measure (Others Θ i)) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i (x r : Θ i), Integrable (fun o => t i (glue i r o)) (β i x)

/-- Expected utility is the expected utility of the decision minus the expected payment. -/
theorem interimUtility_eq [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} (hu : HasInterimUtility β u q)
    (ht : HasInterimPayments β t) (i : ι) (x r : Θ i) :
    interimUtility β u q t i x r =
      ∫ o, u i (q (glue i r o)) x ∂β i x - interimPayment β t i x r :=
  integral_sub (hu i x r) (ht i x r)

/-- Equivalent mechanisms are equivalent in the weaker sense. -/
theorem IsEquivalent.isInterimEquivalent [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {q q' : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsEquivalent β q t q' t') :
    IsInterimEquivalent β q t q' t' := ⟨h.1, fun i x => h.2 i x x⟩

/-- In equivalent mechanisms (first meaning) every report gives every type the same expected
utility. -/
theorem IsEquivalent.interimUtility_eq [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q q' : ((i : ι) → Θ i) → A} {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsEquivalent β q t q' t')
    (hu : HasInterimUtility β u q) (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (i : ι) (x r : Θ i) : interimUtility β u q' t' i x r = interimUtility β u q t i x r := by
  obtain ⟨rfl, h⟩ := h
  rw [BayesianDesign.interimUtility_eq hu ht, BayesianDesign.interimUtility_eq hu ht', h]

/-- Equivalence in the sense of p. 118 preserves Bayesian incentive compatibility in both
directions. So a mechanism that is not incentive-compatible has no such equivalent. -/
theorem IsEquivalent.isBIC_iff [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q q' : ((i : ι) → Θ i) → A} {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsEquivalent β q t q' t')
    (hu : HasInterimUtility β u q) (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t') :
    IsBIC β u q' t' ↔ IsBIC β u q t := by
  simp only [IsBIC, h.interimUtility_eq hu ht ht']

/-- Equivalence in either sense preserves individual rationality. -/
theorem IsInterimEquivalent.isIR_iff [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
    [MeasurableSpace A] {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q q' : ((i : ι) → Θ i) → A} {t t' : ι → ((i : ι) → Θ i) → ℝ}
    (h : IsInterimEquivalent β q t q' t') (hu : HasInterimUtility β u q)
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t') (α : ι → ProbabilityMeasure A) :
    IsIR β u q' t' α ↔ IsIR β u q t α := by
  obtain ⟨rfl, h⟩ := h
  simp only [IsIR, interimUtility_eq hu ht, interimUtility_eq hu ht', h]

/-! ## Finitely many types -/

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]

/-- The expectation of `f(θ₋ᵢ)` for the type `x` of agent `i`: the sum of `f(θ₋ᵢ) μ(θ₋ᵢ ∣ x)`. -/
noncomputable def interimMean (P : SignalLaw Θ) (i : ι) (x : Θ i) (f : Others Θ i → ℝ) : ℝ :=
  ∑ o, P.beliefs i x o * f o

/-- **Definition 6.1** (Börgers, p. 114) for finitely many types: `μ(θ₋ᵢ ∣ θᵢ)` is the marginal
probability of `θ₋ᵢ`. -/
def TypesIndependentFin (P : SignalLaw Θ) : Prop :=
  ∀ i x o, P.beliefs i x o = ∑ r, P.p (glue i r o)

/-- **Definition 6.3** (Börgers, p. 115) for finitely many types. -/
def IsBICFin (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i (x r : Θ i), interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) ≤
    interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o)

/-- **Definition 6.4** (Börgers, p. 115) for finitely many types: the type `x` of agent `i` gets at
least the utility `w i x` of the outside option. -/
def IsIRFin (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (w : (i : ι) → Θ i → ℝ) : Prop :=
  ∀ i x, w i x ≤ interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o)

/-- **Definition 6.6** (Börgers, p. 118) for finitely many types. -/
def IsExAnteBBFin (P : SignalLaw Θ) (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∑ θ, P.p θ * ∑ i, t i θ = 0

/-- Equivalent mechanisms (Börgers, p. 118) for finitely many types: the same expected payments for
all types and all reports. -/
def IsEquivalentFin (P : SignalLaw Θ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ)
    (q' : ((i : ι) → Θ i) → A) (t' : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  q' = q ∧ ∀ i x r, interimMean P i x (fun o => t' i (glue i r o)) =
    interimMean P i x fun o => t i (glue i r o)

/-- Equivalent mechanisms in the weaker sense of Proposition 6.4 (Börgers, p. 121) for finitely many
types: the same interim expected payments of truthful agents. -/
def IsInterimEquivalentFin (P : SignalLaw Θ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) (q' : ((i : ι) → Θ i) → A) (t' : ι → ((i : ι) → Θ i) → ℝ) :
    Prop :=
  q' = q ∧ ∀ i x, interimMean P i x (fun o => t' i (glue i x o)) =
    interimMean P i x fun o => t i (glue i x o)

variable {P : SignalLaw Θ}

theorem interimMean_add (i : ι) (x : Θ i) (f g : Others Θ i → ℝ) :
    interimMean P i x (fun o => f o + g o) = interimMean P i x f + interimMean P i x g := by
  simp only [interimMean, mul_add, Finset.sum_add_distrib]

theorem interimMean_sub (i : ι) (x : Θ i) (f g : Others Θ i → ℝ) :
    interimMean P i x (fun o => f o - g o) = interimMean P i x f - interimMean P i x g := by
  simp only [interimMean, mul_sub, Finset.sum_sub_distrib]

theorem interimMean_const_mul (i : ι) (x : Θ i) (c : ℝ) (f : Others Θ i → ℝ) :
    interimMean P i x (fun o => c * f o) = c * interimMean P i x f := by
  simp only [interimMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

theorem interimMean_mono (i : ι) (x : Θ i) {f g : Others Θ i → ℝ} (h : ∀ o, f o ≤ g o) :
    interimMean P i x f ≤ interimMean P i x g :=
  Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (P.beliefs_nonneg i x o)

theorem interimMean_const {i : ι} {x : Θ i} (h : P.marginal i x ≠ 0) (c : ℝ) :
    interimMean P i x (fun _ => c) = c := by
  rw [interimMean, ← Finset.sum_mul, P.sum_beliefs h, one_mul]

/-- The interim expectation times the marginal probability, in terms of the prior. -/
theorem marginal_mul_interimMean (i : ι) (x : Θ i) (f : Others Θ i → ℝ) :
    P.marginal i x * interimMean P i x f = ∑ o, P.p (glue i x o) * f o := by
  rw [interimMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by rw [← mul_assoc, P.marginal_mul_beliefs]

/-- The ex ante expectation is the expectation of the interim expectation. -/
theorem sum_prior_eq (i : ι) (f : ((j : ι) → Θ j) → ℝ) :
    ∑ θ, P.p θ * f θ = ∑ x, P.marginal i x * interimMean P i x fun o => f (glue i x o) := by
  rw [sum_glue i]
  exact Finset.sum_congr rfl fun x _ => (marginal_mul_interimMean i x _).symm

/-- If every type vector has positive probability, so has every type of every agent. -/
theorem marginal_pos (hP : ∀ θ, 0 < P.p θ) (i : ι) (x : Θ i) : 0 < P.marginal i x := by
  have hne : Nonempty ((j : ι) → Θ j) := by
    by_contra h
    have := not_nonempty_iff.1 h
    simpa using P.total
  obtain ⟨θ⟩ := hne
  have : Nonempty (Others Θ i) := ⟨others i θ⟩
  exact Finset.sum_pos (fun o _ => hP _) Finset.univ_nonempty

/-- Equivalent mechanisms are equivalent in the weaker sense, for finitely many types. -/
theorem IsEquivalentFin.isInterimEquivalentFin {q q' : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsEquivalentFin P q t q' t') :
    IsInterimEquivalentFin P q t q' t' := ⟨h.1, fun i x => h.2 i x x⟩

/-- Equivalence in the sense of p. 118 preserves Bayesian incentive compatibility in both
directions, for finitely many types. -/
theorem IsEquivalentFin.isBICFin_iff {u : (i : ι) → A → Θ i → ℝ} {q q' : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsEquivalentFin P q t q' t') :
    IsBICFin P u q' t' ↔ IsBICFin P u q t := by
  obtain ⟨rfl, h⟩ := h
  simp only [IsBICFin, interimMean_sub, h]

/-- Equivalence in either sense preserves individual rationality, for finitely many types. -/
theorem IsInterimEquivalentFin.isIRFin_iff {u : (i : ι) → A → Θ i → ℝ}
    {q q' : ((i : ι) → Θ i) → A} {t t' : ι → ((i : ι) → Θ i) → ℝ}
    (h : IsInterimEquivalentFin P q t q' t') (w : (i : ι) → Θ i → ℝ) :
    IsIRFin P u q' t' w ↔ IsIRFin P u q t w := by
  obtain ⟨rfl, h⟩ := h
  simp only [IsIRFin, interimMean_sub, h]

/-- Equivalence in either sense leaves the expected payment of every agent unchanged. -/
theorem IsInterimEquivalentFin.expected_payment {q q' : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : IsInterimEquivalentFin P q t q' t') (i : ι) :
    ∑ θ, P.p θ * t' i θ = ∑ θ, P.p θ * t i θ := by
  rw [sum_prior_eq i, sum_prior_eq i]
  exact Finset.sum_congr rfl fun x _ => by rw [h.2]

/-! ### The finite versions are the general definitions -/

variable [∀ i, MeasurableSpace (Θ i)]

/-- The common prior with the probabilities `P.p θ`, as a measure. -/
noncomputable def priorMeasure (P : SignalLaw Θ) : Measure ((i : ι) → Θ i) :=
  ∑ θ, ENNReal.ofReal (P.p θ) • Measure.dirac θ

/-- The belief of the type `x` of agent `i`, as a measure on `Θ₋ᵢ`. -/
noncomputable def beliefMeasure (P : SignalLaw Θ) (i : ι) (x : Θ i) : Measure (Others Θ i) :=
  ∑ o, ENNReal.ofReal (P.beliefs i x o) • Measure.dirac o

variable [∀ i, MeasurableSingletonClass (Θ i)]

theorem integral_priorMeasure (f : ((i : ι) → Θ i) → ℝ) :
    ∫ θ, f θ ∂priorMeasure P = ∑ θ, P.p θ * f θ := by
  rw [priorMeasure, integral_finsetSum_measure fun θ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P.nonneg θ), smul_eq_mul]

theorem integrable_beliefMeasure (i : ι) (x : Θ i) (f : Others Θ i → ℝ) :
    Integrable f (beliefMeasure P i x) :=
  integrable_finsetSum_measure.2 fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_beliefMeasure (i : ι) (x : Θ i) (f : Others Θ i → ℝ) :
    ∫ o, f o ∂beliefMeasure P i x = interimMean P i x f := by
  rw [beliefMeasure, integral_finsetSum_measure fun o _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P.beliefs_nonneg i x o),
    smul_eq_mul]

/-- Definition 6.3 with sums is the general definition for the beliefs of a finite prior. -/
theorem isBICFin_iff {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} : IsBICFin P u q t ↔ IsBIC (beliefMeasure P) u q t := by
  simp only [IsBICFin, IsBIC, interimUtility, integral_beliefMeasure]

/-- Definition 6.4 with sums is the general definition for the beliefs of a finite prior. -/
theorem isIRFin_iff [MeasurableSpace A] {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} {α : ι → ProbabilityMeasure A} :
    IsIRFin P u q t (fun i x => ∫ a, u i a x ∂(α i : Measure A)) ↔
      IsIR (beliefMeasure P) u q t α := by
  simp only [IsIRFin, IsIR, interimUtility, integral_beliefMeasure]

/-- Definition 6.6 with sums is the general definition for a finite prior. -/
theorem isExAnteBBFin_iff {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsExAnteBBFin P t ↔ IsExAnteBB (priorMeasure P) t := by
  rw [IsExAnteBBFin, IsExAnteBB, integral_priorMeasure]

/-- Equivalence with sums is the general definition for the beliefs of a finite prior. -/
theorem isEquivalentFin_iff {q q' : ((i : ι) → Θ i) → A} {t t' : ι → ((i : ι) → Θ i) → ℝ} :
    IsEquivalentFin P q t q' t' ↔ IsEquivalent (beliefMeasure P) q t q' t' := by
  simp only [IsEquivalentFin, IsEquivalent, interimPayment, integral_beliefMeasure]

/-- The weaker equivalence with sums is the general definition for the beliefs of a finite prior. -/
theorem isInterimEquivalentFin_iff {q q' : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} :
    IsInterimEquivalentFin P q t q' t' ↔ IsInterimEquivalent (beliefMeasure P) q t q' t' := by
  simp only [IsInterimEquivalentFin, IsInterimEquivalent, interimPayment, integral_beliefMeasure]

theorem priorMeasure_apply (E : Set ((i : ι) → Θ i)) [DecidablePred (· ∈ E)] :
    priorMeasure P E = ∑ θ, if θ ∈ E then ENNReal.ofReal (P.p θ) else 0 := by
  rw [priorMeasure, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases h : θ ∈ E <;> simp [h]

theorem beliefMeasure_apply (i : ι) (x : Θ i) (E : Set (Others Θ i)) [DecidablePred (· ∈ E)] :
    beliefMeasure P i x E = ∑ o, if o ∈ E then ENNReal.ofReal (P.beliefs i x o) else 0 := by
  rw [beliefMeasure, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases h : θ ∈ E <;> simp [h]

omit [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)] in
/-- Sums over all type vectors, one agent's type at a time, for extended nonnegative numbers. -/
theorem sum_glue_ennreal (i : ι) (f : ((j : ι) → Θ j) → ENNReal) :
    ∑ θ, f θ = ∑ x, ∑ o : Others Θ i, f (glue i x o) := by
  rw [← Fintype.sum_prod_type' fun x o => f (glue i x o)]
  exact (Equiv.sum_comp (Equiv.piSplitAt i Θ).symm f).symm

/-- If every type has positive probability, the beliefs `μ(θ₋ᵢ ∣ θᵢ)` of a finite prior are its
conditional distributions in the general sense. -/
theorem isConditional_finite (hP : ∀ i x, 0 < P.marginal i x) :
    IsConditional (priorMeasure P) (beliefMeasure P) := by
  classical
  refine ⟨fun i x => ⟨?_⟩, fun i => measurable_of_finite _, fun i S E hS hE => ?_⟩
  · rw [beliefMeasure_apply]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => P.beliefs_nonneg i x o,
      P.sum_beliefs (hP i x).ne', ENNReal.ofReal_one]
  · rw [priorMeasure_apply, ← lintegral_indicator hS,
      lintegral_map (measurable_of_finite _) (measurable_pi_apply i), priorMeasure,
      lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [sum_glue_ennreal i, sum_glue_ennreal i]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [glue_self, Set.mem_ofPred_eq, others_glue]
    by_cases hx : x ∈ S
    · simp only [hx, true_and, Set.indicator_of_mem]
      rw [← Finset.sum_mul, beliefMeasure_apply,
        ← ENNReal.ofReal_sum_of_nonneg fun o _ => P.nonneg _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : o ∈ E
      · simp only [ho, ↓reduceIte]
        exact (congrArg _ (P.marginal_mul_beliefs i x o).symm).trans
          (ENNReal.ofReal_mul (P.marginal_nonneg i x))
      · simp [ho]
    · simp [hx]

/-- Definition 6.1 with sums is the general definition for a finite prior. -/
theorem typesIndependentFin_iff :
    TypesIndependentFin P ↔ TypesIndependent (priorMeasure P) (beliefMeasure P) := by
  classical
  have h1 : ∀ i x o, beliefMeasure P i x {o} = ENNReal.ofReal (P.beliefs i x o) := by
    intro i x o
    rw [beliefMeasure_apply]
    simp
  have h2 : ∀ i o, (priorMeasure P).map (others i) {o} =
      ENNReal.ofReal (∑ r, P.p (glue i r o)) := by
    intro i o
    rw [Measure.map_apply (measurable_others i) (measurableSet_singleton o), priorMeasure_apply,
      sum_glue_ennreal i, ENNReal.ofReal_sum_of_nonneg fun r _ => P.nonneg _]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  refine forall₂_congr fun i x => ⟨fun h => Measure.ext_of_singleton fun o => ?_, fun h o => ?_⟩
  · rw [h1, h2, h]
  · have := congrArg (fun m : Measure (Others Θ i) => m {o}) h
    simp only [h1, h2] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (P.beliefs_nonneg i x o)
      (Finset.sum_nonneg fun r _ => P.nonneg _)).1 this

end Borgers.BayesianDesign
