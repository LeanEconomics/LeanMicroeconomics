import KrishnaInterdependentMechanisms.BeliefMatrices
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import BorgersIncentiveCompatibility.ParticipationConstraint
import BorgersIncentiveCompatibility.PaymentScheme
import BorgersIncentiveCompatibility.RevenueEquivalence
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import MWGProduction.AppendixMM
import KrishnaInterdependentMechanisms.ConvexIndependence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Common priors, interim expectations and independence

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.2 (p. 114).

* `IsConditional.map_eq_compProd`, `IsConditional.integral_eq`: the common prior is the marginal
  distribution of `θᵢ` followed by the belief of `θᵢ`, so an ex ante expectation is the expectation
  of the interim expectation.
* `isConditional_productPrior`, `typesIndependent_productPrior`: for a product measure the beliefs
  are the product of the distributions of the others' types, and types are independent in the sense
  of Definition 6.1.
* `claim_6_2_independent_iff_product`: conversely Definition 6.1 implies that the prior is the
  product of its marginal distributions. So the definition, which speaks about one agent against the
  others, is mutual independence of all types.
-/

namespace Borgers.BayesianDesign

open MeasureTheory ProbabilityTheory
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι : Type*} {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]

namespace IsConditional

variable {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}

/-- The beliefs of agent `i` as a Markov kernel. -/
def kernel (h : IsConditional μ β) (i : ι) : Kernel (Θ i) (Others Θ i) := ⟨β i, h.measurable i⟩

theorem isMarkovKernel (h : IsConditional μ β) (i : ι) : IsMarkovKernel (h.kernel i) :=
  ⟨fun x => h.prob i x⟩

/-- The joint distribution of `θᵢ` and `θ₋ᵢ` is the marginal distribution of `θᵢ` followed by the
belief of `θᵢ`. -/
theorem map_eq_compProd [IsFiniteMeasure μ] (h : IsConditional μ β) (i : ι) :
    μ.map (fun θ => (θ i, others i θ)) = (μ.map fun θ => θ i) ⊗ₘ h.kernel i := by
  have := h.isMarkovKernel i
  have hm : Measurable fun θ : (j : ι) → Θ j => (θ i, others i θ) :=
    (measurable_pi_apply i).prodMk (measurable_others i)
  refine Measure.ext_prod fun {S E} hS hE => ?_
  rw [Measure.compProd_apply_prod hS hE, Measure.map_apply hm (hS.prod hE)]
  exact h.disintegrates i S E hS hE

variable [DecidableEq ι]

/-- **Ex ante and interim expectations.** A function of all types with an expectation has an
expectation conditional on almost every type of agent `i`, and the expectation is the expectation of
these. -/
theorem integral_eq [IsFiniteMeasure μ] (h : IsConditional μ β) (i : ι)
    {f : ((j : ι) → Θ j) → ℝ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∀ᵐ x ∂μ.map fun θ => θ i, Integrable (fun o => f (glue i x o)) (β i x)) ∧
      Integrable (fun x => ∫ o, f (glue i x o) ∂β i x) (μ.map fun θ => θ i) ∧
      ∫ θ, f θ ∂μ = ∫ x, ∫ o, f (glue i x o) ∂β i x ∂(μ.map fun θ => θ i) := by
  have := h.isMarkovKernel i
  have hm : Measurable fun θ : (j : ι) → Θ j => (θ i, others i θ) :=
    (measurable_pi_apply i).prodMk (measurable_others i)
  have hg : Measurable fun p : Θ i × Others Θ i => f (glue i p.1 p.2) :=
    hfm.comp (measurable_glue i)
  have h1 : Integrable (fun p : Θ i × Others Θ i => f (glue i p.1 p.2))
      ((μ.map fun θ => θ i) ⊗ₘ h.kernel i) := by
    rw [← h.map_eq_compProd i, integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
    simpa only [Function.comp_def, glue_others] using hf
  have h2 := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 h1
  refine ⟨h2.1, ?_, ?_⟩
  · exact Integrable.integral_compProd (κ := Kernel.const Unit (μ.map fun θ => θ i))
      (η := Kernel.prodMkLeft Unit (h.kernel i)) (a := ()) h1
  · have h3 := Measure.integral_compProd h1
    rw [← h.map_eq_compProd i, integral_map hm.aemeasurable hg.aestronglyMeasurable] at h3
    simp only [glue_others] at h3
    exact h3

end IsConditional

/-! ## Product priors -/

variable [Fintype ι]

omit [Fintype ι] in
/-- The beliefs of all types of agent `i` for the product prior: the product of the distributions
of the types of the others. -/
noncomputable def productBelief [Finite ι] (ν : (i : ι) → Measure (Θ i)) (i : ι) (_ : Θ i) :
    Measure (Others Θ i) :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  Measure.pi fun j : {j // j ≠ i} => ν j

/-- For a product prior the type of `i` and the types of the others are independent. -/
theorem productPrior_rect (ν : (i : ι) → Measure (Θ i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι)
    (x : Θ i) {S : Set (Θ i)} {E : Set (Others Θ i)} (hS : MeasurableSet S)
    (hE : MeasurableSet E) :
    Measure.pi ν {θ | θ i ∈ S ∧ others i θ ∈ E} = ν i S * productBelief ν i x E := by
  classical
  have h := measurePreserving_piEquivPiSubtypeProd ν (fun j => j = i)
  have h1 : MeasurableSet {f : (j : {j // j = i}) → Θ j | f ⟨i, rfl⟩ ∈ S} :=
    measurable_pi_apply (⟨i, rfl⟩ : {j // j = i}) hS
  have h2 := h.measure_preimage (h1.prod hE).nullMeasurableSet
  rw [Measure.prod_prod] at h2
  have h3 := (measurePreserving_eval (fun j : {j // j = i} => ν j) ⟨i, rfl⟩).measure_preimage
    hS.nullMeasurableSet
  refine Eq.trans rfl (h2.trans (congrArg₂ (· * ·) ?_ ?_))
  · convert h3
    rfl
  · unfold productBelief
    congr!

omit [Fintype ι] in
theorem isProbabilityMeasure_productBelief [Finite ι] (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) (x : Θ i) :
    IsProbabilityMeasure (productBelief ν i x) := by
  unfold productBelief
  infer_instance

/-- The product beliefs are the conditional distributions of the product prior. -/
theorem isConditional_productPrior (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] : IsConditional (Measure.pi ν) (productBelief ν) := by
  refine ⟨isProbabilityMeasure_productBelief ν, fun i => measurable_const, fun i S E hS hE => ?_⟩
  have h1 : (Measure.pi ν).map (fun θ => θ i) = ν i := (measurePreserving_eval ν i).map_eq
  rw [h1]
  rcases isEmpty_or_nonempty (Θ i) with he | ⟨⟨x⟩⟩
  · have := (inferInstance : IsProbabilityMeasure (ν i)).measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Θ i)), measure_empty] at this
    exact absurd this zero_ne_one
  · rw [productPrior_rect ν i x hS hE]
    change _ = ∫⁻ _ in S, productBelief ν i x E ∂ν i
    rw [setLIntegral_const, mul_comm]

/-- Under a product prior types are independent in the sense of Definition 6.1. -/
theorem typesIndependent_productPrior (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] : TypesIndependent (Measure.pi ν) (productBelief ν) := by
  intro i x
  ext E hE
  rw [Measure.map_apply (measurable_others i) hE]
  have := productPrior_rect ν i x MeasurableSet.univ hE
  simp only [Set.mem_univ, true_and, measure_univ, one_mul] at this
  exact this.symm

omit [Fintype ι] in
/-- If types are independent in the sense of Definition 6.1, the event that the types of a set of
agents lie in given sets has the product of the probabilities. -/
theorem typesIndependent_finset [Finite ι] {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hc : IsConditional μ β)
    (hI : TypesIndependent μ β) {S : (i : ι) → Set (Θ i)} (hS : ∀ i, MeasurableSet (S i))
    (s : Finset ι) :
    μ {θ | ∀ j ∈ s, θ j ∈ S j} = ∏ j ∈ s, μ.map (fun θ => θ j) (S j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hE : MeasurableSet {o : Others Θ i | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} := by
      have : {o : Others Θ i | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} =
          ⋂ j : {j // j ≠ i}, {o | (j : ι) ∈ s → o j ∈ S j} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun j => ?_
      by_cases hj : (j : ι) ∈ s
      · have := (measurable_pi_apply j : Measurable fun o : Others Θ i => o j) (hS j)
        simp only [hj, true_imp_iff]
        exact this
      · simp [hj]
    have h1 : {θ : (i : ι) → Θ i | ∀ j ∈ s, θ j ∈ S j} =
        others i ⁻¹' {o | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} := by
      ext θ
      exact ⟨fun h j hj => h j hj, fun h j hj => h ⟨j, fun e => hi (e ▸ hj)⟩ hj⟩
    have h2 : {θ : (i : ι) → Θ i | ∀ j ∈ insert i s, θ j ∈ S j} =
        {θ | θ i ∈ S i ∧ others i θ ∈ {o | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j}} := by
      ext θ
      simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => Set.ext_iff.1 h1 θ
    rw [h2, hc.disintegrates i _ _ (hS i) hE, Finset.prod_insert hi, ← ih, h1,
      ← Measure.map_apply (measurable_others i) hE]
    simp only [hI i]
    rw [setLIntegral_const, mul_comm]

/-- **Definition 6.1 means mutual independence** (Börgers, p. 114): the beliefs of every agent are
the marginal distribution of the others' types if and only if the prior is the product of its
marginal distributions and the beliefs are the corresponding products. -/
theorem claim_6_2_independent_iff_product {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hc : IsConditional μ β) :
    TypesIndependent μ β ↔ μ = Measure.pi (fun i => μ.map fun θ => θ i) ∧
      β = productBelief fun i => μ.map fun θ => θ i := by
  have hp : ∀ i, IsProbabilityMeasure (μ.map fun θ => θ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  constructor
  · intro hI
    have h1 : μ = Measure.pi (fun i => μ.map fun θ => θ i) := by
      refine (Measure.pi_eq fun S hS => ?_).symm
      have := typesIndependent_finset hc hI hS Finset.univ
      rw [← this]
      congr 1
      ext θ
      simp
    refine ⟨h1, funext fun i => funext fun x => ?_⟩
    have h2 := typesIndependent_productPrior (fun i => μ.map fun θ => θ i) i x
    rw [h2, ← h1, hI i x]
  · rintro ⟨h1, h2⟩ i x
    rw [h2]
    have h3 := typesIndependent_productPrior (fun i => μ.map fun θ => θ i) i x
    rwa [← h1] at h3

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The revelation principle

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.2 (pp. 114-115). The
designer proposes a game and a Bayesian equilibrium of it; then truth telling is a Bayesian
equilibrium of the corresponding direct mechanism.

A game has message sets `M i`, an outcome function `g` and payments `τ`. An extensive game enters
through the plans of action of its players.

* `revelation_principle`: pure strategies. No measurability or integrability is needed.
* `revelation_principle_mixed`: mixed strategies, independent across agents. The outcome is then
  random at given types, so the direct mechanism maps type vectors into probability distributions
  over `A` (the alternatives of p. 116) and the expected payments.
* `isBIC_iff_truthful`: Definition 6.3 says that truth telling is an equilibrium of the direct
  mechanism.
* `isBIC_of_dominant`: a dominant strategy incentive-compatible mechanism is Bayesian
  incentive-compatible for all beliefs (used on p. 118).
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} {Θ M : ι → Type*} [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]

/-- The messages sent at the type vector `θ` if the agents follow the strategies `σ`. -/
def messages (σ : (i : ι) → Θ i → M i) (θ : (i : ι) → Θ i) : (i : ι) → M i := fun j => σ j (θ j)

/-- **Bayesian equilibrium** (Börgers, p. 114) in pure strategies of the game with message sets
`M i`, outcome function `g` and payments `τ`: no type of any agent gains by another message. -/
def IsBayesianEquilibrium (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → M i) → A) (τ : ι → ((i : ι) → M i) → ℝ) (σ : (i : ι) → Θ i → M i) : Prop :=
  ∀ i (x : Θ i) (m : M i),
    ∫ o, (u i (g (Function.update (messages σ (glue i x o)) i m)) x -
        τ i (Function.update (messages σ (glue i x o)) i m)) ∂β i x ≤
      ∫ o, (u i (g (messages σ (glue i x o))) x - τ i (messages σ (glue i x o))) ∂β i x

omit [∀ i, MeasurableSpace (Θ i)] in
theorem messages_update (σ : (i : ι) → Θ i → M i) (i : ι) (x r : Θ i) (o : Others Θ i) :
    Function.update (messages σ (glue i x o)) i (σ i r) = messages σ (glue i r o) := by
  funext j
  by_cases h : j = i
  · subst h; simp [messages]
  · rw [Function.update_of_ne h, messages, messages, glue_ne i x o ⟨j, h⟩, glue_ne i r o ⟨j, h⟩]

/-- **The revelation principle** (Börgers, pp. 114-115). If `σ` is a Bayesian equilibrium of a game,
the direct mechanism that maps types into the equilibrium outcome and payments is Bayesian
incentive-compatible. By construction it has the same decision and payments at every type vector. -/
theorem revelation_principle {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {u : (i : ι) → A → Θ i → ℝ} {g : ((i : ι) → M i) → A} {τ : ι → ((i : ι) → M i) → ℝ}
    {σ : (i : ι) → Θ i → M i} (h : IsBayesianEquilibrium β u g τ σ) :
    IsBIC β u (fun θ => g (messages σ θ)) fun i θ => τ i (messages σ θ) := by
  intro i x r
  have := h i x (σ i r)
  simp only [messages_update] at this
  exact this

/-- Definition 6.3 (Börgers, p. 115): a direct mechanism is Bayesian incentive-compatible if and
only if truth telling is a Bayesian equilibrium of the game in which the agents report types. -/
theorem isBIC_iff_truthful {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsBIC β u q t ↔ IsBayesianEquilibrium β u q t fun _ x => x :=
  forall₃_congr fun i x r => by
    have := fun o => messages_update (fun (j : ι) (y : Θ j) => y) i x r o
    simp only [this]
    rfl

/-- A mechanism in which truth telling is a dominant strategy is Bayesian incentive-compatible for
all beliefs for which the expectations exist (used by Börgers, p. 118). -/
theorem isBIC_of_dominant {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} (hu : HasInterimUtility β u q)
    (ht : HasInterimPayments β t)
    (h : ∀ θ i (r : Θ i), u i (q (Function.update θ i r)) (θ i) - t i (Function.update θ i r) ≤
      u i (q θ) (θ i) - t i θ) : IsBIC β u q t := by
  intro i x r
  refine integral_mono ((hu i x r).sub (ht i x r)) ((hu i x x).sub (ht i x x)) fun o => ?_
  have := h (glue i x o) i r
  rwa [Krishna.InterdependentMechanisms.glue_update, glue_self] at this

/-! ## Mixed strategies -/

variable [Fintype ι] [∀ i, MeasurableSpace (M i)]

/-- The distribution of the messages at the type vector `θ` if the agents mix independently
according to `σ`. -/
noncomputable def mixedMessages (σ : (i : ι) → Θ i → Measure (M i)) (θ : (i : ι) → Θ i) :
    Measure ((i : ι) → M i) := Measure.pi fun j => σ j (θ j)

/-- **Bayesian equilibrium in mixed strategies** (Börgers, p. 114): no type of any agent gains by
another probability distribution `ν` over messages. -/
def IsMixedEquilibrium (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
    (g : ((i : ι) → M i) → A) (τ : ι → ((i : ι) → M i) → ℝ)
    (σ : (i : ι) → Θ i → Measure (M i)) : Prop :=
  ∀ i (x : Θ i) (ν : Measure (M i)), IsProbabilityMeasure ν →
    ∫ o, ∫ m, (u i (g m) x - τ i m)
        ∂Measure.pi (Function.update (fun j => σ j (glue i x o j)) i ν) ∂β i x ≤
      ∫ o, ∫ m, (u i (g m) x - τ i m) ∂mixedMessages σ (glue i x o) ∂β i x

/-- **The revelation principle for mixed strategies** (Börgers, pp. 114-115). Let `σ` be a Bayesian
equilibrium in mixed strategies. The direct mechanism that maps `θ` into the equilibrium
distribution of the decision and the expected equilibrium payments is Bayesian
incentive-compatible; the utility of a distribution over `A` is expected utility. -/
theorem revelation_principle_mixed [MeasurableSpace A]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} {u : (i : ι) → A → Θ i → ℝ}
    {g : ((i : ι) → M i) → A} {τ : ι → ((i : ι) → M i) → ℝ} {σ : (i : ι) → Θ i → Measure (M i)}
    (hσ : ∀ i x, IsProbabilityMeasure (σ i x)) (hg : Measurable g)
    (hum : ∀ i x, Measurable fun a => u i a x)
    (hu : ∀ i x θ, Integrable (fun m => u i (g m) x) (mixedMessages σ θ))
    (hτ : ∀ i θ, Integrable (τ i) (mixedMessages σ θ)) (h : IsMixedEquilibrium β u g τ σ) :
    IsBIC β (fun i (Q : Measure A) x => ∫ a, u i a x ∂Q) (fun θ => (mixedMessages σ θ).map g)
      fun i θ => ∫ m, τ i m ∂mixedMessages σ θ := by
  have key : ∀ i x θ, ∫ a, u i a x ∂(mixedMessages σ θ).map g - ∫ m, τ i m ∂mixedMessages σ θ =
      ∫ m, (u i (g m) x - τ i m) ∂mixedMessages σ θ := by
    intro i x θ
    rw [integral_map hg.aemeasurable (hum i x).aestronglyMeasurable,
      integral_sub (hu i x θ) (hτ i θ)]
  intro i x r
  have h1 := h i x (σ i r) (hσ i r)
  have h2 : ∀ o, Function.update (fun j => σ j (glue i x o j)) i (σ i r) =
      fun j => σ j (glue i r o j) := fun o => messages_update σ i x r o
  simp only [h2] at h1
  simp only [interimUtility, key]
  exact h1

/-- The hypotheses of the revelation principle can be met: a game with a random equilibrium. A
single agent with one type picks one of two worthless alternatives with equal probability. -/
theorem revelation_principle_instance :
    let σ : Unit → Unit → Measure Bool := fun _ _ =>
      (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false
    (∀ i x, IsProbabilityMeasure (σ i x)) ∧
      IsMixedEquilibrium (Θ := fun _ : Unit => Unit) (fun _ _ => Measure.dirac fun _ => ())
        (fun _ (_ : Bool) _ => 0) (fun m => m ()) (fun _ _ => 0) σ := by
  refine ⟨fun _ _ => ⟨by simp [ENNReal.inv_two_add_inv_two]⟩, fun i x ν _ => by simp⟩

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent types: characterising Bayesian incentive compatibility

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.3 (pp. 116-118).

* `interimDecision` is the distribution `Qᵢ(θᵢ)` of (6.1); `interimPayment` with a truthful report
  is `Tᵢ(θᵢ)` of (6.2). With independent types the direct mechanism is Bayesian incentive-compatible
  if and only if each `(Qᵢ, Tᵢ)` is incentive-compatible in the sense of Chapter 5
  (`isBIC_iff_interim`), with the probability distributions over `A` as alternatives.
* `proposition_6_1`: Rochet's theorem for the interim rules.
* `claim_6_3_two_classes`, `claim_6_3_two_alternatives`, `claim_6_3_single_unit`: the cases in which
  the type sets are one-dimensional; a rule is then implementable if and only if it is monotone.
* `claim_6_3_participation`: individual rationality through the lowest type.
* `claim_6_3_deficit`: the argument of p. 118 against ex post budget balance.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open IncentiveCompatibility
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
  [MeasurableSpace A]

/-- **(6.1)** (Börgers, p. 116). The probability distribution over `A` which agent `i` with type `x`
expects from the report `r`. For `r = x` this is `Qᵢ(x)`. -/
noncomputable def interimDecision (β : (i : ι) → Θ i → Measure (Others Θ i))
    (q : ((i : ι) → Θ i) → A) (i : ι) (x r : Θ i) : Measure A :=
  (β i x).map fun o => q (glue i r o)

/-- The expected utility of a probability distribution `Q` over `A` for the type `x` of agent `i`:
the alternatives of Chapter 5 are now probability distributions (Börgers, p. 116). -/
noncomputable def lotteryUtility (u : (i : ι) → A → Θ i → ℝ) (i : ι) (Q : Measure A)
    (x : Θ i) : ℝ := ∫ a, u i a x ∂Q

variable (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
  (q : ((i : ι) → Θ i) → A) in
/-- The decision rule and the utilities are measurable, and the expected utilities of all types and
all reports exist. The book does not discuss these questions. -/
structure IsRegularRule : Prop where
  measurable_q : Measurable q
  measurable_u : ∀ i x, Measurable fun a => u i a x
  integrable : HasInterimUtility β u q

variable {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
  {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}

omit [MeasurableSpace A] [DecidableEq ι] in
/-- If types are independent, the beliefs of two types of an agent are the same (Börgers,
pp. 116-117). -/
theorem TypesIndependent.belief_eq (hI : TypesIndependent μ β) (i : ι) (x x' : Θ i) :
    β i x = β i x' := (hI i x).trans (hI i x').symm

theorem measurable_section (hq : Measurable q) (i : ι) (r : Θ i) :
    Measurable fun o => q (glue i r o) := hq.comp (measurable_glue_right i r)

/-- (6.1) as printed (Börgers, p. 116): the probability of the set `B` of alternatives is the
integral of the indicator function of `q(r, θ₋ᵢ) ∈ B`. -/
theorem equation_6_1 (hq : Measurable q) (i : ι) (x r : Θ i) {B : Set A} (hB : MeasurableSet B) :
    interimDecision β q i x r B = ∫⁻ o, {o | q (glue i r o) ∈ B}.indicator 1 o ∂β i x := by
  rw [interimDecision, Measure.map_apply (measurable_section hq i r) hB]
  exact (lintegral_indicator_one (measurable_section hq i r hB)).symm

/-- The expected utility of the interim distribution is the interim expected utility. -/
theorem lotteryUtility_interimDecision (hq : IsRegularRule β u q) (i : ι) (x x' r : Θ i) :
    lotteryUtility u i (interimDecision β q i x r) x' = ∫ o, u i (q (glue i r o)) x' ∂β i x :=
  integral_map (measurable_section hq.measurable_q i r).aemeasurable
    (hq.measurable_u i x').aestronglyMeasurable

/-- With independent types the interim distribution and the interim payment depend on the report
only (Börgers, pp. 116-117). -/
theorem claim_6_3_beliefs (hI : TypesIndependent μ β) (i : ι) (x x' r : Θ i) :
    interimDecision β q i x r = interimDecision β q i x' r ∧
      interimPayment β t i x r = interimPayment β t i x' r := by
  simp only [interimDecision, interimPayment, hI.belief_eq i x x', and_self]

/-- With independent types, a type `x` who reports `r` gets the utility of the alternative `Qᵢ(r)`
at the price `Tᵢ(r)`. -/
theorem interimUtility_eq_of_independent (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (ht : HasInterimPayments β t) (i : ι) (x r : Θ i) : interimUtility β u q t i x r =
      lotteryUtility u i (interimDecision β q i r r) x - interimPayment β t i r r := by
  rw [interimUtility_eq hq.integrable ht, ← lotteryUtility_interimDecision hq,
    (claim_6_3_beliefs hI i x r r (q := q) (t := t)).1,
    (claim_6_3_beliefs hI i x r r (q := q) (t := t)).2]

/-- **The reduction to Chapter 5** (Börgers, p. 116): with independent types a direct mechanism is
Bayesian incentive-compatible if and only if for every agent the interim rules `(Qᵢ, Tᵢ)` are
incentive-compatible in the sense of Definition 5.2. -/
theorem isBIC_iff_interim (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (ht : HasInterimPayments β t) : IsBIC β u q t ↔ ∀ i, IsIncentiveCompatible (lotteryUtility u i)
      (fun r => interimDecision β q i r r) fun r => interimPayment β t i r r := by
  simp only [IsBIC, IsIncentiveCompatible, interimUtility_eq_of_independent hI hq ht]

/-- Interim payment rules `Tᵢ` can be chosen freely: agent `i` pays `Tᵢ(θᵢ)` whatever the types of
the others. -/
theorem ownPayment_interim (hβ : ∀ i x, IsProbabilityMeasure (β i x)) (T : (i : ι) → Θ i → ℝ) :
    HasInterimPayments β (fun i θ => T i (θ i)) ∧
      ∀ i x r, interimPayment β (fun i θ => T i (θ i)) i x r = T i r := by
  constructor
  · intro i x r
    simp only [glue_self]
    exact integrable_const _
  · intro i x r
    simp only [interimPayment, glue_self, integral_const, probReal_univ, one_smul]

/-- **Proposition 6.1** (Börgers, p. 116). Let types be independent. A decision rule `q` is part of
a Bayesian incentive-compatible direct mechanism if and only if it is interim cyclically monotone:
for every agent the rule `Qᵢ`, whose alternatives are probability distributions over `A`, is
cyclically monotone. Payments are required to have interim expectations. -/
theorem proposition_6_1 (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i, CyclicallyMonotone (lotteryUtility u i) fun r => interimDecision β q i r r := by
  constructor
  · rintro ⟨t, ht, h⟩ i
    exact (proposition_5_2 _ _).1 ⟨_, (isBIC_iff_interim hI hq ht).1 h i⟩
  · intro h
    choose T hT using fun i => (proposition_5_2 _ _).2 (h i)
    obtain ⟨h1, h2⟩ := ownPayment_interim hμ.prob T
    refine ⟨fun i θ => T i (θ i), h1, (isBIC_iff_interim hI hq h1).2 fun i => ?_⟩
    simp only [h2]
    exact hT i

/-- The condition of Proposition 6.1 written out as in the book (Börgers, p. 116): for every finite
sequence of types which ends where it starts, the sum of
`∫ uᵢ(a, θᵢ^{κ+1}) dQᵢ(θᵢ^κ) - ∫ uᵢ(a, θᵢ^κ) dQᵢ(θᵢ^κ)` is not positive. -/
theorem proposition_6_1_display (i : ι) :
    CyclicallyMonotone (lotteryUtility u i) (fun r => interimDecision β q i r r) ↔
      ∀ (k : ℕ) (θ : ℕ → Θ i), θ k = θ 0 → ∑ κ ∈ Finset.range k,
        (∫ a, u i a (θ (κ + 1)) ∂interimDecision β q i (θ κ) (θ κ) -
          ∫ a, u i a (θ κ) ∂interimDecision β q i (θ κ) (θ κ)) ≤ 0 := Iff.rfl

/-! ## One-dimensional type sets -/

/-- `Qᵢ(r)` as an element of the set `Δ(A)` of probability distributions. -/
noncomputable def interimLottery (hβ : ∀ i x, IsProbabilityMeasure (β i x)) (hq : Measurable q)
    (i : ι) (r : Θ i) : ProbabilityMeasure A :=
  ⟨interimDecision β q i r r, by
    have := hβ i r
    exact (Measure.isProbabilityMeasure_map_iff (measurable_section hq i r).aemeasurable).2 this⟩

/-- With independent types, a rule is implementable if and only if for each agent the rule with
values in `Δ(A)` is implementable in the sense of Chapter 5. -/
theorem implementable_iff_lotteries (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i, Implementable (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
        (interimLottery hμ.prob hq.measurable_q i) := by
  rw [proposition_6_1 hμ hI hq]
  exact forall_congr' fun i => (proposition_5_2 _ _).symm

omit [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] in
open Classical in
/-- **Two indifference classes** (Börgers, p. 117). Suppose that from the point of view of agent `i`
the alternatives form two indifference sets, `W` and its complement, whatever the type: `x` gets
`c x` outside `W` and `c x + w x` in `W`. If different types have different `w`, the type set is
one-dimensional with respect to the order of `Δ(A)` by the probability of `W`. -/
theorem claim_6_3_two_classes {i : ι} {W : Set A} (hW : MeasurableSet W) {c w : Θ i → ℝ}
    (hw : Function.Injective w) (hu : ∀ a x, u i a x = c x + if a ∈ W then w x else 0) :
    OneDimensional (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      fun Q Q' => (Q' : Measure A).real W ≤ (Q : Measure A).real W := by
  have key : ∀ (Q : ProbabilityMeasure A) x,
      lotteryUtility u i Q x = c x + (Q : Measure A).real W * w x := by
    intro Q x
    have h1 : ∀ a, u i a x = c x + W.indicator (fun _ => w x) a := fun a => by
      rw [hu, Set.indicator_apply]
    simp only [lotteryUtility, h1]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hW),
      integral_indicator_const _ hW]
    simp
  intro x x' hne
  have hh : ∀ y y', w y' < w y → HigherType (fun (Q : ProbabilityMeasure A) x =>
      lotteryUtility u i Q x) (fun Q Q' => (Q' : Measure A).real W ≤ (Q : Measure A).real W)
      y y' := by
    intro y y' h
    refine ⟨fun Q Q' hQ => ?_, fun Q Q' hQ => ?_⟩
    · have := lt_of_not_ge hQ.2
      simp only [key]
      nlinarith
    · have := le_antisymm hQ.1 hQ.2
      simp only [key, this]
      simp
  rcases lt_or_gt_of_ne (hw.ne hne) with h | h
  · exact Or.inr (hh _ _ h)
  · exact Or.inl (hh _ _ h)

open Classical in
/-- **Monotone rules are the implementable ones** (Börgers, p. 117) if every agent divides the
alternatives into two indifference sets: agent `i` with type `x` gains `w i x` if the alternative is
in `W i`. With independent types, `q` is part of a Bayesian incentive-compatible mechanism if and
only if for every agent the interim probability of `W i` is increasing in `w i`. -/
theorem claim_6_3_monotone_iff (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) {W : ι → Set A} (hW : ∀ i, MeasurableSet (W i))
    {c w : (i : ι) → Θ i → ℝ} (hw : ∀ i, Function.Injective (w i))
    (hu : ∀ i a x, u i a x = c i x + if a ∈ W i then w i x else 0) (hA : ∀ i, (W i).Nonempty)
    (hA' : ∀ i, (W i)ᶜ.Nonempty) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i x x', w i x' < w i x →
        (interimDecision β q i x' x').real (W i) ≤ (interimDecision β q i x x).real (W i) := by
  rw [implementable_iff_lotteries hμ hI hq]
  refine forall_congr' fun i => ?_
  have h1 := claim_6_3_two_classes (hW i) (hw i) (hu i)
  rw [(claim_5_6_equivalences (isCompleteTransitive_of_function
    fun Q : ProbabilityMeasure A => (Q : Measure A).real (W i)) h1 _).1]
  obtain ⟨a, ha⟩ := hA i
  obtain ⟨b, hb⟩ := hA' i
  let Qa : ProbabilityMeasure A := ⟨Measure.dirac a, inferInstance⟩
  let Qb : ProbabilityMeasure A := ⟨Measure.dirac b, inferInstance⟩
  have ea : (Qa : Measure A).real (W i) = 1 := by
    change (Measure.dirac a).real (W i) = 1
    simp [Measure.real, Measure.dirac_apply' a (hW i), ha]
  have eb : (Qb : Measure A).real (W i) = 0 := by
    change (Measure.dirac b).real (W i) = 0
    have : b ∉ W i := hb
    simp [Measure.real, Measure.dirac_apply' b (hW i), this]
  have hs : StrictPart (fun Q Q' : ProbabilityMeasure A =>
      (Q' : Measure A).real (W i) ≤ (Q : Measure A).real (W i)) Qa Qb := by
    refine ⟨?_, ?_⟩
    · change (Qb : Measure A).real (W i) ≤ (Qa : Measure A).real (W i)
      rw [ea, eb]; exact zero_le_one
    · change ¬ (Qa : Measure A).real (W i) ≤ (Qb : Measure A).real (W i)
      rw [ea, eb]; norm_num
  have hd : ∀ x, lotteryUtility u i Qa x - lotteryUtility u i Qb x = w i x := by
    intro x
    have m1 : Measurable fun a => u i a x := hq.measurable_u i x
    have hb' : b ∉ W i := hb
    change ∫ a, u i a x ∂Measure.dirac a - ∫ a, u i a x ∂Measure.dirac b = w i x
    rw [integral_dirac' _ _ m1.stronglyMeasurable, integral_dirac' _ _ m1.stronglyMeasurable, hu,
      hu]
    simp [ha, hb']
  have h2 : ∀ x x', HigherType (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      (fun Q Q' => (Q' : Measure A).real (W i) ≤ (Q : Measure A).real (W i)) x x' ↔
      w i x' < w i x := by
    intro x x'
    rw [claim_5_6_marginal_utility_order h1 hs x x', hd, hd]
  exact forall₂_congr fun x x' => by rw [h2]; rfl

/-- **Two alternatives** (Börgers, p. 117): with `A = {false, true}` the hypotheses of
`claim_6_3_monotone_iff` hold as soon as different types of an agent have different utility
differences between the alternatives. -/
theorem claim_6_3_two_alternatives {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]
    {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {u : (i : ι) → Bool → Θ i → ℝ} {q : ((i : ι) → Θ i) → Bool} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (hw : ∀ i, Function.Injective fun x => u i true x - u i false x) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i x x', u i true x' - u i false x' < u i true x - u i false x →
        (interimDecision β q i x' x').real {true} ≤ (interimDecision β q i x x).real {true} :=
  claim_6_3_monotone_iff hμ hI hq (W := fun _ => {true}) (c := fun i x => u i false x)
    (fun _ => measurableSet_singleton _) hw (fun i a x => by cases a <;> simp)
    (fun _ => ⟨true, rfl⟩) fun _ => ⟨false, by simp⟩

/-- **The single unit auction** (Börgers, p. 117): an alternative is the agent who gets the good, or
`none`. Agent `i` with valuation `v i x` cares only whether `i` gets the good. A rule is part of a
Bayesian incentive-compatible mechanism if and only if every agent's interim probability of getting
the good is increasing in the valuation. -/
theorem claim_6_3_single_unit [Finite ι] {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {v : (i : ι) → Θ i → ℝ} {q : ((i : ι) → Θ i) → Option ι} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hq : Measurable q) (hv : ∀ i, Function.Injective (v i)) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧
        IsBIC β (fun i a x => if a = some i then v i x else 0) q t) ↔
      ∀ i x x', v i x' < v i x → (interimDecision β q i x' x').real {some i} ≤
        (interimDecision β q i x x).real {some i} := by
  have hreg : IsRegularRule β (fun i a x => if a = some i then v i x else 0) q := by
    refine ⟨hq, fun i x => measurable_of_finite _, fun i x r => ?_⟩
    have := hμ.prob i x
    refine Integrable.of_bound ((measurable_of_finite fun a : Option ι =>
      if a = some i then v i x else 0).comp (measurable_section hq i r)).aestronglyMeasurable
      |v i x| (Filter.Eventually.of_forall fun o => ?_)
    split_ifs <;> simp
  refine claim_6_3_monotone_iff hμ hI hreg (W := fun i => {some i}) (c := fun _ _ => 0)
    (fun i => measurableSet_singleton _) hv (fun i a x => ?_) (fun i => ⟨some i, rfl⟩)
    fun i => ⟨none, by simp⟩
  simp only [Set.mem_singleton_iff, zero_add]

/-! ## Individual rationality and deficits -/

/-- **Individual rationality through the lowest type** (Börgers, p. 118; Proposition 5.9). Let types
be independent, let `Δ(A)` be ordered by `R`, let `low` be the lowest type of agent `i` and let the
outside option `αᵢ` be the worst element of `Δ(A)`. Then all types of agent `i` participate if and
only if the type `low` does. -/
theorem claim_6_3_participation (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) (ht : HasInterimPayments β t) (hB : IsBIC β u q t) {i : ι}
    {R : ProbabilityMeasure A → ProbabilityMeasure A → Prop} {low : Θ i} {α : ProbabilityMeasure A}
    (hlow : ∀ x, x ≠ low →
      HigherType (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x) R x low)
    (hworst : ∀ Q, Q ≠ α → R Q α) :
    (∀ x, ∫ a, u i a x ∂(α : Measure A) ≤ interimUtility β u q t i x x) ↔
      ∫ a, u i a low ∂(α : Measure A) ≤ interimUtility β u q t i low low := by
  have h1 : IsIncentiveCompatible (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      (interimLottery hμ.prob hq.measurable_q i) (fun r => interimPayment β t i r r) :=
    (isBIC_iff_interim hI hq ht).1 hB i
  have h2 := proposition_5_9 hlow hworst h1
  simp only [interimUtility_eq_of_independent hI hq ht]
  exact h2

/-- **The argument against budget balance** (Börgers, p. 118, the logic of Propositions 3.7 and
3.12), for the decision rule `q`. Suppose that revenue equivalence holds for `q` (the conclusion of
Proposition 6.2), that `(q, t)` is Bayesian incentive-compatible, that every agent has a type for
which the participation constraint binds in `(q, t)`, and that `(q, t)` has an expected deficit.
Then every Bayesian incentive-compatible and individually rational mechanism with the rule `q` has
an expected deficit; so none is ex ante or ex post budget balanced. The book asks for "either a zero
surplus or a deficit in all states"; the deficit must have positive probability. -/
theorem claim_6_3_deficit [Fintype ι] [IsProbabilityMeasure μ] (hμ : IsConditional μ β)
    (hq : IsRegularRule β u q) (ht : HasInterimPayments β t) (hB : IsBIC β u q t)
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ)
    {α : ι → ProbabilityMeasure A} {low : (i : ι) → Θ i}
    (hbind : ∀ i, interimUtility β u q t i (low i) (low i) = ∫ a, u i a (low i) ∂(α i : Measure A))
    (hdef : ∫ θ, ∑ i, t i θ ∂μ < 0)
    (hRE : ∀ t₁ t₂ : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t₁ → HasInterimPayments β t₂ →
      IsBIC β u q t₁ → IsBIC β u q t₂ → ∀ i, ∃ τ : ℝ, ∀ x,
        interimPayment β t₂ i x x = interimPayment β t₁ i x x + τ)
    {t' : ι → ((i : ι) → Θ i) → ℝ} (ht' : HasInterimPayments β t') (hB' : IsBIC β u q t')
    (hIR : IsIR β u q t' α) (htm' : ∀ i, Measurable (t' i)) (hti' : ∀ i, Integrable (t' i) μ) :
    ∫ θ, ∑ i, t' i θ ∂μ < 0 ∧ ¬ IsExAnteBB μ t' ∧ ¬ IsExPostBB t' := by
  have hle : ∀ i, ∫ θ, t' i θ ∂μ ≤ ∫ θ, t i θ ∂μ := by
    intro i
    obtain ⟨τ, hτ⟩ := hRE t t' ht ht' hB hB' i
    have h1 := hIR i (low i)
    rw [← hbind i, interimUtility_eq hq.integrable ht, interimUtility_eq hq.integrable ht',
      hτ] at h1
    have h2 : τ ≤ 0 := by linarith
    obtain ⟨-, h3, h4⟩ := hμ.integral_eq i (htm i) (hti i)
    obtain ⟨-, h5, h6⟩ := hμ.integral_eq i (htm' i) (hti' i)
    rw [h4, h6]
    refine integral_mono h5 h3 fun x => ?_
    have := hτ x
    unfold interimPayment at this
    simp only
    linarith
  have h1 : ∫ θ, ∑ i, t' i θ ∂μ < 0 := by
    rw [integral_finsetSum _ fun i _ => hti' i]
    rw [integral_finsetSum _ fun i _ => hti i] at hdef
    exact (Finset.sum_le_sum fun i _ => hle i).trans_lt hdef
  refine ⟨h1, fun h => h1.ne h, fun h => h1.ne ?_⟩
  simp only [show ∀ θ, ∑ i, t' i θ = 0 from h, integral_zero]

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence with independent types

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.2 (p. 117): with
independent types, convex type sets and convex utilities the interim decision rules determine the
interim payments up to a constant for each agent.

* `proposition_6_2_printed_false`: false as printed, for the same reason as Proposition 5.8: a
  convex function on a convex set can jump at the boundary. In the counterexample the two types at
  which the payment differences differ both have positive probability.
* `proposition_6_2`: true if `uᵢ(a, ·)` is also continuous on `Θᵢ`. Continuity along the line
  segments in `Θᵢ` is enough (`proposition_6_2_lineSegments`), and so is continuity along these
  segments of the interim expected utilities (`proposition_6_2_segment`).
* `proposition_6_2_instance`: the hypotheses hold for two agents, a divisible good and types that
  are uniform on `[0, 1]`.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open IncentiveCompatibility
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} [DecidableEq ι] [MeasurableSpace A] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {S : (i : ι) → Set (E i)}
  [∀ i, MeasurableSpace (S i)] {μ : Measure ((i : ι) → S i)}
  {β : (i : ι) → S i → Measure (Others (fun i => S i) i)} {u : (i : ι) → A → E i → ℝ}

/-- **Proposition 6.2** (Börgers, p. 117), corrected, in the form with the weakest continuity
assumption. Types are independent, `Θᵢ = S i` is a convex subset of a real vector space, `uᵢ(a, ·)`
is convex on it, and for every report the interim expected utility is continuous in the type along
each segment in `Θᵢ`. If two Bayesian incentive-compatible mechanisms have the same interim decision
rules, their interim payments differ by a constant for each agent. -/
theorem proposition_6_2_segment (hI : TypesIndependent μ β)
    (hS : ∀ i, Convex ℝ (S i)) (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hcont : ∀ i r, ∀ x ∈ S i, ∀ y ∈ S i, ContinuousOn (fun s : ℝ =>
      ∫ o, u i (q (glue i r o)) (AffineMap.lineMap x y s) ∂β i r) (Set.Icc 0 1))
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) (i : ι) :
    ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ := by
  let U : S i → E i → ℝ := fun r x => ∫ o, u i (q (glue i r o)) x ∂β i r
  have hU : ∀ r (x : S i), lotteryUtility (fun i a (x : S i) => u i a x) i
      (interimDecision β q i r r) x = U r x := fun r x => lotteryUtility_interimDecision hq i r x r
  have h1 : IsIncentiveCompatible (fun r (x : S i) => U r x) id
      (fun r => interimPayment β t i r r) := by
    intro x r
    have := (isBIC_iff_interim hI hq ht).1 hB i x r
    simp only [hU] at this
    exact this
  have h2 : IsIncentiveCompatible (fun r (x : S i) => U r x) id
      (fun r => interimPayment β t' i r r) := by
    intro x r
    have := (isBIC_iff_interim hI hq' ht').1 hB' i x r
    simp only [hQ, hU] at this
    exact this
  have hUc : ∀ r, ConvexOn ℝ (S i) (U r) := by
    intro r
    refine ⟨hS i, fun x hx y hy a b ha hb hab => ?_⟩
    have ix : Integrable (fun o => u i (q (glue i r o)) x) (β i r) := by
      have := hq.integrable i ⟨x, hx⟩ r
      rwa [hI.belief_eq i _ r] at this
    have iy : Integrable (fun o => u i (q (glue i r o)) y) (β i r) := by
      have := hq.integrable i ⟨y, hy⟩ r
      rwa [hI.belief_eq i _ r] at this
    have iz : Integrable (fun o => u i (q (glue i r o)) (a • x + b • y)) (β i r) := by
      have := hq.integrable i ⟨_, hS i hx hy ha hb hab⟩ r
      rwa [hI.belief_eq i _ r] at this
    change ∫ o, u i (q (glue i r o)) (a • x + b • y) ∂β i r ≤ _
    refine (integral_mono iz ((ix.const_mul a).add (iy.const_mul b))
      fun o => (hconv i (q (glue i r o))).2 hx hy ha hb hab).trans_eq ?_
    simp only [Pi.add_apply, smul_eq_mul, U]
    rw [integral_add (ix.const_mul a) (iy.const_mul b), integral_const_mul, integral_const_mul]
  exact (proposition_5_8_segment (hS i) hUc (hcont i) h1 _).1 h2

/-- A convex function on `[0, 1]` is bounded by its values at three points. -/
theorem convexOn_Icc_abs_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : |f s| ≤ 2 * (|f 0| + |f (1 / 2)| + |f 1|) := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a0 := abs_nonneg (f 0)
  have a1 := abs_nonneg (f 1)
  have ah := abs_nonneg (f (1 / 2))
  have b0 := le_abs_self (f 0)
  have b1 := le_abs_self (f 1)
  have bh := neg_abs_le (f (1 / 2))
  obtain ⟨h0, h1⟩ := hs
  have hup : f s ≤ (1 - s) * f 0 + s * f 1 := by
    have := hf.2 m0 m1 (sub_nonneg.2 h1) h0 (by ring)
    simpa using this
  rw [abs_le]
  constructor
  · rcases le_total s (1 / 2) with h | h
    · have hd : 0 < 1 - s := by linarith
      have h2 := hf.2 ⟨h0, h1⟩ m1
        (show (0 : ℝ) ≤ 1 / 2 / (1 - s) by positivity)
        (show (0 : ℝ) ≤ (1 / 2 - s) / (1 - s) from div_nonneg (by linarith) hd.le)
        (by field_simp; ring)
      have e : (1 / 2 / (1 - s)) • s + ((1 / 2 - s) / (1 - s)) • (1 : ℝ) = 1 / 2 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at h2
      simp only [smul_eq_mul] at h2
      have h3 : (1 - s) * f (1 / 2) ≤ 1 / 2 * f s + (1 / 2 - s) * f 1 := by
        have := mul_le_mul_of_nonneg_left h2 hd.le
        refine this.trans_eq ?_
        field_simp
      nlinarith
    · have hd : 0 < s := by linarith
      have h2 := hf.2 ⟨h0, h1⟩ m0
        (show (0 : ℝ) ≤ 1 / 2 / s by positivity)
        (show (0 : ℝ) ≤ (s - 1 / 2) / s from div_nonneg (by linarith) hd.le)
        (by field_simp; ring)
      have e : (1 / 2 / s) • s + ((s - 1 / 2) / s) • (0 : ℝ) = 1 / 2 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at h2
      simp only [smul_eq_mul] at h2
      have h3 : s * f (1 / 2) ≤ 1 / 2 * f s + (s - 1 / 2) * f 0 := by
        have := mul_le_mul_of_nonneg_left h2 hd.le
        refine this.trans_eq ?_
        field_simp
      nlinarith
  · nlinarith

/-- If all utilities `uᵢ(a, ·)` are convex and continuous along the segments in `Θᵢ`, so is the
interim expected utility of every report. -/
theorem interim_continuousOn_segment (hI : TypesIndependent μ β) (hS : ∀ i, Convex ℝ (S i))
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun s : ℝ => u i a (AffineMap.lineMap x y s)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q) (i : ι)
    (r : S i) {x y : E i} (hx : x ∈ S i) (hy : y ∈ S i) : ContinuousOn (fun s : ℝ =>
      ∫ o, u i (q (glue i r o)) (AffineMap.lineMap x y s) ∂β i r) (Set.Icc 0 1) := by
  have hi : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun o => u i (q (glue i r o)) (AffineMap.lineMap x y s)) (β i r) := by
    intro s hs
    have := hq.integrable i ⟨_, (hS i).lineMap_mem hx hy hs⟩ r
    rwa [hI.belief_eq i _ r] at this
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine continuousOn_of_dominated (bound := fun o =>
    2 * (|u i (q (glue i r o)) (AffineMap.lineMap x y (0 : ℝ))| +
      |u i (q (glue i r o)) (AffineMap.lineMap x y (1 / 2 : ℝ))| +
      |u i (q (glue i r o)) (AffineMap.lineMap x y (1 : ℝ))|))
    (fun s hs => (hi s hs).aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun o => ?_)
    ((((hi 0 m0).abs.add (hi _ mh).abs).add (hi 1 m1).abs).const_mul 2)
    (Filter.Eventually.of_forall fun o => hcont i _ x hx y hy)
  exact convexOn_Icc_abs_le (revenue_convexOn_segment (hS i) (hconv i _) ⟨x, hx⟩ ⟨y, hy⟩) hs

/-- **Proposition 6.2** (Börgers, p. 117), corrected: utilities are convex in the type and
continuous along each line segment in the convex set of types. -/
theorem proposition_6_2_lineSegments (hI : TypesIndependent μ β)
    (hS : ∀ i, Convex ℝ (S i)) (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun s : ℝ => u i a (AffineMap.lineMap x y s)) (Set.Icc 0 1))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) (i : ι) :
    ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ :=
  proposition_6_2_segment hI hS hconv
    (fun i r _ hx _ hy => interim_continuousOn_segment hI hS hconv hcont hq i r hx hy)
    hq hq' ht ht' hB hB' hQ i

/-- **Proposition 6.2** (Börgers, p. 117), corrected. Types are independent, each `Θᵢ` is a convex
subset of a finite-dimensional Euclidean space, and each `uᵢ(a, ·)` is convex and *continuous* on
`Θᵢ`. If two Bayesian incentive-compatible mechanisms have the same interim decision rules, then for
every agent the interim expected payments differ by a constant. The book omits continuity. -/
theorem proposition_6_2 {n : ι → ℕ} {S : (i : ι) → Set (EuclideanSpace ℝ (Fin (n i)))}
    {μ : Measure ((i : ι) → S i)} {β : (i : ι) → S i → Measure (Others (fun i => S i) i)}
    {u : (i : ι) → A → EuclideanSpace ℝ (Fin (n i)) → ℝ} (_hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hS : ∀ i, Convex ℝ (S i))
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a)) (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) :
    ∀ i, ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ :=
  proposition_6_2_lineSegments hI hS hconv
    (fun i a _ hx _ hy => (hcont i a).comp AffineMap.lineMap_continuous.continuousOn
      fun _ hr => (hS i).lineMap_mem hx hy hr) hq hq' ht ht' hB hB' hQ

/-! ## The printed statement fails -/

/-- The distribution of each type in the counterexample: the types `0` and `1` of `[0, 1]` have
probability one half each. -/
noncomputable def endpointLaw : Measure (Set.Icc (0 : ℝ) 1) :=
  (2 : ENNReal)⁻¹ • Measure.dirac ⟨0, le_rfl, zero_le_one⟩ +
    (2 : ENNReal)⁻¹ • Measure.dirac ⟨1, zero_le_one, le_rfl⟩

theorem isProbabilityMeasure_endpointLaw : IsProbabilityMeasure endpointLaw :=
  ⟨by simp [endpointLaw, ENNReal.inv_two_add_inv_two]⟩

/-- Utilities of the counterexample: agent `0` has the convex utility that jumps at the type `1`,
agent `1` is indifferent. -/
noncomputable def twoAgentJump (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then revenueJumpUtility a x else 0

/-- Payments of the counterexample: agent `0` pays `c` if the type is `1`. -/
noncomputable def twoAgentJumpPayment (c : ℝ) (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if i = 0 ∧ 1 ≤ (θ 0 : ℝ) then c else 0

/-- **Proposition 6.2** (Börgers, p. 117) is false as printed. Two agents have independent types in
the convex set `[0, 1]` and utilities that are convex in the type. There are two Bayesian
incentive-compatible mechanisms with the same decision rule for which the interim payments of agent
`0` are equal at the type `0` and differ by one at the type `1`; both types have positive
probability. -/
theorem proposition_6_2_printed_false :
    ∃ (μ : Measure (Fin 2 → Set.Icc (0 : ℝ) 1))
      (β : (i : Fin 2) → Set.Icc (0 : ℝ) 1 → Measure (Others (fun _ => Set.Icc (0 : ℝ) 1) i))
      (u : Fin 2 → Bool → ℝ → ℝ) (q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Bool)
      (t t' : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ),
      IsProbabilityMeasure μ ∧ IsConditional μ β ∧ TypesIndependent μ β ∧
      (∀ i a, ConvexOn ℝ (Set.Icc 0 1) (u i a)) ∧
      IsRegularRule β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q ∧
      HasInterimPayments β t ∧ HasInterimPayments β t' ∧
      IsBIC β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q t ∧
      IsBIC β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q t' ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) = 0 ∨ (x : ℝ) = 1 → 0 < μ {θ | θ 0 = x}) ∧
      ¬ ∃ τ : ℝ, ∀ x, interimPayment β t' 0 x x = interimPayment β t 0 x x + τ := by
  have hp := isProbabilityMeasure_endpointLaw
  have hβ := isProbabilityMeasure_productBelief fun _ : Fin 2 => endpointLaw
  have hq1 : MeasurableSet {θ : Fin 2 → Set.Icc (0 : ℝ) 1 | 1 ≤ (θ 0 : ℝ)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply 0))
  have hq : Measurable fun θ : Fin 2 → Set.Icc (0 : ℝ) 1 => decide (1 ≤ (θ 0 : ℝ)) :=
    measurable_to_bool (by simpa [Set.preimage] using hq1)
  have hub : ∀ i a x, |twoAgentJump i a x| ≤ 1 := by
    intro i a x
    unfold twoAgentJump revenueJumpUtility
    split_ifs <;> simp
  have hreg : IsRegularRule (productBelief fun _ : Fin 2 => endpointLaw)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => twoAgentJump i a x)
      (fun θ => decide (1 ≤ (θ 0 : ℝ))) := by
    refine ⟨hq, fun i x => measurable_of_finite _, fun i x r => ?_⟩
    have := hβ i x
    exact Integrable.of_bound ((measurable_of_finite fun a : Bool => twoAgentJump i a x).comp
      (measurable_section hq i r)).aestronglyMeasurable 1 (Filter.Eventually.of_forall
        fun o => hub _ _ _)
  have hpay : ∀ c, HasInterimPayments (productBelief fun _ : Fin 2 => endpointLaw)
      (twoAgentJumpPayment c) := by
    intro c i x r
    have := hβ i x
    have hm : Measurable (twoAgentJumpPayment c i) := by
      by_cases h : i = 0
      · have e : twoAgentJumpPayment c i = fun θ => if 1 ≤ (θ 0 : ℝ) then c else 0 := by
          funext θ; simp [twoAgentJumpPayment, h]
        rw [e]
        exact Measurable.ite hq1 measurable_const measurable_const
      · have e : twoAgentJumpPayment c i = fun _ => 0 := by
          funext θ; simp [twoAgentJumpPayment, h]
        rw [e]
        exact measurable_const
    have hm' : Measurable fun o => twoAgentJumpPayment c i (glue i r o) :=
      hm.comp (measurable_glue_right (Θ := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) i r)
    refine Integrable.of_bound hm'.aestronglyMeasurable |c|
      (Filter.Eventually.of_forall fun o => ?_)
    simp only [twoAgentJumpPayment]
    split_ifs <;> simp
  have hBIC : ∀ c, 0 ≤ c → c ≤ 1 → IsBIC (productBelief fun _ : Fin 2 => endpointLaw)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => twoAgentJump i a x)
      (fun θ => decide (1 ≤ (θ 0 : ℝ))) (twoAgentJumpPayment c) := by
    intro c hc hc' i x r
    have := hβ i x
    by_cases h : i = 0
    · subst h
      have := revenueJump_incentiveCompatible hc hc' x r
      simp only [interimUtility, twoAgentJump, twoAgentJumpPayment, glue_self, true_and,
        ↓reduceIte, integral_const, probReal_univ, one_smul]
      exact this
    · simp [interimUtility, twoAgentJump, twoAgentJumpPayment, h]
  refine ⟨Measure.pi fun _ => endpointLaw, productBelief fun _ => endpointLaw, twoAgentJump,
    fun θ => decide (1 ≤ (θ 0 : ℝ)), twoAgentJumpPayment 0, twoAgentJumpPayment 1, inferInstance,
    isConditional_productPrior _, typesIndependent_productPrior _, fun i a => ?_, hreg, hpay 0,
    hpay 1, hBIC 0 le_rfl zero_le_one, hBIC 1 zero_le_one le_rfl, fun x hx => ?_, ?_⟩
  · by_cases h : i = 0
    · have : twoAgentJump i a = revenueJumpUtility a := by funext x; simp [twoAgentJump, h]
      rw [this]
      exact revenueJumpUtility_convexOn a
    · have : twoAgentJump i a = fun _ => 0 := by funext x; simp [twoAgentJump, h]
      rw [this]
      exact convexOn_const 0 (convex_Icc 0 1)
  · have h1 := (measurePreserving_eval (fun _ : Fin 2 => endpointLaw) 0).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet
    have h2 : (Measure.pi fun _ : Fin 2 => endpointLaw) {θ | θ 0 = x} = endpointLaw {x} := h1
    rw [h2, endpointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    rcases hx with hx | hx
    · have : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext hx.symm
      rw [← this]
      simp
    · have : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext hx.symm
      rw [← this]
      simp
  · rintro ⟨τ, hτ⟩
    have key : ∀ c (x : Set.Icc (0 : ℝ) 1), interimPayment (productBelief fun _ : Fin 2 =>
        endpointLaw) (twoAgentJumpPayment c) 0 x x = if 1 ≤ (x : ℝ) then c else 0 := by
      intro c x
      have := hβ 0 x
      simp only [interimPayment, twoAgentJumpPayment, glue_self, true_and, integral_const,
        probReal_univ, one_smul]
    have h0 := hτ ⟨0, le_rfl, zero_le_one⟩
    have h1 := hτ ⟨1, zero_le_one, le_rfl⟩
    rw [key, key] at h0 h1
    norm_num at h0 h1
    linarith

/-! ## An instance -/

/-- **An instance of the assumptions of Sections 6.2 and 6.3.** Two agents have independent types,
uniform on `[0, 1]`. A quantity `a ∈ ℝ` is chosen, worth `a θ₀` to agent `0` and
nothing to agent `1`. The rule `q = θ₀`, with the payment `θ₀²/2` of agent `0`, is Bayesian
incentive-compatible, and every other payment scheme which makes it so has the interim
payment `x²/2 + τ` for agent `0`. -/
theorem proposition_6_2_instance (t' : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ)
    (ht' : HasInterimPayments (productBelief fun _ : Fin 2 => volume) t')
    (hB' : IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) t') :
    IsRegularRule (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) ∧
    IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) (fun i θ => if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) ∧
    ∃ τ : ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      interimPayment (productBelief fun _ : Fin 2 => volume) t' 0 x x = (x : ℝ) ^ 2 / 2 + τ := by
  have hβ := isProbabilityMeasure_productBelief
    fun _ : Fin 2 => (volume : Measure (Set.Icc (0 : ℝ) 1))
  have hq : Measurable fun θ : Fin 2 → Set.Icc (0 : ℝ) 1 => (θ 0 : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hreg : IsRegularRule (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) := by
    refine ⟨hq, fun i x => by split_ifs <;> fun_prop, fun i x r => ?_⟩
    have := hβ i x
    by_cases h : i = 0
    · subst h
      simp only [↓reduceIte, glue_self]
      exact integrable_const _
    · simp only [h, ↓reduceIte]
      exact integrable_const _
  have hpay := (ownPayment_interim (Θ := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) hβ
    fun i x => if i = 0 then (x : ℝ) ^ 2 / 2 else 0)
  have e : (fun (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) =>
      if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) =
      fun i θ => (fun i (x : Set.Icc (0 : ℝ) 1) =>
        if i = 0 then (x : ℝ) ^ 2 / 2 else 0) i (θ i) := by
    funext i θ
    by_cases h : i = 0
    · subst h; rfl
    · simp [h]
  have hB : IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) (fun i θ => if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) := by
    intro i x r
    have := hβ i x
    by_cases h : i = 0
    · subst h
      simp only [interimUtility, glue_self, ↓reduceIte, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg ((x : ℝ) - r)]
    · simp [interimUtility, h]
  refine ⟨hreg, hB, ?_⟩
  obtain ⟨τ, hτ⟩ := proposition_6_2_lineSegments (S := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
    (u := fun i a (x : ℝ) => if i = 0 then a * x else 0)
    (typesIndependent_productPrior _) (fun _ => convex_Icc 0 1)
    (fun i a => by
      by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        exact ⟨convex_Icc 0 1, fun x _ y _ b c _ _ _ => by
          simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
      · simp only [h, ↓reduceIte]
        exact convexOn_const 0 (convex_Icc 0 1))
    (fun i a x _ y _ => by
      by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        exact (continuous_const.mul AffineMap.lineMap_continuous).continuousOn
      · simp only [h, ↓reduceIte]
        exact continuousOn_const)
    hreg hreg (e ▸ hpay.1) ht' hB hB' (fun _ _ => rfl) 0
  refine ⟨τ, fun x => ?_⟩
  rw [hτ, e, hpay.2]
  simp

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex ante and ex post budget balance with independent types

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.3 (p. 118): if types are
independent, every ex ante budget balanced direct mechanism has an equivalent direct mechanism that
is ex post budget balanced. "Equivalent" has the meaning of p. 118: the same decision rule, and the
same expected payments for every type and every report.

* `proposition_6_3`: arbitrary type spaces, at least two agents. Independence is used in the form of
  Definition 6.1 only.
* `proposition_6_3_bic`: the new mechanism is Bayesian incentive-compatible if the old one is.
* `proposition_6_3_finite`: finitely many types, no assumption on the payments.
* `proposition_6_3_one_agent_false`: with one agent the claim is false.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]

/-- **Proposition 6.3** (Börgers, p. 118). Let types be independent and let there be at least two
agents. For every ex ante budget balanced direct mechanism there is an equivalent direct mechanism
that is ex post budget balanced. The payments are measurable and have the expectations that occur in
the definitions, and so do the new payments. -/
theorem proposition_6_3 [∀ i, MeasurableSpace (Θ i)] [Nontrivial ι]
    {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (q : ((i : ι) → Θ i) → A) {t : ι → ((i : ι) → Θ i) → ℝ}
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ) (ht : HasInterimPayments β t)
    (hBB : IsExAnteBB μ t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, (∀ i, Measurable (t' i)) ∧ (∀ i, Integrable (t' i) μ) ∧
      HasInterimPayments β t' ∧ IsEquivalent β q t q t' ∧ IsExPostBB t' := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let S : ((i : ι) → Θ i) → ℝ := fun θ => ∑ i, t i θ
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => htm i
  have hSi : Integrable S μ := integrable_finsetSum _ fun i _ => hti i
  let Pa : Measure (Others Θ a) := μ.map (others a)
  let Pb : Measure (Others Θ b) := μ.map (others b)
  have hPa : IsProbabilityMeasure Pa :=
    (Measure.isProbabilityMeasure_map_iff (measurable_others a).aemeasurable).2 inferInstance
  have hPb : IsProbabilityMeasure Pb :=
    (Measure.isProbabilityMeasure_map_iff (measurable_others b).aemeasurable).2 inferInstance
  have hFm : StronglyMeasurable (Function.uncurry fun (r : Θ a) (o : Others Θ a) =>
      S (glue a r o)) := (hSm.comp (measurable_glue a)).stronglyMeasurable
  let D : Set (Θ a) := {r | Integrable (fun o => S (glue a r o)) Pa}
  have hD : MeasurableSet D := measurableSet_integrable hFm
  let g : Θ a → ℝ := fun r => ∫ o, S (glue a r o) ∂Pa
  have hgm : Measurable g := hFm.integral_prod_right.measurable
  -- the marginal distribution of the type of `a`
  let m : Measure (Θ a) := μ.map fun θ => θ a
  obtain ⟨h1, h2, h3⟩ := hμ.integral_eq a hSm hSi
  simp only [hI a] at h1 h2 h3
  have hDae : ∀ᵐ r ∂m, r ∈ D := h1
  have hgi : Integrable g m := h2
  have hg0 : ∫ r, g r ∂m = 0 := h3.symm.trans hBB
  let R : ((i : ι) → Θ i) → ℝ := {θ | θ a ∈ D}.indicator S
  have hDm : MeasurableSet {θ : (i : ι) → Θ i | θ a ∈ D} := measurable_pi_apply a hD
  have hRm : Measurable R := hSm.indicator hDm
  have hRi : Integrable R μ := hSi.indicator hDm
  have hga : Measurable fun θ : (i : ι) → Θ i => g (θ a) := hgm.comp (measurable_pi_apply a)
  have hgai : Integrable (fun θ : (i : ι) → Θ i => g (θ a)) μ :=
    (integrable_map_measure hgm.aestronglyMeasurable (measurable_pi_apply a).aemeasurable).1 hgi
  let c : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
    if i = a then g (θ a) - R θ else if i = b then R θ - S θ - g (θ a) else 0
  have hcm : ∀ i, Measurable (c i) := by
    intro i
    by_cases h : i = a
    · simp only [c, h, ↓reduceIte]; exact hga.sub hRm
    · by_cases h' : i = b
      · simp only [c, h', hab.symm, ↓reduceIte]; exact (hRm.sub hSm).sub hga
      · simp only [c, h, h', ↓reduceIte]; exact measurable_const
  have hci : ∀ i, Integrable (c i) μ := by
    intro i
    by_cases h : i = a
    · simp only [c, h, ↓reduceIte]; exact hgai.sub hRi
    · by_cases h' : i = b
      · simp only [c, h', hab.symm, ↓reduceIte]; exact (hRi.sub hSi).sub hgai
      · simp only [c, h, h', ↓reduceIte]; exact integrable_const _
  have hcs : ∀ θ, ∑ i, c i θ = -S θ := by
    intro θ
    have : ∀ i, c i θ = (if i = a then g (θ a) - R θ else 0) +
        if i = b then R θ - S θ - g (θ a) else 0 := by
      intro i
      by_cases h : i = a
      · subst h; simp [c, hab]
      · simp [c, h]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  -- the changes have interim expectation zero, for every type and every report
  have hc0 : ∀ i x r, Integrable (fun o => c i (glue i r o)) (β i x) ∧
      ∫ o, c i (glue i r o) ∂β i x = 0 := by
    intro i x r
    rw [hI i x]
    by_cases h : i = a
    · subst h
      by_cases hr : r ∈ D
      · have e : (fun o => c i (glue i r o)) = fun o => g r - S (glue i r o) := by
          funext o
          have : glue i r o ∈ {θ : (i : ι) → Θ i | θ i ∈ D} := by
            change glue i r o i ∈ D
            rwa [glue_self]
          simp only [c, ↓reduceIte, glue_self, R, Set.indicator_of_mem this]
        have hr' : Integrable (fun o => S (glue i r o)) Pa := hr
        rw [e]
        refine ⟨(integrable_const _).sub hr', ?_⟩
        rw [integral_sub (integrable_const _) hr', integral_const, probReal_univ, one_smul]
        exact sub_self _
      · have e : (fun o => c i (glue i r o)) = fun _ => 0 := by
          funext o
          have h4 : glue i r o ∉ {θ : (i : ι) → Θ i | θ i ∈ D} := by
            change glue i r o i ∉ D
            rwa [glue_self]
          have h5 : g r = 0 := integral_undef hr
          simp only [c, ↓reduceIte, glue_self, R, Set.indicator_of_notMem h4, h5, sub_zero]
        rw [e]
        exact ⟨integrable_const _, integral_zero _ _⟩
    · by_cases h' : i = b
      · subst h'
        have hev : Measurable fun o : Others Θ i => o ⟨a, hab⟩ :=
          measurable_pi_apply (⟨a, hab⟩ : {j // j ≠ i})
        have hm : Pb.map (fun o : Others Θ i => o ⟨a, hab⟩) = m := by
          rw [Measure.map_map hev (measurable_others i)]
          rfl
        have h4 : ∀ᵐ o ∂Pb, o ⟨a, hab⟩ ∈ D := by
          have : ∀ᵐ r ∂Pb.map (fun o : Others Θ i => o ⟨a, hab⟩), r ∈ D := hm ▸ hDae
          exact ae_of_ae_map hev.aemeasurable this
        have h5 : (fun o => c i (glue i r o)) =ᵐ[Pb] fun o => -g (o ⟨a, hab⟩) := by
          filter_upwards [h4] with o ho
          have e1 : glue i r o a = o ⟨a, hab⟩ := glue_ne i r o ⟨a, hab⟩
          have h6 : glue i r o ∈ {θ : (i : ι) → Θ i | θ a ∈ D} := by
            change glue i r o a ∈ D
            rwa [e1]
          simp only [c, h, ↓reduceIte, R, Set.indicator_of_mem h6, e1]
          ring
        have h6 : Integrable (fun o : Others Θ i => g (o ⟨a, hab⟩)) Pb := by
          have : Integrable g (Pb.map fun o : Others Θ i => o ⟨a, hab⟩) := hm ▸ hgi
          exact (integrable_map_measure hgm.aestronglyMeasurable hev.aemeasurable).1 this
        refine ⟨(integrable_congr h5).2 h6.neg, ?_⟩
        refine (integral_congr_ae h5).trans ?_
        rw [integral_neg, ← integral_map hev.aemeasurable hgm.aestronglyMeasurable, hm, hg0,
          neg_zero]
      · have e : (fun o => c i (glue i r o)) = fun _ => 0 := by
          funext o; simp [c, h, h']
        rw [e]
        exact ⟨integrable_const _, integral_zero _ _⟩
  refine ⟨fun i θ => t i θ + c i θ, fun i => (htm i).add (hcm i), fun i => (hti i).add (hci i),
    fun i x r => (ht i x r).add (hc0 i x r).1, ⟨rfl, fun i x r => ?_⟩, fun θ => ?_⟩
  · rw [interimPayment, integral_add (ht i x r) (hc0 i x r).1, (hc0 i x r).2, add_zero]
    rfl
  · rw [Finset.sum_add_distrib, hcs]
    exact add_neg_cancel _

/-- Proposition 6.3 for incentive-compatible mechanisms (Börgers, p. 118): with independent types an
ex ante budget balanced and Bayesian incentive-compatible mechanism has an equivalent one which is
ex post budget balanced, Bayesian incentive-compatible, and individually rational for the same
outside options. -/
theorem proposition_6_3_bic [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] [Nontrivial ι]
    {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (hu : HasInterimUtility β u q)
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ) (ht : HasInterimPayments β t)
    (hBB : IsExAnteBB μ t) (hB : IsBIC β u q t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsEquivalent β q t q t' ∧ IsExPostBB t' ∧ IsBIC β u q t' ∧
      ∀ α : ι → ProbabilityMeasure A, IsIR β u q t α → IsIR β u q t' α := by
  obtain ⟨t', -, -, h3, h4, h5⟩ := proposition_6_3 hμ hI q htm hti ht hBB
  exact ⟨t', h4, h5, (h4.isBIC_iff hu ht h3).2 hB, fun α =>
    (h4.isInterimEquivalent.isIR_iff hu ht h3 α).2⟩

/-- **Proposition 6.3** (Börgers, p. 118) for finitely many types that all have positive
probability: nothing is assumed about the payments. -/
theorem proposition_6_3_finite [∀ i, Fintype (Θ i)] [Nontrivial ι] {P : SignalLaw Θ}
    (hP : ∀ i x, 0 < P.marginal i x) (hI : TypesIndependentFin P) (q : ((i : ι) → Θ i) → A)
    {t : ι → ((i : ι) → Θ i) → ℝ} (hBB : IsExAnteBBFin P t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsEquivalentFin P q t q t' ∧ IsExPostBB t' := by
  let _ : ∀ i, MeasurableSpace (Θ i) := fun _ => ⊤
  have hs : ∀ i, MeasurableSingletonClass (Θ i) := fun _ => ⟨fun _ => trivial⟩
  have hc := isConditional_finite hP
  have hp : IsProbabilityMeasure (priorMeasure P) := by
    classical
    refine ⟨?_⟩
    rw [priorMeasure_apply]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ => P.nonneg θ, P.total, ENNReal.ofReal_one]
  obtain ⟨t', -, -, -, h4, h5⟩ := proposition_6_3 hc (typesIndependentFin_iff.1 hI) q
    (fun i => measurable_of_finite (t i))
    (fun i => integrable_finsetSum_measure.2 fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (fun i x r => integrable_beliefMeasure i x _) (isExAnteBBFin_iff.1 hBB)
  exact ⟨t', isEquivalentFin_iff.2 h4, h5⟩

/-- One agent with two equally likely types. -/
noncomputable def soloLaw : SignalLaw fun _ : Unit => Bool where
  p := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  total := by simp

theorem soloLaw_marginal (x : Bool) : soloLaw.marginal () x ≠ 0 := by
  simp [SignalLaw.marginal, soloLaw]

/-- **Proposition 6.3 needs two agents** (Börgers, p. 118). A single agent with two equally likely
types pays `1` with one type and receives `1` with the other. The types are independent and the
mechanism is ex ante budget balanced, but no equivalent mechanism is ex post budget balanced. -/
theorem proposition_6_3_one_agent_false :
    TypesIndependentFin soloLaw ∧
      IsExAnteBBFin soloLaw (fun _ θ => if θ () = true then 1 else -1) ∧
      ¬ ∃ t' : Unit → (Unit → Bool) → ℝ, IsEquivalentFin soloLaw (fun _ => ())
        (fun _ θ => if θ () = true then 1 else -1) (fun _ => ()) t' ∧ IsExPostBB t' := by
  refine ⟨fun i x o => ?_, ?_, ?_⟩
  · have : soloLaw.beliefs i x o = soloLaw.p (glue i x o) / soloLaw.marginal i x := rfl
    rw [this]
    simp [SignalLaw.marginal, soloLaw]
  · have h1 : ∀ θ : Unit → Bool, soloLaw.p θ * ∑ _i : Unit, (if θ () = true then (1 : ℝ) else -1) =
        if θ () = true then 1 / 2 else -(1 / 2) := by
      intro θ
      simp only [soloLaw, Finset.univ_unique, Finset.sum_singleton]
      split_ifs <;> norm_num
    rw [IsExAnteBBFin, Finset.sum_congr rfl fun θ _ => h1 θ,
      ← (Equiv.funUnique Unit Bool).symm.sum_comp]
    simp
  · rintro ⟨t', h1, h2⟩
    have h3 := h1.2 () true true
    have h4 : ∀ θ, t' () θ = 0 := fun θ => by simpa using h2 θ
    simp only [h4, glue_self, ↓reduceIte] at h3
    rw [interimMean_const (soloLaw_marginal true), interimMean_const (soloLaw_marginal true)] at h3
    exact zero_ne_one h3

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Farkas's alternative

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.5 (p. 123).

* `proposition_6_5`: Farkas's alternative in the form of the book, from the version proved in the
  project on MWG, Chapter 5 (`MWG.Production.farkas`).
* `affine_alternative`: the version for a finite system of linear equations and inequalities with
  arbitrary right-hand sides. It is used for Proposition 6.6.
-/

namespace Borgers.BayesianDesign

open Matrix

/-- **Proposition 6.5** (Farkas's Alternative; Börgers, p. 123). For an `n × m` matrix `A` and a
vector `b`, exactly one of two statements is true: `A x = b` has a solution `x ≥ 0`, or `yᵀ A ≥ 0`,
`yᵀ b < 0` has a solution `y`. -/
theorem proposition_6_5 {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n m ℝ) (b : n → ℝ) :
    Xor (∃ x : m → ℝ, 0 ≤ x ∧ A *ᵥ x = b) (∃ y : n → ℝ, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0) := by
  classical
  let e := Fintype.equivFin n
  have h := MWG.Production.farkas (fun (j : m) (k : Fin (Fintype.card n)) => A (e.symm k) j)
    (fun k => b (e.symm k))
  have h1 : (∃ lam : m → ℝ, 0 ≤ lam ∧ (fun k => b (e.symm k)) =
      ∑ j, lam j • fun k => A (e.symm k) j) ↔ ∃ x : m → ℝ, 0 ≤ x ∧ A *ᵥ x = b := by
    refine exists_congr fun x => and_congr_right fun _ => ?_
    constructor
    · intro hx
      funext i
      have := congrFun hx (e i)
      simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro hx
      funext k
      rw [← hx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : (∃ y : Fin (Fintype.card n) → ℝ, (∀ j, (y ⬝ᵥ fun k => A (e.symm k) j) ≤ 0) ∧
      0 < y ⬝ᵥ fun k => b (e.symm k)) ↔ ∃ y : n → ℝ, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0 := by
    have hs : ∀ (y : n → ℝ) (c : n → ℝ),
        ((fun k => -y (e.symm k)) ⬝ᵥ fun k => c (e.symm k)) = -(y ⬝ᵥ c) := by
      intro y c
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]
      rw [e.symm.sum_comp fun i => y i * c i]
    have hs' : ∀ (y : Fin (Fintype.card n) → ℝ) (c : n → ℝ),
        (y ⬝ᵥ fun k => c (e.symm k)) = -((fun i => -y (e i)) ⬝ᵥ c) := by
      intro y c
      rw [← hs]
      simp
    constructor
    · rintro ⟨y, hy, hb⟩
      refine ⟨fun i => -y (e i), fun j => ?_, ?_⟩
      · exact neg_nonpos.1 ((hs' y fun i => A i j).symm.trans_le (hy j))
      · exact neg_pos.1 (hb.trans_eq (hs' y b))
    · rintro ⟨y, hy, hb⟩
      refine ⟨fun k => -y (e.symm k), fun j => ?_, ?_⟩
      · rw [hs _ fun i => A i j]
        exact neg_nonpos.2 (hy j)
      · rw [hs]
        exact neg_pos.2 hb
  rw [h1, h2] at h
  exact xor_iff_iff_not.2 h

/-- **The alternative for equations and inequalities with right-hand sides.** For linear functions
`e j`, `g j` on `ℝ^K`, either the system `e j x = d j`, `g j x ≥ c j` has a solution, or there are
multipliers `ρ` of any sign and `lam ≥ 0` for which the combination of the left-hand sides vanishes
identically and the combination of the right-hand sides is positive. -/
theorem affine_alternative {K E G : Type*} [Finite K] [Fintype E] [Fintype G]
    {e : E → (K → ℝ) → ℝ} (he : ∀ j, IsLinearMap ℝ (e j)) (d : E → ℝ)
    {g : G → (K → ℝ) → ℝ} (hg : ∀ j, IsLinearMap ℝ (g j)) (c : G → ℝ) :
    (∃ x, (∀ j, e j x = d j) ∧ ∀ j, c j ≤ g j x) ∨
      ∃ (ρ : E → ℝ) (lam : G → ℝ), (∀ j, 0 ≤ lam j) ∧
        (∀ x, ∑ j, ρ j * e j x + ∑ j, lam j * g j x = 0) ∧
        0 < ∑ j, ρ j * d j + ∑ j, lam j * c j := by
  classical
  have := Fintype.ofFinite K
  let δ : K → K → ℝ := fun k => Pi.single k 1
  have hlin : ∀ {f : (K → ℝ) → ℝ}, IsLinearMap ℝ f → ∀ x, f x = ∑ k, x k * f (δ k) := by
    intro f hf x
    have h1 := (hf.mk' f).pi_apply_eq_sum_univ x
    have h2 : ∀ k, (fun j => if k = j then (1 : ℝ) else 0) = δ k := fun k => by
      funext j; simp [δ, Pi.single_apply, eq_comm]
    simp only [IsLinearMap.mk'_apply, smul_eq_mul, h2] at h1
    exact h1
  let A : Matrix (Option K) (E ⊕ E ⊕ G) ℝ := fun r j =>
    match r, j with
    | some k, Sum.inl j => e j (δ k)
    | some k, Sum.inr (Sum.inl j) => -e j (δ k)
    | some k, Sum.inr (Sum.inr j) => g j (δ k)
    | none, Sum.inl j => -d j
    | none, Sum.inr (Sum.inl j) => d j
    | none, Sum.inr (Sum.inr j) => -c j
  let b : Option K → ℝ := fun r => match r with
    | some _ => 0
    | none => -1
  rcases Xor.or (proposition_6_5 A b) with ⟨x, hx, hxb⟩ | ⟨y, hy, hyb⟩
  · refine Or.inr ⟨fun j => x (Sum.inl j) - x (Sum.inr (Sum.inl j)),
      fun j => x (Sum.inr (Sum.inr j)), fun j => hx _, fun z => ?_, ?_⟩
    · have hk : ∀ k, ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j (δ k) +
          ∑ j, x (Sum.inr (Sum.inr j)) * g j (δ k) = 0 := by
        intro k
        have := congrFun hxb (some k)
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, neg_mul,
          Finset.sum_neg_distrib] at this
        simp only [sub_mul, Finset.sum_sub_distrib]
        simp only [mul_comm (x _)]
        linarith
      have h1 : ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j z =
          ∑ k, z k * ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j (δ k) := by
        simp only [hlin (he _) z, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j, x (Sum.inr (Sum.inr j)) * g j z =
          ∑ k, z k * ∑ j, x (Sum.inr (Sum.inr j)) * g j (δ k) := by
        simp only [hlin (hg _) z, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ => by rw [← mul_add, hk, mul_zero]
    · have := congrFun hxb none
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, neg_mul,
        Finset.sum_neg_distrib] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp only [mul_comm (x _)]
      linarith
  · have hs : 0 < y none := by
      simp only [dotProduct, Fintype.sum_option, b, mul_zero, Finset.sum_const_zero] at hyb
      linarith
    have hyA : ∀ j, 0 ≤ y none * A none j + ∑ k, y (some k) * A (some k) j := by
      intro j
      have := hy j
      simpa only [vecMul, dotProduct, Fintype.sum_option, Pi.zero_apply] using this
    have hdiv : ∀ {f : (K → ℝ) → ℝ}, IsLinearMap ℝ f →
        f (fun k => y (some k) / y none) = (∑ k, y (some k) * f (δ k)) / y none := by
      intro f hf
      rw [hlin hf, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine Or.inl ⟨fun k => y (some k) / y none, fun j => ?_, fun j => ?_⟩
    · have h1 := hyA (Sum.inl j)
      have h2 := hyA (Sum.inr (Sum.inl j))
      simp only [A, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [hdiv (he j), div_eq_iff hs.ne']
      linarith
    · have h1 := hyA (Sum.inr (Sum.inr j))
      simp only [A, mul_neg] at h1
      rw [hdiv (hg j), le_div_iff₀ hs]
      linarith

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Correlated types: the theorem of Crémer and McLean

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 6.4.1-6.4.3 (pp. 119-124).
Every agent has finitely many types.

* `CremerMcLean` (Definition 6.7): no belief `μ(· ∣ θᵢ)` is a combination with nonnegative weights
  of the beliefs of the other types of agent `i`. It implies that every type has positive
  probability (`CremerMcLean.marginal_pos`). `claim_6_4_convex_hull`, `claim_6_4_rank`,
  `claim_6_4_identical`, `claim_6_4_independent_violates`: the remarks on pp. 120-121.
* `exists_beliefScheme`: payments with expectation zero after a truthful report and positive
  expectation after every false report, from Farkas's alternative as on pp. 123-124.
* `scheme_isBIC`: a large multiple of payments that reward the truth strictly overrides all other
  incentives.
* `proposition_6_4`: for every decision rule and all payments there is a Bayesian
  incentive-compatible mechanism with the same rule and the same interim expected payments.
  `proposition_6_4_converse`: the condition is also necessary for this.
* `claim_6_4_interim_payments_free`, `claim_6_4_revenue_equivalence_fails`: with correlated types
  the decision rule does not determine the interim payments.
* `claim_6_4_full_extraction`: the auctioneer extracts the whole surplus (p. 121).
* `claim_6_4_individual_rationality`: individual rationality is preserved (p. 126).
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne ConvexlyIndependent
  convexlyIndependent_of_rank marginal_pos_of_rank alloc_value_le)
open Krishna.MechanismDesign (saleAlloc)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

/-- **Definition 6.7** (Börgers, p. 120). The prior satisfies the Crémer-McLean condition: there are
no agent `i`, type `x` and nonnegative weights on the *other* types of `i` (the weight of `x` is
zero) for which the belief of `x` is the weighted sum of the beliefs of the other types. -/
def CremerMcLean (P : SignalLaw Θ) : Prop :=
  ∀ i (x : Θ i), ¬ ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ lam x = 0 ∧
    ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o

/-- Definition 6.7 with weights that are defined on `Θᵢ \ {θᵢ}` only, as printed (Börgers,
p. 120). -/
theorem cremerMcLean_iff_subtype [∀ i, DecidableEq (Θ i)] :
    CremerMcLean P ↔ ∀ i (x : Θ i), ¬ ∃ lam : {y // y ≠ x} → ℝ, (∀ y, 0 ≤ lam y) ∧
      ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o := by
  refine forall₂_congr fun i x => not_congr ⟨?_, ?_⟩
  · rintro ⟨lam, h0, hx, h⟩
    refine ⟨fun y => lam y, fun y => h0 y, fun o => ?_⟩
    rw [h o, ← Finset.sum_erase Finset.univ (a := x) (by rw [hx, zero_mul])]
    exact (Finset.sum_subtype (Finset.univ.erase x) (by simp)
      fun y => lam y * P.beliefs i y o)
  · rintro ⟨lam, h0, h⟩
    refine ⟨fun y => if hy : y ≠ x then lam ⟨y, hy⟩ else 0, fun y => ?_, by simp, fun o => ?_⟩
    · dsimp only
      split_ifs
      exacts [h0 _, le_rfl]
    · rw [h o, ← Finset.sum_erase Finset.univ (a := x) (by simp)]
      rw [Finset.sum_subtype (Finset.univ.erase x) (p := fun y => y ≠ x) (by simp)]
      exact Finset.sum_congr rfl fun y _ => by simp [y.2]

/-- Under the Crémer-McLean condition every type of every agent has positive probability: the belief
of a type of probability zero would be the zero vector. -/
theorem CremerMcLean.marginal_pos (h : CremerMcLean P) (i : ι) (x : Θ i) : 0 < P.marginal i x := by
  refine lt_of_le_of_ne (P.marginal_nonneg i x) fun h0 => h i x ⟨fun _ => 0, fun _ => le_rfl, rfl,
    fun o => ?_⟩
  change P.p (glue i x o) / P.marginal i x = _
  rw [← h0, div_zero]
  simp

/-- If a belief is a weighted sum of beliefs, the weights add up to one. -/
theorem sum_weights_eq_one (hP : ∀ i x, 0 < P.marginal i x) {i : ι} {x : Θ i} {lam : Θ i → ℝ}
    (h : ∀ o, P.beliefs i x o = ∑ y, lam y * P.beliefs i y o) : ∑ y, lam y = 1 := by
  have h1 := P.sum_beliefs (hP i x).ne'
  simp only [h] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, P.sum_beliefs (hP i y).ne', mul_one]

/-- The weights apply to all expectations. -/
theorem interimMean_of_weights {Q : SignalLaw Θ} {i : ι} {x : Θ i} {lam : Θ i → ℝ}
    (h : ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o) (f : Others Θ i → ℝ) :
    interimMean Q i x f = ∑ y, lam y * interimMean P i y f := by
  simp only [interimMean, h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun o _ => by ring

/-- **Meaning of the condition** (Börgers, pp. 120-121): if every type has positive probability, the
Crémer-McLean condition says that no belief is in the convex hull of the beliefs of the other types
of the same agent. -/
theorem claim_6_4_convex_hull (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ i, ConvexlyIndependent P i := by
  constructor
  · intro h i x hx
    let C : Set (Others Θ i → ℝ) := {b | ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ lam x = 0 ∧
      ∑ y, lam y = 1 ∧ ∀ o, b o = ∑ y, lam y * P.beliefs i y o}
    have hC : Convex ℝ C := by
      rintro b ⟨l, h1, h2, h3, h4⟩ b' ⟨l', h1', h2', h3', h4'⟩ a a' ha ha' haa
      refine ⟨fun y => a * l y + a' * l' y,
        fun y => add_nonneg (mul_nonneg ha (h1 y)) (mul_nonneg ha' (h1' y)), by simp [h2, h2'], ?_,
        fun o => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h3', mul_one, mul_one,
          haa]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, h4', Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    have hsub : P.beliefs i '' {z | z ≠ x} ⊆ C := by
      classical
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨fun y => if y = z then 1 else 0, fun y => by dsimp only; split_ifs <;> norm_num,
        by simp [Ne.symm hz], by simp, fun o => by simp⟩
    obtain ⟨l, h1, h2, -, h4⟩ := convexHull_min hsub hC hx
    exact h i x ⟨l, h1, h2, h4⟩
  · rintro h i x ⟨l, h1, h2, h3⟩
    refine h i x ?_
    classical
    have h4 := sum_weights_eq_one hP h3
    have h5 : P.beliefs i x = ∑ y ∈ Finset.univ.erase x, l y • P.beliefs i y := by
      funext o
      rw [h3 o, Finset.sum_apply, ← Finset.sum_erase Finset.univ (a := x) (by rw [h2, zero_mul])]
      rfl
    rw [h5]
    refine (convex_convexHull ℝ _).sum_mem (fun y _ => h1 y) ?_ fun y hy =>
      subset_convexHull ℝ _ ⟨y, Finset.ne_of_mem_erase hy, rfl⟩
    rw [Finset.sum_erase _ h2, h4]

/-- **Full rank is sufficient** (Börgers, p. 121): if the rank of the beliefs of each agent is the
number of types of the agent, the Crémer-McLean condition holds. -/
theorem claim_6_4_rank (h : ∀ i, (P.beliefs i).rank = Fintype.card (Θ i)) : CremerMcLean P :=
  (claim_6_4_convex_hull fun i x => marginal_pos_of_rank (h i) x).2 fun i =>
    convexlyIndependent_of_rank (h i)

/-- **Equal beliefs violate the condition** (Börgers, p. 121). -/
theorem claim_6_4_identical {i : ι} {x y : Θ i} (hxy : x ≠ y)
    (h : ∀ o, P.beliefs i x o = P.beliefs i y o) : ¬ CremerMcLean P := by
  classical
  intro hc
  exact hc i x ⟨fun z => if z = y then 1 else 0, fun z => by dsimp only; split_ifs <;> norm_num,
    by simp [hxy], fun o => by simp [h o]⟩

/-- **Independent types violate the condition** (Börgers, p. 121) as soon as one agent has two
types. -/
theorem claim_6_4_independent_violates (hI : TypesIndependentFin P) {i : ι} {x y : Θ i}
    (hxy : x ≠ y) : ¬ CremerMcLean P :=
  claim_6_4_identical hxy fun o => by rw [hI, hI]

/-- Under the Crémer-McLean condition an agent's beliefs identify the type (Börgers, pp. 122 and
127-128: "a one-to-one relation between an agent's preferences and an agent's beliefs"), so the
utility function of the agent is a function of the beliefs. -/
theorem claim_6_4_beliefs_injective (h : CremerMcLean P) (i : ι) :
    Function.Injective (P.beliefs i) ∧
      ∀ v : A → Θ i → ℝ, ∃ φ : (Others Θ i → ℝ) → A → ℝ, ∀ x a, v a x = φ (P.beliefs i x) a := by
  have hinj : Function.Injective (P.beliefs i) := fun x y hxy => by
    by_contra hne
    exact claim_6_4_identical hne (fun o => congrFun hxy o) h
  refine ⟨hinj, fun v => ⟨Function.extend (P.beliefs i) (fun x a => v a x) 0, fun x a => ?_⟩⟩
  rw [hinj.extend_apply]

/-! ## Belief revelation -/

/-- **The belief revelation scheme** (Börgers, pp. 123-124), for the report `r` of agent `i`. Under
the Crémer-McLean condition there are payments `z(θ₋ᵢ)` whose expected value is zero for the type
`r` and positive for all other types. -/
theorem exists_beliefScheme (h : CremerMcLean P) (i : ι) (r : Θ i) :
    ∃ z : Others Θ i → ℝ, interimMean P i r z = 0 ∧ ∀ x, x ≠ r → 0 < interimMean P i x z := by
  classical
  let M : Matrix (Others Θ i) {y // y ≠ r} ℝ := fun o y => P.beliefs i y o
  rcases Xor.or (proposition_6_5 M (P.beliefs i r)) with ⟨x, hx, hxb⟩ | ⟨y, hy, hyb⟩
  · refine absurd ⟨x, hx, fun o => ?_⟩ (cremerMcLean_iff_subtype.1 h i r)
    rw [← hxb]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · have h1 : interimMean P i r y < 0 := by
      refine lt_of_eq_of_lt ?_ hyb
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    have h2 : ∀ x, x ≠ r → 0 ≤ interimMean P i x y := by
      intro x hx
      refine (hy ⟨x, hx⟩).trans_eq ?_
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    refine ⟨fun o => y o - interimMean P i r y, ?_, fun x hx => ?_⟩
    · rw [interimMean_sub, interimMean_const (h.marginal_pos i r).ne', sub_self]
    · rw [interimMean_sub, interimMean_const (h.marginal_pos i x).ne']
      linarith [h2 x hx]

/-- The Crémer-McLean condition holds if and only if the belief revelation schemes of pp. 123-124
exist for all agents and all reports. -/
theorem cremerMcLean_iff_scheme (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ i (r : Θ i), ∃ z : Others Θ i → ℝ, interimMean P i r z = 0 ∧
      ∀ x, x ≠ r → 0 < interimMean P i x z := by
  refine ⟨exists_beliefScheme, fun h i r => ?_⟩
  rintro ⟨lam, h0, hr, hl⟩
  obtain ⟨z, hz0, hz⟩ := h i r
  have h1 := interimMean_of_weights hl z
  have h2 : ∀ y ∈ Finset.univ, 0 ≤ lam y * interimMean P i y z := by
    intro y _
    by_cases hy : y = r
    · rw [hy, hr, zero_mul]
    · exact mul_nonneg (h0 y) (hz y hy).le
  rw [hz0] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1.symm
  have h4 : ∀ y, lam y = 0 := by
    intro y
    by_cases hy : y = r
    · rw [hy, hr]
    · exact (mul_eq_zero.1 (h3 y (Finset.mem_univ y))).resolve_right (hz y hy).ne'
  have h5 := sum_weights_eq_one hP hl
  simp [h4] at h5

/-- Payments to which `c` times the scheme `z` has been added. The scheme depends on the own report
and the reports of the others. -/
def addScheme (t : ι → ((i : ι) → Θ i) → ℝ) (c : ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) :
    ι → ((i : ι) → Θ i) → ℝ := fun i θ => t i θ + c * z i (θ i) (others i θ)

omit [∀ i, Fintype (Θ i)] [Fintype ι] in
theorem addScheme_glue (c : ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) (i : ι) (r : Θ i)
    (o : Others Θ i) : addScheme t c z i (glue i r o) = t i (glue i r o) + c * z i r o := by
  simp only [addScheme, glue_self, others_glue]

/-- Every false report costs a type expected utility. -/
def IsStrictBICFin (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : Prop :=
  ∀ i (x r : Θ i), r ≠ x →
    interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) <
      interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o)

/-- **Strong incentives for the truth override all others** (Börgers, pp. 122-124). If the scheme
`z` makes every false report strictly more expensive than the truth, there is a constant `c₀` such
that adding `c z` to the payments of any mechanism makes it Bayesian incentive-compatible for
`c ≥ c₀`, and strictly so for `c > c₀`. -/
theorem scheme_isBIC {z : (i : ι) → Θ i → Others Θ i → ℝ}
    (hz : ∀ i x r, r ≠ x → interimMean P i x (z i x) < interimMean P i x (z i r))
    (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c z)) ∧
      ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c z) := by
  let gain : (Σ i, Θ i × Θ i) → ℝ := fun s =>
    interimMean P s.1 s.2.1
        (fun o => u s.1 (q (glue s.1 s.2.2 o)) s.2.1 - t s.1 (glue s.1 s.2.2 o)) -
      interimMean P s.1 s.2.1
        (fun o => u s.1 (q (glue s.1 s.2.1 o)) s.2.1 - t s.1 (glue s.1 s.2.1 o))
  let cost : (Σ i, Θ i × Θ i) → ℝ := fun s =>
    interimMean P s.1 s.2.1 (z s.1 s.2.2) - interimMean P s.1 s.2.1 (z s.1 s.2.1)
  have hle : ∀ s, |gain s| / |cost s| ≤ ∑ s, |gain s| / |cost s| := fun s =>
    Finset.single_le_sum (f := fun s => |gain s| / |cost s|)
      (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ s)
  have hcost : ∀ i x r, r ≠ x → 0 < cost ⟨i, x, r⟩ := fun i x r h => sub_pos.2 (hz i x r h)
  have hval : ∀ c i (x r : Θ i),
      interimMean P i x (fun o => u i (q (glue i r o)) x - addScheme t c z i (glue i r o)) =
      interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) -
        c * interimMean P i x (z i r) := by
    intro c i x r
    rw [← interimMean_const_mul, ← interimMean_sub]
    simp only [addScheme_glue]
    congr 1
    funext o
    ring
  have hgc : ∀ c i x r, r ≠ x → ∑ s, |gain s| / |cost s| ≤ c →
      gain ⟨i, x, r⟩ ≤ c * cost ⟨i, x, r⟩ := by
    intro c i x r h hc
    have h1 := (hle ⟨i, x, r⟩).trans hc
    rw [abs_of_pos (hcost i x r h), div_le_iff₀ (hcost i x r h)] at h1
    exact (le_abs_self _).trans h1
  refine ⟨∑ s, |gain s| / |cost s|, Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _)
    (abs_nonneg _), fun c hc i x r => ?_, fun c hc i x r h => ?_⟩
  · by_cases h : r = x
    · rw [h]
    · have := hgc c i x r h hc
      rw [hval, hval]
      simp only [gain, cost] at this
      linarith
  · obtain ⟨c', hc', hcc⟩ := exists_between hc
    have h1 := hgc c' i x r h hc'.le
    have h2 := mul_lt_mul_of_pos_right hcc (hcost i x r h)
    rw [hval, hval]
    simp only [gain, cost] at h1 h2
    linarith

/-- **Proposition 6.4** (Crémer and McLean; Börgers, p. 121), with the construction of the proof.
Let the prior satisfy the Crémer-McLean condition. There is a scheme `z` of additional payments, the
same for all mechanisms, with expected value zero for truthful agents, such that for every direct
mechanism `(q, t)` and all sufficiently large `c` the mechanism `(q, t + c z)` is Bayesian
incentive-compatible, has the same decision rule and has the same interim expected payments. -/
theorem proposition_6_4_scheme (h : CremerMcLean P) :
    ∃ z : (i : ι) → Θ i → Others Θ i → ℝ, (∀ i x, interimMean P i x (z i x) = 0) ∧
      (∀ i x r, r ≠ x → 0 < interimMean P i x (z i r)) ∧
      ∀ (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ),
        (∀ c, IsInterimEquivalentFin P q t q (addScheme t c z)) ∧
        ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c z)) ∧
          ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c z) := by
  choose z hz0 hz using fun i r => exists_beliefScheme h i r
  refine ⟨z, hz0, fun i x r hr => hz i r x hr.symm, fun u q t => ⟨fun c => ⟨rfl, fun i x => ?_⟩,
    scheme_isBIC (fun i x r hr => by rw [hz0]; exact hz i r x hr.symm) u q t⟩⟩
  simp only [addScheme_glue]
  rw [interimMean_add, interimMean_const_mul, hz0, mul_zero, add_zero]

/-- **Proposition 6.4** (Crémer and McLean; Börgers, p. 121). Suppose that the prior satisfies the
Crémer-McLean condition. For every direct mechanism `(q, t)` there are payments `t'` such that
`(q, t')` is Bayesian incentive-compatible, with the same decision rule and the same interim
expected payments. Nothing is assumed about the alternatives, the utilities, `q` and `t`; every type
has positive probability by the condition itself. -/
theorem proposition_6_4 (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' := by
  obtain ⟨z, -, -, hz⟩ := proposition_6_4_scheme (A := A) h
  obtain ⟨h1, c₀, -, h2, -⟩ := hz u q t
  exact ⟨_, h1 c₀, h2 c₀ le_rfl⟩

/-- **The Crémer-McLean condition is necessary** for the conclusion of Proposition 6.4, already with
two alternatives. Suppose that it fails for the type `r` of agent `i`. If all other types of `i` get
one unit from being taken for `r`, a payment that keeps them away costs `r` something in
expectation. -/
theorem proposition_6_4_converse (hP : ∀ i x, 0 < P.marginal i x) :
    CremerMcLean P ↔ ∀ (u : (i : ι) → Bool → Θ i → ℝ) (q : ((i : ι) → Θ i) → Bool)
      (t : ι → ((i : ι) → Θ i) → ℝ), ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
        IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' := by
  classical
  refine ⟨fun h u q t => proposition_6_4 h u q t, fun h i r => ?_⟩
  rintro ⟨lam, h0, hr, hl⟩
  obtain ⟨t', ⟨-, h1⟩, h2⟩ := h (fun _ a _ => if a then 1 else 0) (fun θ => decide (θ i = r))
    (fun _ _ => 0)
  have hm0 : ∀ y, interimMean P i y (fun o => t' i (glue i y o)) = 0 := by
    intro y
    rw [h1, interimMean_const (hP i y).ne']
  have h3 : ∀ y, y ≠ r → 1 ≤ interimMean P i y fun o => t' i (glue i r o) := by
    intro y hy
    have h4 := h2 i y r
    simp only [glue_self, decide_true, ↓reduceIte, hy, decide_false, Bool.false_eq_true] at h4
    rw [interimMean_sub, interimMean_sub, interimMean_const (hP i y).ne',
      interimMean_const (hP i y).ne', hm0] at h4
    linarith
  have h5 := interimMean_of_weights hl fun o => t' i (glue i r o)
  rw [hm0] at h5
  have h6 : ∑ y, lam y ≤ ∑ y, lam y * interimMean P i y fun o => t' i (glue i r o) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y = r
    · rw [hy, hr, zero_mul]
    · exact le_mul_of_one_le_right (h0 y) (h3 y hy)
  rw [← h5, sum_weights_eq_one hP hl] at h6
  norm_num at h6

/-! ## Consequences -/

/-- **Interim payments are free** (Börgers, pp. 114 and 121): under the Crémer-McLean condition
every decision rule together with arbitrary interim expected payments `T i x` belongs to a Bayesian
incentive-compatible mechanism. -/
theorem claim_6_4_interim_payments_free (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (T : (i : ι) → Θ i → ℝ) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P u q t ∧
      ∀ i x, interimMean P i x (fun o => t i (glue i x o)) = T i x := by
  obtain ⟨t, h1, h2⟩ := proposition_6_4 h u q fun i θ => T i (θ i)
  refine ⟨t, h2, fun i x => ?_⟩
  rw [h1.2]
  simp only [glue_self]
  exact interimMean_const (h.marginal_pos i x).ne' _

/-- **Failure of revenue equivalence** (Börgers, Section 6.4.2, p. 120): under the Crémer-McLean
condition, if agent `i` has two types, every decision rule is incentive-compatible with two payment
rules whose interim expectations differ by more than an additive constant. -/
theorem claim_6_4_revenue_equivalence_fails (h : CremerMcLean P) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) {i : ι} {x y : Θ i} (hxy : x ≠ y) :
    ∃ t t' : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P u q t ∧ IsBICFin P u q t' ∧
      ¬ ∃ τ : ℝ, ∀ z, interimMean P i z (fun o => t' i (glue i z o)) =
        interimMean P i z (fun o => t i (glue i z o)) + τ := by
  classical
  obtain ⟨t, h1, h2⟩ := claim_6_4_interim_payments_free h u q fun _ _ => 0
  obtain ⟨t', h1', h2'⟩ := claim_6_4_interim_payments_free h u q
    (Function.update (fun _ _ => 0) i fun z => if z = x then 1 else 0)
  refine ⟨t, t', h1, h1', ?_⟩
  rintro ⟨τ, hτ⟩
  have e1 := hτ x
  have e2 := hτ y
  rw [h2, h2'] at e1 e2
  simp only [Function.update_self, ↓reduceIte, hxy.symm] at e1 e2
  linarith

/-- **Individual rationality** (Börgers, p. 126): under the Crémer-McLean condition every
individually rational direct mechanism has an interim equivalent one that is Bayesian
incentive-compatible and individually rational. -/
theorem claim_6_4_individual_rationality (h : CremerMcLean P) {w : (i : ι) → Θ i → ℝ}
    (hIR : IsIRFin P u q t w) : ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
      IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧ IsIRFin P u q t' w := by
  obtain ⟨t', h1, h2⟩ := proposition_6_4 h u q t
  exact ⟨t', h1, h2, (h1.isIRFin_iff w).2 hIR⟩

/-- The auctioneer's expected revenue. -/
def expectedRevenue (P : SignalLaw Θ) (t : ι → ((i : ι) → Θ i) → ℝ) : ℝ :=
  ∑ θ, P.p θ * ∑ i, t i θ

/-- The expected highest valuation. -/
noncomputable def expectedSurplus (P : SignalLaw Θ) (v : (i : ι) → Θ i → ℝ) : ℝ :=
  ∑ θ, P.p θ * ⨆ i, v i (θ i)

/-- In an auction with individually rational payments the expected revenue is at most the expected
highest valuation, whether the mechanism is incentive-compatible or not (Börgers, p. 121). -/
theorem revenue_le_expectedSurplus {v : (i : ι) → Θ i → ℝ} (hv : ∀ i x, 0 ≤ v i x)
    {q : ((i : ι) → Θ i) → ι → ℝ} (hq : ∀ θ, q θ ∈ saleAlloc ι) {t : ι → ((i : ι) → Θ i) → ℝ}
    (hIR : IsIRFin P (fun i a x => v i x * a i) q t fun _ _ => 0) :
    expectedRevenue P t ≤ expectedSurplus P v := by
  have h1 : ∀ i, 0 ≤ ∑ θ, P.p θ * (v i (θ i) * q θ i - t i θ) := by
    intro i
    rw [sum_prior_eq i]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (P.marginal_nonneg i x) ?_
    simpa only [glue_self] using hIR i x
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_comm] at h2
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub] at h2
  have h3 : ∑ θ, P.p θ * ∑ i, v i (θ i) * q θ i ≤ expectedSurplus P v := by
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg θ)
    refine le_trans (le_of_eq ?_) (alloc_value_le (v := fun i θ => v i (θ i)) (x := θ)
      (fun i => hv i _) (hq θ))
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold expectedRevenue
  linarith

/-- If the interim payments are those of the rule by which every agent pays the value of what he
gets, every type has expected utility zero, and an efficient rule earns the expected highest
valuation. -/
theorem full_extraction_of_equivalent {v : (i : ι) → Θ i → ℝ} {q : ((i : ι) → Θ i) → ι → ℝ}
    {t : ι → ((i : ι) → Θ i) → ℝ}
    (h1 : IsInterimEquivalentFin P q (fun i θ => v i (θ i) * q θ i) q t)
    (heff : ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i)) :
    (∀ i x, interimMean P i x (fun o => v i x * q (glue i x o) i - t i (glue i x o)) = 0) ∧
      expectedRevenue P t = expectedSurplus P v := by
  constructor
  · intro i x
    rw [interimMean_sub, h1.2]
    simp only [glue_self, sub_self]
  · have e : expectedRevenue P t = ∑ i, ∑ θ, P.p θ * t i θ := by
      simp only [expectedRevenue, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e]
    simp only [h1.expected_payment]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.mul_sum, heff]

/-- **Full extraction of the surplus** (Börgers, p. 121). In the single unit auction with valuations
`v i x ≥ 0`, let `q` give the good to agents with the highest valuation. Under the Crémer-McLean
condition there are payments for which `q` is Bayesian incentive-compatible, all agents have interim
expected utility zero, and the expected revenue is the expected highest valuation, the revenue of an
auctioneer who observes the valuations. No individually rational mechanism earns more. -/
theorem claim_6_4_full_extraction (h : CremerMcLean P) {v : (i : ι) → Θ i → ℝ}
    (hv : ∀ i x, 0 ≤ v i x) {q : ((i : ι) → Θ i) → ι → ℝ} (hq : ∀ θ, q θ ∈ saleAlloc ι)
    (heff : ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsBICFin P (fun i a x => v i x * a i) q t ∧
      (∀ i x, interimMean P i x (fun o => v i x * q (glue i x o) i - t i (glue i x o)) = 0) ∧
      IsIRFin P (fun i a x => v i x * a i) q t (fun _ _ => 0) ∧
      expectedRevenue P t = expectedSurplus P v ∧
      (∀ (q' : ((i : ι) → Θ i) → ι → ℝ) (t' : ι → ((i : ι) → Θ i) → ℝ),
        (∀ θ, q' θ ∈ saleAlloc ι) →
        IsIRFin P (fun i a x => v i x * a i) q' t' (fun _ _ => 0) →
          expectedRevenue P t' ≤ expectedRevenue P t) ∧
      IsGreatest {R | ∃ (q' : ((i : ι) → Θ i) → ι → ℝ) (t' : ι → ((i : ι) → Θ i) → ℝ),
        (∀ θ, q' θ ∈ saleAlloc ι) ∧ IsBICFin P (fun i a x => v i x * a i) q' t' ∧
        IsIRFin P (fun i a x => v i x * a i) q' t' (fun _ _ => 0) ∧ R = expectedRevenue P t'}
        (expectedRevenue P t) := by
  obtain ⟨t, h1, h2⟩ := proposition_6_4 h (fun i a x => v i x * a i) q
    fun i θ => v i (θ i) * q θ i
  obtain ⟨h3, h4⟩ := full_extraction_of_equivalent h1 heff
  have h5 : IsIRFin P (fun i a x => v i x * a i) q t fun _ _ => 0 := fun i x => (h3 i x).ge
  refine ⟨t, h2, h3, h5, h4, fun q' t' hq' hIR =>
    (revenue_le_expectedSurplus hv hq' hIR).trans_eq h4.symm, ⟨q, t, hq, h2, h5, rfl⟩, ?_⟩
  rintro _ ⟨q', t', hq', -, hIR, rfl⟩
  exact (revenue_le_expectedSurplus hv hq' hIR).trans_eq h4.symm

omit [DecidableEq ι] [∀ i, Fintype (Θ i)] in
/-- An allocation rule as in `claim_6_4_full_extraction` exists. -/
theorem exists_efficient_allocation [Nonempty ι] (v : (i : ι) → Θ i → ℝ) :
    ∃ q : ((i : ι) → Θ i) → ι → ℝ, (∀ θ, q θ ∈ saleAlloc ι) ∧
      ∀ θ, ∑ i, v i (θ i) * q θ i = ⨆ i, v i (θ i) := by
  classical
  choose k hk using fun θ : (i : ι) → Θ i => Finite.exists_max fun i => v i (θ i)
  refine ⟨fun θ i => if i = k θ then 1 else 0, fun θ => ⟨fun i => ?_, ?_⟩, fun θ => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact le_antisymm (le_ciSup (Finite.bddAbove_range fun i => v i (θ i)) _) (ciSup_le (hk θ))

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Eliciting beliefs with the logarithmic scoring rule

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.3 (pp. 122-123).

* `claim_6_4_log_rule`: a subject who pays `k - ln π(ω)` after announcing the probabilities `π`
  minimises the expected payment (6.3) subject to (6.4) by announcing the true probabilities, and
  only by this.
* `equation_6_6`, `equation_6_6_solution`: the derivative of the Lagrange function (6.5), and the
  only solution of the first-order conditions.
* `claim_6_4_log_mechanism`: adding `c (k - ln μ(θ₋ᵢ ∣ θᵢ))` to the payments of any mechanism makes
  it Bayesian incentive-compatible for large `c`, as soon as different types have different beliefs;
  the Crémer-McLean condition is not needed.
* `claim_6_4_log_interim_payments`: this changes the interim payments, by `c` times `k` plus the
  entropy of the belief.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne)

/-! ## The scoring rule -/

/-- The expected payment (6.3) (Börgers, p. 122) of a subject with the beliefs `b` who announces the
probabilities `p`. -/
noncomputable def logPayment {Ω : Type*} [Fintype Ω] (k : ℝ) (b p : Ω → ℝ) : ℝ :=
  ∑ ω, (k - Real.log (p ω)) * b ω

/-- **The logarithmic scoring rule** (Börgers, pp. 122-123). Let `b` be the true probabilities. For
every announcement `p` the expected payment is at least that of the truthful announcement, with
equality only for `p = b`. Announcements which give probability zero to an event with `b ω > 0` are
excluded: they lead to an infinite expected payment. -/
theorem claim_6_4_log_rule {Ω : Type*} [Fintype Ω] (k : ℝ) {b p : Ω → ℝ} (hb : ∀ ω, 0 ≤ b ω)
    (hb1 : ∑ ω, b ω = 1) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hbp : ∀ ω, 0 < b ω → 0 < p ω) :
    logPayment k b b ≤ logPayment k b p ∧ (logPayment k b p = logPayment k b b → p = b) := by
  have hdiff : logPayment k b p - logPayment k b b =
      ∑ ω, (p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hb1, sub_self, zero_sub, logPayment,
      logPayment, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hterm : ∀ ω, 0 ≤ p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω)) ∧
      (p ω - b ω - b ω * (Real.log (p ω) - Real.log (b ω)) = 0 → p ω = b ω) := by
    intro ω
    rcases (hb ω).eq_or_lt with h | h
    · rw [← h]
      simp only [sub_zero, zero_mul, imp_self, and_true]
      exact hp ω
    · have h1 := hbp ω h
      have h2 : 0 < p ω / b ω := div_pos h1 h
      have e : b ω * (p ω / b ω) = p ω := mul_div_cancel₀ _ h.ne'
      rw [← Real.log_div h1.ne' h.ne']
      constructor
      · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) h.le
        rw [mul_sub, e, mul_one] at this
        linarith
      · intro h3
        by_contra hne
        have h4 : p ω / b ω ≠ 1 := fun h5 => hne ((div_eq_one_iff_eq h.ne').1 h5)
        have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos h2 h4) h
        rw [mul_sub, e, mul_one] at this
        linarith
  have h0 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => (hterm ω).1
  refine ⟨by linarith, fun h => ?_⟩
  rw [h, sub_self] at hdiff
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => (hterm ω).1).1 hdiff.symm
  exact funext fun ω => (hterm ω).2 (h1 ω (Finset.mem_univ ω))

/-- The Lagrange function (6.5) (Börgers, p. 122), with multiplier `l`. -/
noncomputable def logLagrangian {Ω : Type*} [Fintype Ω] (k l : ℝ) (b p : Ω → ℝ) : ℝ :=
  logPayment k b p + l * (∑ ω, p ω - 1)

/-- **(6.6)** (Börgers, p. 123): the partial derivative of the Lagrange function with respect to the
announced probability of `ω` is `-b(ω)/p(ω) + l`. -/
theorem equation_6_6 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (k l : ℝ) (b p : Ω → ℝ) (ω : Ω)
    (hp : p ω ≠ 0) :
    HasDerivAt (fun s => logLagrangian k l b (Function.update p ω s)) (-(b ω / p ω) + l) (p ω) := by
  have h1 : ∀ s, logLagrangian k l b (Function.update p ω s) =
      ((k - Real.log s) * b ω + ∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x) +
        l * (s + ∑ x ∈ Finset.univ.erase ω, p x - 1) := by
    intro s
    unfold logLagrangian logPayment
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω), ← Finset.add_sum_erase _
      (fun x => Function.update p ω s x) (Finset.mem_univ ω), Function.update_self]
    have e1 : ∑ x ∈ Finset.univ.erase ω, (k - Real.log (Function.update p ω s x)) * b x =
        ∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have e2 : ∑ x ∈ Finset.univ.erase ω, Function.update p ω s x =
        ∑ x ∈ Finset.univ.erase ω, p x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [e1, e2]
  simp only [h1]
  have h2 := ((((Real.hasDerivAt_log hp).const_sub k).mul_const (b ω)).add_const
    (∑ x ∈ Finset.univ.erase ω, (k - Real.log (p x)) * b x)).add
    ((((hasDerivAt_id (p ω)).add_const (∑ x ∈ Finset.univ.erase ω, p x)).sub_const 1).const_mul l)
  refine h2.congr_deriv ?_
  rw [mul_one, neg_mul, div_eq_inv_mul]

/-- **The solution of the first-order conditions** (Börgers, p. 123): if (6.6) holds for all `ω`
with some multiplier, the announcement is proportional to the true probabilities and hence equal to
them. -/
theorem equation_6_6_solution {Ω : Type*} [Fintype Ω] {l : ℝ} {b p : Ω → ℝ}
    (hb1 : ∑ ω, b ω = 1) (hp : ∀ ω, p ω ≠ 0) (hp1 : ∑ ω, p ω = 1)
    (h : ∀ ω, -(b ω / p ω) + l = 0) : p = b ∧ l = 1 := by
  have h1 : ∀ ω, b ω = l * p ω := fun ω => by
    have := h ω
    rw [← div_eq_iff (hp ω)]
    linarith
  have h2 : l = 1 := by
    simp only [h1] at hb1
    rwa [← Finset.mul_sum, hp1, mul_one] at hb1
  exact ⟨funext fun ω => by rw [h1, h2, one_mul], h2⟩

/-! ## Mechanisms with the scoring rule -/

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ}

/-- The additional payments `k - ln μ(θ₋ᵢ ∣ θᵢ)` (Börgers, p. 123). -/
noncomputable def logScheme (P : SignalLaw Θ) (k : ℝ) (i : ι) (r : Θ i) (o : Others Θ i) : ℝ :=
  k - Real.log (P.beliefs i r o)

theorem beliefs_pos (hP : ∀ θ, 0 < P.p θ) (i : ι) (x : Θ i) (o : Others Θ i) :
    0 < P.beliefs i x o := div_pos (hP _) (marginal_pos hP i x)

/-- With the logarithmic scheme every report of beliefs other than the own ones is strictly more
expensive than the truth. -/
theorem logScheme_strict (hP : ∀ θ, 0 < P.p θ)
    (hb : ∀ i, Function.Injective (P.beliefs i)) (k : ℝ) (i : ι) (x r : Θ i) (h : r ≠ x) :
    interimMean P i x (logScheme P k i x) < interimMean P i x (logScheme P k i r) := by
  have e : ∀ y, interimMean P i x (logScheme P k i y) =
      logPayment k (P.beliefs i x) (P.beliefs i y) := fun y =>
    Finset.sum_congr rfl fun o _ => mul_comm _ _
  have h1 := claim_6_4_log_rule k (P.beliefs_nonneg i x)
    (P.sum_beliefs (marginal_pos hP i x).ne') (P.beliefs_nonneg i r)
    (P.sum_beliefs (marginal_pos hP i r).ne') fun o _ => beliefs_pos hP i r o
  rw [e, e]
  exact lt_of_le_of_ne h1.1 fun h2 => h (hb i (h1.2 h2.symm))

/-- **Belief revelation without the Crémer-McLean condition** (Börgers, pp. 122-123). Let every type
vector have positive probability and let different types of an agent have different beliefs. For
every direct mechanism `(q, t)` and every constant `k` the mechanism with the payments
`tᵢ(θ) + c (k - ln μ(θ₋ᵢ ∣ θᵢ))` is Bayesian incentive-compatible if `c` is large enough. -/
theorem claim_6_4_log_mechanism (hP : ∀ θ, 0 < P.p θ)
    (hb : ∀ i, Function.Injective (P.beliefs i)) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (k : ℝ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ c, c₀ ≤ c → IsBICFin P u q (addScheme t c (logScheme P k))) ∧
      ∀ c, c₀ < c → IsStrictBICFin P u q (addScheme t c (logScheme P k)) :=
  scheme_isBIC (logScheme_strict hP hb k) u q t

/-- **The scheme alters the interim payments** (Börgers, p. 123): they change by `c (k + H)`, where
`H` is the entropy of the belief of the type. So if two types of an agent have beliefs with
different entropies, no constants `k` and `c > 0` leave the interim payments unchanged. -/
theorem claim_6_4_log_interim_payments (hP : ∀ θ, 0 < P.p θ) (t : ι → ((i : ι) → Θ i) → ℝ)
    (k c : ℝ) (i : ι) (x : Θ i) :
    interimMean P i x (fun o => addScheme t c (logScheme P k) i (glue i x o)) =
      interimMean P i x (fun o => t i (glue i x o)) +
        c * (k + ∑ o, Real.negMulLog (P.beliefs i x o)) := by
  simp only [addScheme_glue]
  rw [interimMean_add, interimMean_const_mul]
  congr 2
  have e : ∀ o, P.beliefs i x o * logScheme P k i x o =
      P.beliefs i x o * k + Real.negMulLog (P.beliefs i x o) := by
    intro o
    rw [logScheme, Real.negMulLog]
    ring
  rw [interimMean, Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, ← Finset.sum_mul,
    P.sum_beliefs (marginal_pos hP i x).ne', one_mul]

/-- If two types of agent `i` have beliefs with different entropies, the logarithmic scheme changes
the interim payment of one of them, whatever the constants `k` and `c > 0`. -/
theorem claim_6_4_log_alters_payments (hP : ∀ θ, 0 < P.p θ) (t : ι → ((i : ι) → Θ i) → ℝ)
    (k : ℝ) {c : ℝ} (hc : 0 < c) {i : ι} {x y : Θ i}
    (hxy : ∑ o, Real.negMulLog (P.beliefs i x o) ≠ ∑ o, Real.negMulLog (P.beliefs i y o)) :
    ¬ ∀ z, interimMean P i z (fun o => addScheme t c (logScheme P k) i (glue i z o)) =
      interimMean P i z fun o => t i (glue i z o) := by
  intro h
  have h1 := h x
  have h2 := h y
  rw [claim_6_4_log_interim_payments hP] at h1 h2
  have h3 := (mul_eq_zero.1 (add_eq_left.1 h1)).resolve_left hc.ne'
  have h4 := (mul_eq_zero.1 (add_eq_left.1 h2)).resolve_left hc.ne'
  exact hxy (by linarith)

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A numerical example of the construction of Crémer and McLean

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.4, Example 6.1
(pp. 124-126). Two agents with the types `1, 2, 3`; in the formal statements the type `k` is the
element `k - 1` of `Fin 3`.

* `examplePrior` (Figure 6.1), `exampleRule` (Figure 6.2), `examplePayment` (Figure 6.3),
  `exampleRevelation` (Figure 6.4).
* `example_6_1_cremerMcLean`: the prior satisfies the Crémer-McLean condition.
* `example_6_1_not_bic`: with the payments of Figure 6.3 the types 2 and 3 have an incentive to
  report lower types.
* `example_6_1_scheme`, `example_6_1_costs`: the required properties of Figure 6.4.
* `example_6_1_bic_iff`, `example_6_1_strict_iff`: with `c` times Figure 6.4 the mechanism is
  incentive-compatible if and only if `c ≥ 2`, strictly so if and only if `c > 2`. So 3 is the
  smallest integer for *strict* incentives, and 2 the smallest for Definition 6.3
  (`example_6_1_smallest_integer`).
* `example_6_1_figure_6_5`, `example_6_1_final`: the modified payments and their properties.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue)
open Krishna.MechanismDesign (saleAlloc)

/-- The entries of Figure 6.1, times 20. -/
def exampleMatrix : Fin 3 → Fin 3 → ℝ := ![![4, 2, 1], ![2, 2, 2], ![1, 2, 4]]

/-- **Figure 6.1** (Börgers, p. 125): the joint distribution of the two types. -/
noncomputable def examplePrior : SignalLaw fun _ : Fin 2 => Fin 3 where
  p θ := exampleMatrix (θ 0) (θ 1) / 20
  nonneg θ := by
    have : ∀ x y, 0 ≤ exampleMatrix x y := by
      intro x y; fin_cases x <;> fin_cases y <;> norm_num [exampleMatrix]
    exact div_nonneg (this _ _) (by norm_num)
  total := by
    rw [sum_pair 0]
    simp only [pair_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_three]
    norm_num [exampleMatrix]

theorem examplePrior_pair (i : Fin 2) (x y : Fin 3) :
    examplePrior.p (pair i x y) = exampleMatrix x y / 20 := by
  fin_cases i
  · change exampleMatrix (pair 0 x y 0) (pair 0 x y 1) / 20 = _
    simp [pair]
  · change exampleMatrix (pair 1 x y 0) (pair 1 x y 1) / 20 = _
    fin_cases x <;> fin_cases y <;> norm_num [pair, exampleMatrix]

theorem examplePrior_marginal (i : Fin 2) (x : Fin 3) :
    examplePrior.marginal i x = ![7 / 20, 6 / 20, 7 / 20] x := by
  rw [marginal_two]
  simp only [examplePrior_pair, Fin.sum_univ_three]
  fin_cases x <;> norm_num [exampleMatrix]

theorem examplePrior_marginal_pos (i : Fin 2) (x : Fin 3) : 0 < examplePrior.marginal i x := by
  rw [examplePrior_marginal]
  fin_cases x <;> norm_num

/-- The valuation of the type with index `x` is `x + 1`. -/
def exampleValue (x : Fin 3) : ℝ := ![1, 2, 3] x

/-- **Figure 6.2** (Börgers, p. 125): the good goes to the agent with the higher type, and each
agent gets it with probability `1/2` if the types are equal. -/
noncomputable def exampleRule (θ : Fin 2 → Fin 3) (i : Fin 2) : ℝ :=
  if θ (1 - i) < θ i then 1 else if θ i < θ (1 - i) then 0 else 1 / 2

/-- **Figure 6.3** (Börgers, p. 125): an agent pays the type times the probability of getting the
good. -/
noncomputable def examplePayment (i : Fin 2) (θ : Fin 2 → Fin 3) : ℝ :=
  exampleValue (θ i) * exampleRule θ i

/-- The entries of Figure 6.4; the row is the own report. -/
def exampleSchemeMatrix : Fin 3 → Fin 3 → ℝ := ![![-1, 1, 2], ![1, -2, 1], ![2, 1, -1]]

/-- **Figure 6.4** (Börgers, p. 125): the belief revelation scheme of agent 1, and the symmetric one
of agent 2. -/
def exampleRevelation (i : Fin 2) (r : Fin 3) (o : Others (fun _ : Fin 2 => Fin 3) i) : ℝ :=
  exampleSchemeMatrix r (typeOfOther i o)

/-- The utility from an allocation `a`: the valuation times the probability of getting the good. -/
def exampleUtility (i : Fin 2) (a : Fin 2 → ℝ) (x : Fin 3) : ℝ := exampleValue x * a i

/-- **The properties of Figure 6.4** (Börgers, p. 125): the expected payment of a truthful agent is
zero, and every false report has a positive expected payment. -/
theorem example_6_1_scheme (i : Fin 2) (r : Fin 3) :
    interimMean examplePrior i r (exampleRevelation i r) = 0 ∧
      ∀ x, x ≠ r → 0 < interimMean examplePrior i x (exampleRevelation i r) := by
  refine ⟨(interimMean_eq_zero_two examplePrior_marginal_pos i r _).2 ?_, fun x hx =>
    (interimMean_pos_two examplePrior_marginal_pos i x _).2 ?_⟩
  · simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three]
    fin_cases r <;> norm_num [exampleMatrix, exampleSchemeMatrix]
  · simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num [exampleMatrix, exampleSchemeMatrix]

/-- **The prior of Figure 6.1 satisfies the Crémer-McLean condition** (Börgers, p. 125). -/
theorem example_6_1_cremerMcLean : CremerMcLean examplePrior :=
  (cremerMcLean_iff_scheme examplePrior_marginal_pos).2 fun i r =>
    ⟨exampleRevelation i r, example_6_1_scheme i r⟩

/-- The expected costs, by Figure 6.4, of the type with index `x` who reports `r`. -/
theorem example_6_1_costs (i : Fin 2) (x r : Fin 3) :
    interimMean examplePrior i x (exampleRevelation i r) =
      ![![0, 1 / 7, 9 / 7], ![2 / 3, 0, 2 / 3], ![9 / 7, 1 / 7, 0]] x r := by
  have h := marginal_mul_mean_two (P := examplePrior) i x (exampleRevelation i r)
  rw [examplePrior_marginal] at h
  simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three] at h
  revert h
  fin_cases x <;> fin_cases r <;> norm_num [exampleMatrix, exampleSchemeMatrix] <;> intro h <;>
    linarith

/-- The expected utility of the type `x` after the report `r`, times the probability of `x`, when
`c` times Figure 6.4 is added to the payments. -/
theorem example_6_1_values (c : ℝ) (i : Fin 2) (x r : Fin 3) :
    ∑ y, examplePrior.p (pair i x y) * (exampleUtility i (exampleRule (pair i r y)) x -
      addScheme examplePayment c exampleRevelation i (pair i r y)) =
    ![![0, -(10 + 2 * c) / 40, -(26 + 18 * c) / 40],
      ![(2 - 8 * c) / 40, 0, -(10 + 8 * c) / 40],
      ![(2 - 18 * c) / 40, (4 - 2 * c) / 40, 0]] x r := by
  simp only [examplePrior_pair, addScheme_two, exampleUtility, examplePayment, exampleRule,
    exampleRevelation, typeOfOther_otherType, pair_self, pair_other, Fin.sum_univ_three]
  fin_cases x <;> fin_cases r <;>
    norm_num [exampleMatrix, exampleSchemeMatrix, exampleValue] <;> ring

/-- Adding `0` times a scheme changes nothing. -/
theorem addScheme_zero {ι : Type*} {Θ : ι → Type*}
    (t : ι → ((i : ι) → Θ i) → ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) :
    addScheme t 0 z = t := by
  funext i θ
  simp [addScheme]

/-- **Example 6.1** (Börgers, p. 125): with the payments of Figure 6.3 plus `c` times Figure 6.4 the
mechanism is Bayesian incentive-compatible if and only if `c ≥ 2`. The binding constraint is that
type 3 does not report type 2. -/
theorem example_6_1_bic_iff (c : ℝ) :
    IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment c exampleRevelation) ↔ 2 ≤ c := by
  rw [isBICFin_two examplePrior_marginal_pos]
  simp only [example_6_1_values]
  constructor
  · intro h
    have := h 0 2 1
    norm_num at this
    linarith
  · intro h _ x r
    fin_cases x <;> fin_cases r <;> norm_num <;> linarith

/-- With `c` times Figure 6.4 every false report is strictly worse than the truth if and only if
`c > 2`. -/
theorem example_6_1_strict_iff (c : ℝ) :
    IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment c exampleRevelation) ↔ 2 < c := by
  rw [isStrictBICFin_two examplePrior_marginal_pos]
  simp only [example_6_1_values]
  constructor
  · intro h
    have := h 0 2 1 (by decide)
    norm_num at this
    linarith
  · intro h _ x r
    fin_cases x <;> fin_cases r <;> norm_num <;> linarith

/-- **The rule of Figures 6.2 and 6.3 is not incentive-compatible** (Börgers, p. 125): types 2 and 3
of each agent gain from reporting a lower type. The gains, times the probability of the type, are
`1/20` for type 2 who reports 1, `1/20` for type 3 who reports 1 and `1/10` for type 3 who
reports 2. -/
theorem example_6_1_not_bic :
    ¬ IsBICFin examplePrior exampleUtility exampleRule examplePayment ∧
    (∀ i, ∑ y, examplePrior.p (pair i 1 y) * (exampleUtility i (exampleRule (pair i 0 y)) 1 -
      examplePayment i (pair i 0 y)) = 1 / 20) ∧
    (∀ i, ∑ y, examplePrior.p (pair i 2 y) * (exampleUtility i (exampleRule (pair i 0 y)) 2 -
      examplePayment i (pair i 0 y)) = 1 / 20) ∧
    (∀ i, ∑ y, examplePrior.p (pair i 2 y) * (exampleUtility i (exampleRule (pair i 1 y)) 2 -
      examplePayment i (pair i 1 y)) = 1 / 10) ∧
    ∀ i x, ∑ y, examplePrior.p (pair i x y) * (exampleUtility i (exampleRule (pair i x y)) x -
      examplePayment i (pair i x y)) = 0 := by
  have h := example_6_1_values 0
  simp only [addScheme_zero] at h
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i x => ?_⟩
  · have := (example_6_1_bic_iff 0).not.2 (by norm_num)
    rwa [addScheme_zero] at this
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; fin_cases x <;> norm_num

/-- **"3 is the smallest integer"** (Börgers, p. 125) is right for strict incentives. For incentive
compatibility as in Definition 6.3 the smallest integer is 2: then type 3 is indifferent between the
truth and the report 2. -/
theorem example_6_1_smallest_integer :
    IsLeast {n : ℤ | IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 3 ∧
    IsLeast {n : ℤ | IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 2 := by
  simp only [example_6_1_bic_iff, example_6_1_strict_iff]
  refine ⟨⟨by norm_num, fun n hn => ?_⟩, by norm_num, fun n hn => ?_⟩
  · have h : (2 : ℤ) < n := by exact_mod_cast hn
    omega
  · have h : (2 : ℤ) ≤ n := by exact_mod_cast hn
    exact h

/-- The claim that 3 is the smallest integer multiple that eliminates all incentives to lie
(Börgers, p. 125) fails if "incentive-compatible" has the meaning of Definition 6.3. -/
theorem example_6_1_printed_false :
    ¬ IsLeast {n : ℤ | IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 3 := fun h => by
  have := h.2 example_6_1_smallest_integer.2.1
  norm_num at this

/-- **Figure 6.5** (Börgers, p. 125): the modified payments, Figure 6.3 plus 3 times Figure 6.4. The
rows are the types of agent 1, the columns those of agent 2; the first matrix is the payment of
agent 1, the second that of agent 2. -/
theorem example_6_1_figure_6_5 (x y : Fin 3) :
    addScheme examplePayment 3 exampleRevelation 0 ![x, y] =
      ![![-5 / 2, 3, 6], ![5, -5, 3], ![9, 6, -3 / 2]] x y ∧
    addScheme examplePayment 3 exampleRevelation 1 ![x, y] =
      ![![-5 / 2, 5, 9], ![3, -5, 6], ![6, 3, -3 / 2]] x y := by
  have h : ∀ (i : Fin 2) (r s : Fin 3),
      addScheme examplePayment 3 exampleRevelation i (pair i r s) =
        ![![-5 / 2, 3, 6], ![5, -5, 3], ![9, 6, -3 / 2]] r s := by
    intro i r s
    simp only [addScheme_two, examplePayment, exampleRule, exampleRevelation,
      typeOfOther_otherType, pair_self, pair_other]
    fin_cases r <;> fin_cases s <;> norm_num [exampleSchemeMatrix, exampleValue]
  constructor
  · rw [← pair_zero, h]
  · rw [← pair_one, h]
    fin_cases x <;> fin_cases y <;> rfl

theorem exampleRule_mem (θ : Fin 2 → Fin 3) : exampleRule θ ∈ saleAlloc (Fin 2) := by
  constructor
  · intro i
    unfold exampleRule
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [exampleRule, sub_zero, sub_self]
    generalize θ 0 = x
    generalize θ 1 = y
    fin_cases x <;> fin_cases y <;> norm_num

theorem exampleRule_efficient (θ : Fin 2 → Fin 3) :
    ∑ i, exampleValue (θ i) * exampleRule θ i = ⨆ i, exampleValue (θ i) := by
  rw [Fin.sum_univ_two, iSup_two 0]
  simp only [exampleRule, sub_zero, sub_self]
  generalize θ 0 = x
  generalize θ 1 = y
  fin_cases x <;> fin_cases y <;> norm_num [exampleValue]

/-- **The auction with the payments of Figure 6.5** (Börgers, p. 125) is incentive-compatible, with
strict incentives; it is individually rational at the interim level, where all types have expected
utility zero; it earns the full expected surplus `23/10`; and it is not individually rational ex
post: if the types are 1 and 2, agent 1 gets nothing and pays 3. -/
theorem example_6_1_final :
    IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment 3 exampleRevelation) ∧
    IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment 3 exampleRevelation) ∧
    (∀ i x, interimMean examplePrior i x (fun o => exampleUtility i (exampleRule (glue i x o)) x -
      addScheme examplePayment 3 exampleRevelation i (glue i x o)) = 0) ∧
    expectedRevenue examplePrior (addScheme examplePayment 3 exampleRevelation) = 23 / 10 ∧
    expectedSurplus examplePrior (fun _ => exampleValue) = 23 / 10 ∧
    exampleRule ![0, 1] 0 = 0 ∧
    addScheme examplePayment 3 exampleRevelation 0 ![0, 1] = 3 := by
  have h0 : IsInterimEquivalentFin examplePrior exampleRule
      (fun i θ => exampleValue (θ i) * exampleRule θ i) exampleRule
      (addScheme examplePayment 3 exampleRevelation) := by
    refine ⟨rfl, fun i x => ?_⟩
    simp only [addScheme_glue]
    rw [interimMean_add, interimMean_const_mul, (example_6_1_scheme i x).1, mul_zero, add_zero]
    rfl
  have h1 := full_extraction_of_equivalent (v := fun _ => exampleValue) h0 exampleRule_efficient
  have h2 : expectedSurplus examplePrior (fun _ => exampleValue) = 23 / 10 := by
    rw [expectedSurplus, sum_pair 0]
    simp only [examplePrior_pair, iSup_two 0, pair_self, pair_other, Fin.sum_univ_three]
    norm_num [exampleMatrix, exampleValue]
  refine ⟨(example_6_1_bic_iff 3).2 (by norm_num), (example_6_1_strict_iff 3).2 (by norm_num),
    h1.1, h1.2.trans h2, h2, by norm_num [exampleRule], ?_⟩
  rw [(example_6_1_figure_6_5 0 1).1]
  norm_num

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two buyers with slightly correlated valuations

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem (a) of Section 6.6
(pp. 128-129), a complete solution. The valuation of buyer 1 is 3 or 4, that of buyer 2 is 1 or 2.
The types are the elements of `Fin 2`, and the book's buyers 1 and 2 are the agents `0` and `1`.

* `buyersPrior` (Figure 6.6): the pairs `(3, 1)` and `(4, 2)` have probability `1/4 + ε`, the other
  two `1/4 - ε`, with `0 < ε < 1/4`.
* `problem_6_a_i`: the Crémer-McLean condition, for buyer 1 and also for buyer 2.
* `problem_6_a_ii`: a scheme with expected payment zero after truthful reports, and `4 ε` after
  false ones.
* `problem_6_a_iii`: the good always goes to buyer 1, who pays the valuation in expectation; the
  mechanism is incentive-compatible and individually rational, and its revenue `7/2` is the largest
  of all individually rational mechanisms.
* `problem_6_a_iv`: as `ε → 0` the payments diverge to `-∞` and `+∞`, while the interim expected
  payments do not depend on `ε`.
* `problem_6_a_iv_necessary`: this is so for every mechanism as in (iii), not only for ours.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue)
open Krishna.MechanismDesign (saleAlloc)
open Filter Topology

/-- **Figure 6.6** (Börgers, p. 129): the joint distribution of the valuations. -/
noncomputable def buyersPrior (ε : ℝ) (h : 0 < ε ∧ ε < 1 / 4) :
    SignalLaw fun _ : Fin 2 => Fin 2 where
  p θ := if θ 0 = θ 1 then 1 / 4 + ε else 1 / 4 - ε
  nonneg θ := by
    split_ifs <;> linarith [h.1, h.2]
  total := by
    rw [sum_pair 0]
    simp only [pair_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
    norm_num

/-- The valuations: 3 or 4 for buyer 1, and 1 or 2 for buyer 2. -/
def buyersValue (i x : Fin 2) : ℝ := ![![3, 4], ![1, 2]] i x

/-- A buyer's utility from an allocation. -/
def buyersUtility (i : Fin 2) (a : Fin 2 → ℝ) (x : Fin 2) : ℝ := buyersValue i x * a i

/-- The good always goes to buyer 1. -/
def buyersRule (_ : Fin 2 → Fin 2) : Fin 2 → ℝ := ![1, 0]

/-- The scheme for the revelation of beliefs, for the report `r` and the type `s` of the other
buyer: who reports the same index receives `1/2 - 2ε`, otherwise the payment is `1/2 + 2ε`. -/
noncomputable def buyersSchemeValue (ε : ℝ) (r s : Fin 2) : ℝ :=
  if r = s then -(1 / 2 - 2 * ε) else 1 / 2 + 2 * ε

/-- The scheme as a function of the own report and the other buyer's type. -/
noncomputable def buyersScheme (ε : ℝ) (i r : Fin 2) (o : Others (fun _ : Fin 2 => Fin 2) i) : ℝ :=
  buyersSchemeValue ε r (typeOfOther i o)

/-- The payments of the solution of (iii): buyer 1 pays the valuation plus `1/(4ε)` times the
scheme, buyer 2 pays nothing. -/
noncomputable def buyersPayment (ε : ℝ) (i : Fin 2) (θ : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then buyersValue 0 (θ 0) + 1 / (4 * ε) * buyersSchemeValue ε (θ 0) (θ 1) else 0

variable {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4)

theorem buyersPrior_pair (i x y : Fin 2) :
    (buyersPrior ε h).p (pair i x y) = if x = y then 1 / 4 + ε else 1 / 4 - ε := by
  change (if pair i x y 0 = pair i x y 1 then 1 / 4 + ε else 1 / 4 - ε) = _
  fin_cases i <;> simp [pair, eq_comm]

theorem buyersPrior_vec (x y : Fin 2) :
    (buyersPrior ε h).p ![x, y] = if x = y then 1 / 4 + ε else 1 / 4 - ε := by
  rw [← pair_zero, buyersPrior_pair]

theorem buyersPrior_marginal (i x : Fin 2) : (buyersPrior ε h).marginal i x = 1 / 2 := by
  rw [marginal_two]
  simp only [buyersPrior_pair, Fin.sum_univ_two]
  fin_cases x <;> norm_num

theorem buyersPrior_marginal_pos (i x : Fin 2) : 0 < (buyersPrior ε h).marginal i x := by
  rw [buyersPrior_marginal]
  norm_num

/-- Interim expectations: the other buyer's type has the same index with probability `1/2 + 2ε`. -/
theorem buyersPrior_mean (i x : Fin 2) (f : Others (fun _ : Fin 2 => Fin 2) i → ℝ) :
    interimMean (buyersPrior ε h) i x f =
      (1 / 2 + 2 * ε) * f (otherType i x) + (1 / 2 - 2 * ε) * f (otherType i (1 - x)) := by
  have h1 := marginal_mul_mean_two (P := buyersPrior ε h) i x f
  rw [buyersPrior_marginal] at h1
  simp only [buyersPrior_pair, Fin.sum_univ_two] at h1
  revert h1
  fin_cases x <;> norm_num <;> intro h1 <;> linarith

/-- **Problem (a)(ii)** (Börgers, p. 128). The scheme has expected payment zero if the buyer reports
the own type, and `4ε > 0` otherwise. It works for both buyers; the problem asks for buyer 1. -/
theorem problem_6_a_ii (i r : Fin 2) :
    interimMean (buyersPrior ε h) i r (buyersScheme ε i r) = 0 ∧
      ∀ x, x ≠ r → interimMean (buyersPrior ε h) i x (buyersScheme ε i r) = 4 * ε := by
  constructor
  · rw [buyersPrior_mean]
    simp only [buyersScheme, typeOfOther_otherType, buyersSchemeValue]
    fin_cases r <;> norm_num <;> ring
  · intro x hx
    rw [buyersPrior_mean]
    simp only [buyersScheme, typeOfOther_otherType, buyersSchemeValue]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num <;> ring

/-- **Problem (a)(i)** (Börgers, p. 128): the prior of Figure 6.6 satisfies the Crémer-McLean
condition. For buyer 1 this is the first half of the statement: neither belief is a nonnegative
multiple of the other one. -/
theorem problem_6_a_i :
    (∀ x y : Fin 2, x ≠ y → ¬ ∃ l : ℝ, 0 ≤ l ∧ ∀ o, (buyersPrior ε h).beliefs 0 x o =
      l * (buyersPrior ε h).beliefs 0 y o) ∧ CremerMcLean (buyersPrior ε h) := by
  have hc : CremerMcLean (buyersPrior ε h) :=
    (cremerMcLean_iff_scheme (buyersPrior_marginal_pos h)).2 fun i r =>
      ⟨buyersScheme ε i r, (problem_6_a_ii h i r).1, fun x hx => by
        rw [(problem_6_a_ii h i r).2 x hx]; linarith [h.1]⟩
  refine ⟨fun x y hxy => ?_, hc⟩
  rintro ⟨l, hl, h1⟩
  refine hc 0 x ⟨fun z => if z = y then l else 0, fun z => ?_, by simp [hxy], fun o => ?_⟩
  · dsimp only
    split_ifs
    exacts [hl, le_rfl]
  · simp [h1 o]

/-- The four payments of buyer 1 in the solution of (iii). -/
theorem buyersPayment_values (h0 : ε ≠ 0) :
    buyersPayment ε 0 ![0, 0] = 7 / 2 - 1 / (8 * ε) ∧
    buyersPayment ε 0 ![0, 1] = 7 / 2 + 1 / (8 * ε) ∧
    buyersPayment ε 0 ![1, 0] = 9 / 2 + 1 / (8 * ε) ∧
    buyersPayment ε 0 ![1, 1] = 9 / 2 - 1 / (8 * ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [buyersPayment, buyersSchemeValue, buyersValue] <;> field_simp <;> ring

theorem buyersPayment_mean (x r : Fin 2) :
    interimMean (buyersPrior ε h) 0 x (fun o => buyersPayment ε 0 (glue 0 r o)) =
      buyersValue 0 r + if x = r then 0 else 1 := by
  have h0 := h.1.ne'
  rw [buyersPrior_mean]
  simp only [glue_otherType, pair_zero]
  obtain ⟨h1, h2, h3, h4⟩ := buyersPayment_values h.1.ne'
  fin_cases x <;> fin_cases r <;>
    simp [h1, h2, h3, h4, buyersValue] <;> field_simp <;> ring

/-- **Problem (a)(iii)** (Börgers, p. 129). With the payments `buyersPayment` the rule that always
gives the good to buyer 1 is Bayesian incentive-compatible; both types of buyer 1 expect to pay
their valuation; every type of both buyers has interim expected utility zero, so the mechanism is
individually rational; the expected revenue is `7/2`; and no individually rational mechanism has a
larger one. -/
theorem problem_6_a_iii :
    IsBICFin (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) ∧
    (∀ x, interimMean (buyersPrior ε h) 0 x (fun o => buyersPayment ε 0 (glue 0 x o)) =
      buyersValue 0 x) ∧
    (∀ i x, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i x o)) x - buyersPayment ε i (glue i x o)) = 0) ∧
    IsIRFin (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) (fun _ _ => 0) ∧
    expectedRevenue (buyersPrior ε h) (buyersPayment ε) = 7 / 2 ∧
    ∀ (q : (Fin 2 → Fin 2) → Fin 2 → ℝ) (t : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      (∀ θ, q θ ∈ saleAlloc (Fin 2)) →
      IsIRFin (buyersPrior ε h) buyersUtility q t (fun _ _ => 0) →
        expectedRevenue (buyersPrior ε h) t ≤ 7 / 2 := by
  have hu : ∀ i x r, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i r o)) x - buyersPayment ε i (glue i r o)) =
      if i = 0 then buyersValue 0 x - (buyersValue 0 r + if x = r then 0 else 1) else 0 := by
    intro i x r
    rw [interimMean_sub]
    have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) i,
        buyersUtility i (buyersRule (glue i r o)) x = buyersValue i x * ![1, 0] i := fun _ => rfl
    simp only [e]
    rw [interimMean_const (buyersPrior_marginal_pos h i x).ne']
    fin_cases i
    · have := buyersPayment_mean h x r
      simp only [Fin.zero_eta] at this ⊢
      rw [this]
      simp
    · have e2 : ∀ o : Others (fun _ : Fin 2 => Fin 2) 1,
          buyersPayment ε 1 (glue 1 r o) = 0 := fun _ => rfl
      simp only [Fin.mk_one, e2]
      rw [interimMean_const (buyersPrior_marginal_pos h 1 x).ne']
      simp
  have h0 : ∀ i x, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i x o)) x - buyersPayment ε i (glue i x o)) = 0 := by
    intro i x
    rw [hu]
    simp
  refine ⟨fun i x r => ?_, fun x => by rw [buyersPayment_mean]; simp, h0, fun i x => (h0 i x).ge,
    ?_, fun q t hq hIR => ?_⟩
  · rw [h0, hu]
    fin_cases i <;> fin_cases x <;> fin_cases r <;> norm_num [buyersValue]
  · obtain ⟨h1, h2, h3, h4⟩ := buyersPayment_values h.1.ne'
    have e : ∀ θ, buyersPayment ε 1 θ = 0 := fun _ => rfl
    rw [expectedRevenue, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, Fin.sum_univ_two, e, h1, h2, h3, h4]
    have h0 := h.1.ne'
    norm_num
    field_simp
    ring
  · have hv : ∀ i x, 0 ≤ buyersValue i x := by
      intro i x
      fin_cases i <;> fin_cases x <;> norm_num [buyersValue]
    refine (revenue_le_expectedSurplus (v := buyersValue) hv hq hIR).trans_eq ?_
    rw [expectedSurplus, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, iSup_two 0, Fin.sum_univ_two]
    norm_num [buyersValue]
    ring

omit h in
/-- **Problem (a)(iv)** (Börgers, p. 129). As `ε` tends to zero, the payments of buyer 1 tend to
`-∞` if the valuations are `(3, 1)` or `(4, 2)`, and to `+∞` if they are `(3, 2)` or `(4, 1)`. The
interim expected payments stay at 3 and 4 by `problem_6_a_iii`; in the limit `ε = 0` the types are
independent, and the condition fails. -/
theorem problem_6_a_iv :
    Tendsto (fun ε => buyersPayment ε 0 ![0, 0]) (𝓝[>] 0) atBot ∧
    Tendsto (fun ε => buyersPayment ε 0 ![0, 1]) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε => buyersPayment ε 0 ![1, 0]) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε => buyersPayment ε 0 ![1, 1]) (𝓝[>] 0) atBot := by
  have hlim : Tendsto (fun ε : ℝ => 1 / (8 * ε)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ => (1 / 8 : ℝ) * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    refine h1.congr fun ε => ?_
    rw [one_div, one_div, mul_inv]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 4 := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (tendsto_atBot_add_const_left _ (7 / 2) (tendsto_neg_atTop_atBot.comp hlim)).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').1]
    rfl
  · refine (tendsto_atTop_add_const_left _ (7 / 2) hlim).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.1]
  · refine (tendsto_atTop_add_const_left _ (9 / 2) hlim).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.2.1]
  · refine (tendsto_atBot_add_const_left _ (9 / 2) (tendsto_neg_atTop_atBot.comp hlim)).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.2.2]
    rfl

/-- **Large payments cannot be avoided** (Börgers, Problem (a)(iv), p. 129, and Section 6.4.6,
p. 127). Every incentive-compatible mechanism that always gives the good to buyer 1, for an expected
payment equal to the valuation of each type, has payments of the type 3 that differ by at least
`1/(4ε)` between the two types of buyer 2. So one of them is at least `1/(8ε)` in absolute value. -/
theorem problem_6_a_iv_necessary {t : Fin 2 → (Fin 2 → Fin 2) → ℝ}
    (hB : IsBICFin (buyersPrior ε h) buyersUtility buyersRule t)
    (hm : ∀ x, interimMean (buyersPrior ε h) 0 x (fun o => t 0 (glue 0 x o)) = buyersValue 0 x) :
    1 / (4 * ε) ≤ t 0 ![0, 1] - t 0 ![0, 0] ∧
      1 / (8 * ε) ≤ max |t 0 ![0, 0]| |t 0 ![0, 1]| := by
  have h1 := hB 0 1 0
  rw [interimMean_sub, interimMean_sub, hm] at h1
  have e : ∀ x (r : Fin 2), interimMean (buyersPrior ε h) 0 x (fun o =>
      buyersUtility 0 (buyersRule (glue 0 r o)) x) = buyersValue 0 x := by
    intro x r
    have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) 0,
        buyersUtility 0 (buyersRule (glue 0 r o)) x = buyersValue 0 x * 1 := fun _ => rfl
    simp only [e, mul_one]
    exact interimMean_const (buyersPrior_marginal_pos h 0 x).ne' _
  rw [e, e] at h1
  have h2 := hm 0
  rw [buyersPrior_mean] at h1 h2
  simp only [glue_otherType, pair_zero, sub_zero, sub_self] at h1 h2
  norm_num [buyersValue] at h1 h2
  have h3 : 1 / (4 * ε) ≤ t 0 ![0, 1] - t 0 ![0, 0] := by
    rw [div_le_iff₀ (by linarith [h.1])]
    linarith
  refine ⟨h3, ?_⟩
  have h4 : 1 / (4 * ε) = 2 * (1 / (8 * ε)) := by
    have := h.1.ne'
    field_simp
    norm_num
  have h5 := neg_abs_le (t 0 ![0, 0])
  have h6 := le_abs_self (t 0 ![0, 1])
  have h7 := le_max_left |t 0 ![0, 0]| |t 0 ![0, 1]|
  have h8 := le_max_right |t 0 ![0, 0]| |t 0 ![0, 1]|
  linarith

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Types close to independence, and generic priors

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.6 (pp. 127-128).

* `claim_6_4_6_payment_bound`: if a report changes the expected payments of two types by different
  amounts, the size of the payments is at least the required difference of incentives divided by the
  distance of the beliefs of the two types.
* `claim_6_4_6_near_independence`: so the payments that deter a profitable lie exceed every bound
  if the prior is close enough, in Euclidean space, to one with independent types.
  `claim_6_4_6_two_buyers`: the numbers for the two buyers of Problem (a).
* `claim_6_4_6_open`, `claim_6_4_6_dense`, `claim_6_4_6_generic`: for fixed finite type spaces with
  `#Θᵢ ≤ #Θ₋ᵢ` the Crémer-McLean condition holds for a dense set of priors, and it is stable under
  small changes of the prior.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self)
open Filter Topology

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

/-! ## Large payments -/

/-- The distance (sum of absolute differences) of the beliefs of two types. -/
noncomputable def beliefDistance (P : SignalLaw Θ) (i : ι) (x r : Θ i) : ℝ :=
  ∑ o, |P.beliefs i x o - P.beliefs i r o|

/-- What the type `x` of agent `i` would gain from the report `r` if `x` expected the payment that
the type `r` expects. The belief revelation scheme has to make up for this. -/
noncomputable def temptation (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (x r : Θ i) : ℝ :=
  (interimMean P i x (fun o => u i (q (glue i r o)) x) -
      interimMean P i r fun o => t i (glue i r o)) -
    (interimMean P i x (fun o => u i (q (glue i x o)) x) -
      interimMean P i x fun o => t i (glue i x o))

/-- The temptation depends only on the decision rule and the interim payments, so it is the same for
all mechanisms that are equivalent in the sense of Proposition 6.4. -/
theorem IsInterimEquivalentFin.temptation_eq {t' : ι → ((i : ι) → Θ i) → ℝ}
    (h : IsInterimEquivalentFin P q t q t') (i : ι) (x r : Θ i) :
    temptation P u q t' i x r = temptation P u q t i x r := by
  rw [temptation, temptation, h.2, h.2]

/-- **Incentives need large payments if beliefs are close** (Börgers, p. 127). In a Bayesian
incentive-compatible mechanism in which the payments of agent `i` after the report `r` are at most
`M` in absolute value, the temptation of `x` to report `r` is at most `M` times the distance of the
beliefs of `x` and `r`. -/
theorem claim_6_4_6_payment_bound (hB : IsBICFin P u q t) {i : ι} (x r : Θ i) {M : ℝ}
    (hM : ∀ o, |t i (glue i r o)| ≤ M) :
    temptation P u q t i x r ≤ M * beliefDistance P i x r := by
  have h1 := hB i x r
  rw [interimMean_sub, interimMean_sub] at h1
  have h2 : interimMean P i x (fun o => t i (glue i r o)) -
      interimMean P i r (fun o => t i (glue i r o)) ≤ M * beliefDistance P i x r := by
    rw [interimMean, interimMean, ← Finset.sum_sub_distrib, beliefDistance, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← sub_mul, mul_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM o) (abs_nonneg _)
  rw [temptation]
  linarith

/-- The belief of a type is a continuous function of the prior where the type has positive
probability. -/
theorem continuousAt_belief {p : ((i : ι) → Θ i) → ℝ} {i : ι} {x : Θ i}
    (hp : ∑ o, p (glue i x o) ≠ 0) (o : Others Θ i) :
    ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => p (glue i x o) / ∑ o, p (glue i x o)) p := by
  have h1 : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ o, p (glue i x o) :=
    continuous_finsetSum _ fun o _ => continuous_apply _
  exact (continuous_apply _).continuousAt.div h1.continuousAt hp

/-- **Priors close to independence need large payments** (Börgers, p. 127 and note 3). Let `P₀` be a
prior with independent types that all have positive probability. For all `g > 0` and `M` there is
`δ > 0` with the following property. If the prior `P` differs from `P₀` by less than `δ` at every
type vector, then in every Bayesian incentive-compatible mechanism, some payment of every agent `i`
after every report `r` that tempts some type `x` by at least `g` is larger than `M` in absolute
value. -/
theorem claim_6_4_6_near_independence {P₀ : SignalLaw Θ} (hI : TypesIndependentFin P₀)
    (hP₀ : ∀ i x, 0 < P₀.marginal i x) {g : ℝ} (hg : 0 < g) (M : ℝ) :
    ∃ δ > 0, ∀ P : SignalLaw Θ, (∀ θ, |P.p θ - P₀.p θ| < δ) →
      ∀ (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ),
        IsBICFin P u q t → ∀ i (x r : Θ i), g ≤ temptation P u q t i x r →
          ∃ o, M < |t i (glue i r o)| := by
  let D : (Σ i, Θ i × Θ i) → (((i : ι) → Θ i) → ℝ) → ℝ := fun s p =>
    ∑ o, |p (glue s.1 s.2.1 o) / ∑ o, p (glue s.1 s.2.1 o) -
      p (glue s.1 s.2.2 o) / ∑ o, p (glue s.1 s.2.2 o)|
  have h0 : ∀ s, D s P₀.p = 0 := by
    rintro ⟨i, x, r⟩
    refine Finset.sum_eq_zero fun o _ => ?_
    change |P₀.beliefs i x o - P₀.beliefs i r o| = 0
    rw [hI, hI, sub_self, abs_zero]
  have hc : ∀ s, ContinuousAt (D s) P₀.p := by
    rintro ⟨i, x, r⟩
    refine tendsto_finsetSum _ fun o _ => ?_
    exact ((continuousAt_belief (hP₀ i x).ne' o).sub (continuousAt_belief (hP₀ i r).ne' o)).abs
  have hM : 0 < |M| + 1 := by positivity
  have hev : ∀ᶠ p in 𝓝 P₀.p, ∀ s, D s p < g / (|M| + 1) := by
    refine eventually_all.2 fun s => ?_
    have h1 := (hc s).eventually_lt_const (u := g / (|M| + 1)) (by rw [h0]; positivity)
    exact h1
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun P hP u q t hB i x r hgt => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : D ⟨i, x, r⟩ P.p < g / (|M| + 1) := h ((dist_pi_lt_iff hδ).2 hP) _
  have h2 : beliefDistance P i x r < g / (|M| + 1) := h1
  have h3 := claim_6_4_6_payment_bound hB x r (M := |M| + 1) fun o =>
    (hcon o).trans ((le_abs_self M).trans (by linarith))
  rw [lt_div_iff₀ hM] at h2
  linarith

/-- **The numbers for the two buyers of Problem (a)** (Börgers, pp. 127-129). In the mechanism of
`problem_6_a_iii` the temptation of buyer 1 with the valuation 4 to report 3 is 1 for every `ε`, the
distance of the beliefs of the two types is `8ε`, and so some payment after the report 3 is at
least `1/(8ε)` in absolute value. -/
theorem claim_6_4_6_two_buyers {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4) :
    temptation (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) 0 1 0 = 1 ∧
      beliefDistance (buyersPrior ε h) 0 1 0 = 8 * ε ∧
      ∀ M, (∀ θ, |buyersPayment ε 0 θ| ≤ M) → 1 / (8 * ε) ≤ M := by
  have h1 : temptation (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) 0 1 0 = 1 := by
    have e : ∀ x (r : Fin 2), interimMean (buyersPrior ε h) 0 x (fun o =>
        buyersUtility 0 (buyersRule (glue 0 r o)) x) = buyersValue 0 x := by
      intro x r
      have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) 0,
          buyersUtility 0 (buyersRule (glue 0 r o)) x = buyersValue 0 x * 1 := fun _ => rfl
      simp only [e, mul_one]
      exact interimMean_const (buyersPrior_marginal_pos h 0 x).ne' _
    rw [temptation, e, e, buyersPayment_mean, buyersPayment_mean]
    norm_num [buyersValue]
  have h2 : beliefDistance (buyersPrior ε h) 0 1 0 = 8 * ε := by
    rw [beliefDistance, sum_otherType]
    simp only [beliefs_two, buyersPrior_marginal, buyersPrior_pair, Fin.sum_univ_two]
    norm_num
    rw [abs_of_neg (by linarith [h.1]), abs_of_pos (by linarith [h.1])]
    ring
  refine ⟨h1, h2, fun M hM => ?_⟩
  have h3 := claim_6_4_6_payment_bound (problem_6_a_iii h).1 (i := 0) 1 0 (M := M) fun o => hM _
  rw [h1, h2] at h3
  rw [div_le_iff₀ (by linarith [h.1])]
  exact h3

/-! ## Generic priors -/

/-- **The Crémer-McLean condition is stable** (Börgers, p. 128): if a prior satisfies it, so do all
priors which are close enough. -/
theorem claim_6_4_6_open (hc : CremerMcLean P) :
    ∃ δ > 0, ∀ P' : SignalLaw Θ, (∀ θ, |P'.p θ - P.p θ| < δ) → CremerMcLean P' := by
  have hpos := hc.marginal_pos
  choose z hz0 hz using fun i r => exists_beliefScheme hc i r
  let E : (i : ι) → Θ i → Θ i → (((i : ι) → Θ i) → ℝ) → ℝ := fun i x r p =>
    ∑ o, p (glue i x o) / (∑ o, p (glue i x o)) * z i r o
  have hE : ∀ i x r, ContinuousAt (E i x r) P.p := fun i x r =>
    tendsto_finsetSum _ fun o _ =>
      ((continuousAt_belief (hpos i x).ne' o).mul continuousAt_const)
  have h1 : ∀ i x, ∀ᶠ p in 𝓝 P.p, 0 < ∑ o, p (glue i x o) := by
    intro i x
    have h : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ o, p (glue i x o) :=
      continuous_finsetSum _ fun o _ => continuous_apply _
    exact h.continuousAt.eventually_const_lt (hpos i x)
  have h2 : ∀ i x r, x ≠ r → ∀ᶠ p in 𝓝 P.p, E i r r p < E i x r p := by
    intro i x r hx
    refine (hE i r r).eventually_lt (hE i x r) ?_
    change interimMean P i r (z i r) < interimMean P i x (z i r)
    rw [hz0]
    exact hz i r x hx
  have h3 : ∀ᶠ p in 𝓝 P.p, ∀ i (x : Θ i), 0 < ∑ o, p (glue i x o) :=
    eventually_all.2 fun i => eventually_all.2 (h1 i)
  have h4 : ∀ᶠ p in 𝓝 P.p, ∀ i (x r : Θ i), x ≠ r → E i r r p < E i x r p := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun r => ?_
    by_cases hx : x = r
    · exact Eventually.of_forall fun p h => absurd hx h
    · exact (h2 i x r hx).mono fun p h _ => h
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
  refine ⟨δ, hδ, fun P' hP' => ?_⟩
  obtain ⟨h5, h6⟩ := h ((dist_pi_lt_iff hδ).2 hP')
  have hpos' : ∀ i x, 0 < P'.marginal i x := h5
  refine (cremerMcLean_iff_scheme hpos').2 fun i r =>
    ⟨fun o => z i r o - interimMean P' i r (z i r), ?_, fun x hx => ?_⟩
  · rw [interimMean_sub, interimMean_const (hpos' i r).ne', sub_self]
  · rw [interimMean_sub, interimMean_const (hpos' i x).ne']
    exact sub_pos.2 (h6 i x r hx)

/-- If for each agent the joint probabilities contain a nonsingular square matrix with one row for
each type, the Crémer-McLean condition holds. -/
theorem cremerMcLean_of_det [∀ i, DecidableEq (Θ i)] (hP : ∀ i x, 0 < P.marginal i x)
    (e : (i : ι) → Θ i → Others Θ i)
    (h : ∀ i, (Matrix.of fun x y : Θ i => P.p (glue i x (e i y))).det ≠ 0) : CremerMcLean P := by
  intro i r
  rintro ⟨lam, -, hr, hl⟩
  refine h i (Matrix.exists_vecMul_eq_zero_iff.1
    ⟨fun y => (if y = r then 1 else -lam y) / P.marginal i y, fun h0 => ?_, ?_⟩)
  · have := congrFun h0 r
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact (div_pos one_pos (hP i r)).ne' this
  · funext y
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 : ∀ x, (if x = r then 1 else -lam x) / P.marginal i x * P.p (glue i x (e i y)) =
        (if x = r then P.beliefs i r (e i y) else 0) - lam x * P.beliefs i x (e i y) := by
      intro x
      rw [← P.marginal_mul_beliefs]
      have := (hP i x).ne'
      by_cases hx : x = r
      · subst hx
        simp only [↓reduceIte, hr, zero_mul, sub_zero]
        field_simp
      · simp only [hx, ↓reduceIte, zero_sub]
        field_simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hl, sub_self]

/-- **Generic priors satisfy the Crémer-McLean condition** (Börgers, p. 128). Let the type spaces be
fixed and finite, and let every agent have at most as many types as there are vectors of types of
the others. Then arbitrarily close to every prior there is one of full support which satisfies the
condition. -/
theorem claim_6_4_6_dense (hcard : ∀ i, Fintype.card (Θ i) ≤ Fintype.card (Others Θ i))
    (P : SignalLaw Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : SignalLaw Θ, (∀ θ, 0 < P'.p θ) ∧ (∀ θ, |P'.p θ - P.p θ| < δ) ∧ CremerMcLean P' := by
  classical
  have hemb : ∀ i, ∃ e : Θ i → Others Θ i, Function.Injective e := fun i => by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hcard i)
    exact ⟨e, e.injective⟩
  choose e he using hemb
  let M : (i : ι) → (((i : ι) → Θ i) → ℝ) → Matrix (Θ i) (Θ i) ℝ := fun i p =>
    Matrix.of fun x y => p (glue i x (e i y))
  let U : ι → Set (((i : ι) → Θ i) → ℝ) := fun i => {p | (M i p).det ≠ 0}
  have hMc : ∀ i, Continuous (M i) := fun i =>
    continuous_matrix fun x y => continuous_apply _
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_ne_fun (hMc i).matrix_det continuous_const
  have hUd : ∀ i, Dense (U i) := by
    intro i p
    let w : ((i : ι) → Θ i) → ℝ := fun θ => if others i θ = e i (θ i) then 1 else 0
    let f : ℝ → ((i : ι) → Θ i) → ℝ := fun s θ => p θ + s * w θ
    have hf : Continuous f := by
      refine continuous_pi fun θ => ?_
      exact continuous_const.add (continuous_id.mul continuous_const)
    have h1 : ∀ s, M i (f s) = Matrix.scalar (Θ i) s - -M i p := by
      intro s
      ext x y
      simp only [M, f, w, Matrix.of_apply, others_glue, glue_self, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply, (he i).eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp; ring
      · simp [hxy, Ne.symm hxy]
    have h2 : ∀ s, f s ∈ U i ↔ ¬ (-M i p).charpoly.IsRoot s := by
      intro s
      simp only [U, Set.mem_ofPred_eq, h1, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have h3 : Dense {s | f s ∈ U i} := by
      have h4 : {s | f s ∈ U i} = ((-M i p).charpoly.roots.toFinset : Set ℝ)ᶜ := by
        ext s
        simp only [h2, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
      rw [h4]
      exact (Finset.countable_toSet _).dense_compl ℝ
    have h5 : f 0 ∈ closure (U i) :=
      closure_mono (Set.image_subset_iff.2 fun s hs => hs)
        (image_closure_subset_closure_image hf ⟨0, h3 0, rfl⟩)
    have h6 : f 0 = p := by funext θ; simp [f]
    rwa [h6] at h5
  have hD : Dense (⋂ i, U i) := dense_iInter_of_isOpen hUo hUd
  have hsum : Continuous fun p : ((i : ι) → Θ i) → ℝ => ∑ θ, p θ :=
    continuous_finsetSum _ fun θ _ => continuous_apply θ
  have hN : ∀ θ, ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => p θ / ∑ θ, p θ) P.p := fun θ =>
    (continuous_apply θ).continuousAt.div hsum.continuousAt (by rw [P.total]; exact one_ne_zero)
  have hV : ∀ᶠ p in 𝓝 P.p, ∀ θ, |p θ / ∑ θ, p θ - P.p θ| < δ := by
    refine eventually_all.2 fun θ => ?_
    have h1 : ContinuousAt (fun p : ((i : ι) → Θ i) → ℝ => |p θ / ∑ θ, p θ - P.p θ|) P.p :=
      ((hN θ).sub continuousAt_const).abs
    refine h1.eventually_lt_const ?_
    change |P.p θ / ∑ θ, P.p θ - P.p θ| < δ
    rw [P.total, div_one, sub_self, abs_zero]
    exact hδ
  obtain ⟨V, hVs, hVo, hPV⟩ := eventually_nhds_iff.1 hV
  let O : Set (((i : ι) → Θ i) → ℝ) := {p | ∀ θ, 0 < p θ}
  have hO : IsOpen O := by
    have : O = ⋂ θ, {p | 0 < p θ} := by ext; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun θ => isOpen_lt continuous_const (continuous_apply θ)
  have hVO : (V ∩ O).Nonempty := by
    have h1 : Continuous fun s : ℝ => fun θ => P.p θ + s :=
      continuous_pi fun θ => continuous_const.add continuous_id
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (fun θ => P.p θ + s) ∈ V := by
      refine (h1.tendsto 0).mono_left nhdsWithin_le_nhds (hVo.mem_nhds ?_)
      simpa using hPV
    obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨_, hs, fun θ => add_pos_of_nonneg_of_pos (P.nonneg θ) hs0⟩
  obtain ⟨p, ⟨hpV, hpO⟩, hpU⟩ := hD.inter_open_nonempty _ (hVo.inter hO) hVO
  have hne : Nonempty ((i : ι) → Θ i) := by
    by_contra h1
    have := not_nonempty_iff.1 h1
    simpa using P.total
  have hS : 0 < ∑ θ, p θ := Finset.sum_pos (fun θ _ => hpO θ) Finset.univ_nonempty
  let P' : SignalLaw Θ :=
    { p := fun θ => p θ / ∑ θ, p θ
      nonneg := fun θ => (div_pos (hpO θ) hS).le
      total := by rw [← Finset.sum_div, div_self hS.ne'] }
  have hP' : ∀ θ, 0 < P'.p θ := fun θ => div_pos (hpO θ) hS
  refine ⟨P', hP', hVs p hpV, cremerMcLean_of_det (marginal_pos hP') e fun i => ?_⟩
  have h1 : (Matrix.of fun x y : Θ i => P'.p (glue i x (e i y))) =
      (∑ θ, p θ)⁻¹ • M i p := by
    ext x y
    change p _ / _ = (∑ θ, p θ)⁻¹ * p _
    rw [div_eq_inv_mul]
  rw [h1, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_pos.2 hS).ne') (Set.mem_iInter.1 hpU i)

/-- **Genericity** (Börgers, p. 128): for fixed finite type spaces with `#Θᵢ ≤ #Θ₋ᵢ` for all agents,
arbitrarily close to every prior there is one of full support such that all priors in a
neighbourhood of it satisfy the Crémer-McLean condition. -/
theorem claim_6_4_6_generic (hcard : ∀ i, Fintype.card (Θ i) ≤ Fintype.card (Others Θ i))
    (P : SignalLaw Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : SignalLaw Θ, (∀ θ, 0 < P'.p θ) ∧ (∀ θ, |P'.p θ - P.p θ| < δ) ∧
      ∃ η > 0, ∀ R : SignalLaw Θ, (∀ θ, |R.p θ - P'.p θ| < η) → CremerMcLean R := by
  obtain ⟨P', h1, h2, h3⟩ := claim_6_4_6_dense hcard P hδ
  exact ⟨P', h1, h2, claim_6_4_6_open h3⟩

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Identifiability

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.5, Definition 6.8
(pp. 126-127).

* `Reproducible P Q`: every belief under `Q` is a combination, with nonnegative weights, of the
  beliefs of the same agent under `P`. `Identifiable` (Definition 6.8): only `P` itself, among the
  distributions of full support, is reproducible from `P`.
* `reproducible_iff_joint`: the same in terms of joint probabilities.
* `claim_6_4_5_randomized_reports`: the interpretation on pp. 126-127 through randomised reports.
* `identifiable_iff_all`: if `P` has full support, the restriction to alternative distributions of
  full support is immaterial.
* `independent_identifiable`: independent types satisfy the condition.
* `identifiable_two_agents_iff`: with two agents it is satisfied *only* by independent types.
  `cremerMcLean_identifiable_two_agents`: so with two agents the assumptions of Proposition 6.6
  contradict each other, unless every agent has one type.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne glue_eta sum_glue pairUp
  pairUp_zero pairUp_one sum_pairUp)

variable {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P Q : SignalLaw Θ}

/-- Every belief under `Q` is a combination, with nonnegative weights, of beliefs of the same agent
under `P`. This is the relation that Definition 6.8 (Börgers, p. 126) excludes. -/
def Reproducible (P Q : SignalLaw Θ) : Prop :=
  ∀ i (x : Θ i), ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧
    ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o

/-- **Definition 6.8** (Börgers, p. 126). For every distribution `Q ≠ P` with `Q(θ) > 0` for all `θ`
there are an agent `i` and a type `x` such that for every collection of nonnegative coefficients
`lam` the belief `Q(· ∣ x)` differs from `∑ y, lam y P(· ∣ y)` at some `θ₋ᵢ`. -/
def Identifiable (P : SignalLaw Θ) : Prop :=
  ∀ Q : SignalLaw Θ, Q.p ≠ P.p → (∀ θ, 0 < Q.p θ) → ∃ i, ∃ x : Θ i, ∀ lam : Θ i → ℝ,
    (∀ y, 0 ≤ lam y) → ∃ o, Q.beliefs i x o ≠ ∑ y, lam y * P.beliefs i y o

/-- Definition 6.8 as uniqueness: only `P` is reproducible from `P`. -/
theorem identifiable_iff :
    Identifiable P ↔ ∀ Q : SignalLaw Θ, (∀ θ, 0 < Q.p θ) → Reproducible P Q → Q.p = P.p := by
  constructor
  · intro h Q hQ hR
    by_contra hne
    obtain ⟨i, x, h1⟩ := h Q hne hQ
    obtain ⟨lam, h0, h2⟩ := hR i x
    obtain ⟨o, ho⟩ := h1 lam h0
    exact ho (h2 o)
  · intro h Q hne hQ
    by_contra hc
    push Not at hc
    exact hne (h Q hQ hc)

/-- Reproducibility in terms of the joint probabilities. -/
theorem reproducible_iff_joint (hP : ∀ i x, 0 < P.marginal i x) (hQ : ∀ i x, 0 < Q.marginal i x) :
    Reproducible P Q ↔ ∀ i (r : Θ i), ∃ c : Θ i → ℝ, (∀ x, 0 ≤ c x) ∧
      ∀ o, Q.p (glue i r o) = ∑ x, c x * P.p (glue i x o) := by
  refine forall₂_congr fun i r => ⟨?_, ?_⟩
  · rintro ⟨lam, h0, h⟩
    refine ⟨fun x => Q.marginal i r * lam x / P.marginal i x,
      fun x => div_nonneg (mul_nonneg (hQ i r).le (h0 x)) (hP i x).le, fun o => ?_⟩
    rw [← Q.marginal_mul_beliefs, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.marginal_mul_beliefs]
    have := (hP i x).ne'
    field_simp
  · rintro ⟨c, h0, h⟩
    refine ⟨fun x => c x * P.marginal i x / Q.marginal i r,
      fun x => div_nonneg (mul_nonneg (h0 x) (hP i x).le) (hQ i r).le, fun o => ?_⟩
    have h1 : Q.beliefs i r o = Q.p (glue i r o) / Q.marginal i r := rfl
    rw [h1, h, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.marginal_mul_beliefs]
    ring

/-- If the beliefs of `Q` are combinations of the beliefs of `P`, the weights add up to one. -/
theorem sum_weights_eq_one' (hP : ∀ i x, 0 < P.marginal i x) {i : ι} {x : Θ i}
    (hQ : 0 < Q.marginal i x) {lam : Θ i → ℝ}
    (h : ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o) : ∑ y, lam y = 1 := by
  have h1 := Q.sum_beliefs hQ.ne'
  simp only [h] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, P.sum_beliefs (hP i y).ne', mul_one]

/-- **The interpretation of Definition 6.8** (Börgers, pp. 126-127). `Q` is reproducible from `P` if
and only if every type `x` of every agent `i` can randomise over reports, with probabilities `lam`,
in a way that makes the conditional distribution of the others' types that `P` assigns to the
random report equal to the distribution under `Q`. -/
theorem claim_6_4_5_randomized_reports (hP : ∀ i x, 0 < P.marginal i x)
    (hQ : ∀ i x, 0 < Q.marginal i x) :
    Reproducible P Q ↔ ∀ i (x : Θ i), ∃ lam : Θ i → ℝ, (∀ y, 0 ≤ lam y) ∧ ∑ y, lam y = 1 ∧
      ∀ o, Q.beliefs i x o = ∑ y, lam y * P.beliefs i y o := by
  refine forall₂_congr fun i x => ⟨?_, ?_⟩
  · rintro ⟨lam, h0, h⟩
    exact ⟨lam, h0, sum_weights_eq_one' hP (hQ i x) h, h⟩
  · rintro ⟨lam, h0, -, h⟩
    exact ⟨lam, h0, h⟩

/-- **The restriction to full support in Definition 6.8 is immaterial** if `P` has full support:
if a distribution whose types all have positive probability is reproducible from an identifiable
`P`, it is `P`, because its mixture with `P` has full support. -/
theorem identifiable_iff_all (hP : ∀ θ, 0 < P.p θ) :
    Identifiable P ↔ ∀ Q : SignalLaw Θ, (∀ i x, 0 < Q.marginal i x) → Reproducible P Q →
      Q.p = P.p := by
  rw [identifiable_iff]
  refine ⟨fun h Q hQ hR => ?_, fun h Q hQ hR => h Q (marginal_pos hQ) hR⟩
  let R : SignalLaw Θ :=
    { p := fun θ => (P.p θ + Q.p θ) / 2
      nonneg := fun θ => by linarith [P.nonneg θ, Q.nonneg θ]
      total := by rw [← Finset.sum_div, Finset.sum_add_distrib, P.total, Q.total]; norm_num }
  have hRp : ∀ θ, 0 < R.p θ := fun θ => by
    change 0 < (P.p θ + Q.p θ) / 2
    linarith [hP θ, Q.nonneg θ]
  have hR1 : Reproducible P R := by
    classical
    rw [reproducible_iff_joint (marginal_pos hP) (marginal_pos hRp)]
    intro i r
    obtain ⟨c, h0, hc⟩ := (reproducible_iff_joint (marginal_pos hP) hQ).1 hR i r
    refine ⟨fun x => (c x + if x = r then 1 else 0) / 2, fun x => ?_, fun o => ?_⟩
    · have := h0 x
      dsimp only
      split_ifs <;> linarith
    · change (P.p _ + Q.p _) / 2 = _
      rw [hc]
      simp only [add_div, add_mul, Finset.sum_add_distrib, ite_div, zero_div, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_div]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · ring
  have h1 := h R hRp hR1
  funext θ
  have h2 := congrFun h1 θ
  change (P.p θ + Q.p θ) / 2 = P.p θ at h2
  linarith

/-! ## Independent types -/

/-- If all types of an agent have the same beliefs, for every agent, the types are independent. -/
theorem independent_of_beliefs_eq (h : ∀ i (x y : Θ i) o, P.beliefs i x o = P.beliefs i y o) :
    TypesIndependentFin P := by
  intro i x o
  have h1 : ∀ r, P.p (glue i r o) = P.marginal i r * P.beliefs i x o := fun r => by
    rw [h i x r, P.marginal_mul_beliefs]
  simp only [h1]
  rw [← Finset.sum_mul]
  have h2 : ∑ r, P.marginal i r = 1 := by
    rw [← P.total, sum_glue i]
    rfl
  rw [h2, one_mul]

theorem sum_marginal (P : SignalLaw Θ) (i : ι) : ∑ r, P.marginal i r = 1 := by
  rw [← P.total, sum_glue i]
  rfl

/-- **Independent types are identifiable** if there are at least two agents and every type has
positive probability. -/
theorem independent_identifiable [Nontrivial ι] (hP : ∀ i x, 0 < P.marginal i x)
    (hI : TypesIndependentFin P) : Identifiable P := by
  classical
  rw [identifiable_iff]
  intro Q hQ hR
  have h1 : ∀ i (x : Θ i) o, Q.p (glue i x o) = Q.marginal i x * ∑ r, P.p (glue i r o) := by
    intro i x o
    obtain ⟨lam, -, h⟩ := hR i x
    have h2 := sum_weights_eq_one' hP (marginal_pos hQ i x) h
    simp only [hI i] at h
    rw [← Q.marginal_mul_beliefs, h, ← Finset.sum_mul, h2, one_mul]
  have h3 : ∀ i (x : Θ i), Q.marginal i x = P.marginal i x := by
    intro i x
    have hm : ∀ R : SignalLaw Θ, R.marginal i x = ∑ θ, if θ i = x then R.p θ else 0 := by
      intro R
      rw [sum_glue i]
      simp only [glue_self]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp [SignalLaw.marginal]
    obtain ⟨j, hj⟩ := exists_ne i
    rw [hm, hm, sum_glue j, sum_glue j, Finset.sum_comm,
      Finset.sum_comm (γ := Θ j)]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h4 : ∀ y, glue j y o i = o ⟨i, hj.symm⟩ := fun y => glue_ne j y o ⟨i, hj.symm⟩
    simp only [h4, h1]
    split_ifs
    · rw [← Finset.sum_mul, sum_marginal, one_mul]
    · simp
  funext θ
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  rw [← glue_others i θ, h1, h3, ← hI i (θ i), P.marginal_mul_beliefs]

/-! ## Two agents -/

/-- For two agents, `θ` is given by the types `a` and `b`. -/
theorem glue_zero_pairUp {Θ : Fin 2 → Type*} (a : Θ 0) (o : Others Θ 0) :
    glue 0 a o = pairUp a (o ⟨1, by decide⟩) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact glue_self 0 a o
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact glue_ne 0 a o ⟨1, by decide⟩

theorem glue_one_pairUp {Θ : Fin 2 → Type*} (b : Θ 1) (o : Others Θ 1) :
    glue 1 b o = pairUp (o ⟨0, by decide⟩) b := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact glue_ne 1 b o ⟨0, by decide⟩
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact glue_self 1 b o

theorem marginal_zero_pairUp {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (P : SignalLaw Θ)
    (a : Θ 0) : P.marginal 0 a = ∑ b, P.p (pairUp a b) := by
  classical
  have h := sum_glue 0 fun θ : (j : Fin 2) → Θ j => if θ 0 = a then P.p θ else 0
  rw [sum_pairUp] at h
  simp only [glue_self, pairUp_zero] at h
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp),
    Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)] at h
  simpa [SignalLaw.marginal] using h.symm

theorem marginal_one_pairUp {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (P : SignalLaw Θ)
    (b : Θ 1) : P.marginal 1 b = ∑ a, P.p (pairUp a b) := by
  classical
  have h := sum_glue 1 fun θ : (j : Fin 2) → Θ j => if θ 1 = b then P.p θ else 0
  rw [sum_pairUp] at h
  simp only [glue_self, pairUp_one] at h
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp),
    Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)] at h
  simpa [SignalLaw.marginal] using h.symm

/-- **With two agents identifiability is independence.** For a prior of full support Definition 6.8
(Börgers, p. 126) holds if and only if the types are independent. If the beliefs of a type `a` of
agent 1 and of a type `b` of agent 2 are multiplied, the product distribution is reproducible: every
type of agent 1 could report `a`, and every type of agent 2 could report `b`. -/
theorem identifiable_two_agents_iff {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] {P : SignalLaw Θ}
    (hP : ∀ θ, 0 < P.p θ) : Identifiable P ↔ TypesIndependentFin P := by
  classical
  have hm := marginal_pos hP
  refine ⟨fun h => ?_, independent_identifiable hm⟩
  rw [identifiable_iff] at h
  have key : ∀ (a x : Θ 0) (b y : Θ 1), P.p (pairUp x y) =
      P.p (pairUp a y) / P.marginal 0 a * (P.p (pairUp x b) / P.marginal 1 b) := by
    intro a x b y
    let R : SignalLaw Θ :=
      { p := fun θ => P.p (pairUp a (θ 1)) / P.marginal 0 a *
          (P.p (pairUp (θ 0) b) / P.marginal 1 b)
        nonneg := fun θ => mul_nonneg (div_nonneg (P.nonneg _) (hm 0 a).le)
          (div_nonneg (P.nonneg _) (hm 1 b).le)
        total := by
          rw [sum_pairUp]
          simp only [pairUp_zero, pairUp_one]
          simp only [← Finset.sum_mul, ← Finset.sum_div]
          rw [← marginal_zero_pairUp, div_self (hm 0 a).ne']
          simp only [one_mul]
          rw [← Finset.sum_div, ← marginal_one_pairUp, div_self (hm 1 b).ne'] }
    have hR : ∀ θ, 0 < R.p θ := fun θ =>
      mul_pos (div_pos (hP _) (hm 0 a)) (div_pos (hP _) (hm 1 b))
    have h1 : Reproducible P R := by
      rw [reproducible_iff_joint hm (marginal_pos hR), Fin.forall_fin_two]
      constructor
      · intro r
        refine ⟨fun x => if x = a then P.p (pairUp r b) / P.marginal 1 b / P.marginal 0 a else 0,
          fun x => ?_, fun o => ?_⟩
        · dsimp only
          split_ifs
          exacts [div_nonneg (div_nonneg (P.nonneg _) (hm 1 b).le) (hm 0 a).le, le_rfl]
        · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            glue_zero_pairUp]
          change P.p (pairUp a (o ⟨1, by decide⟩)) / P.marginal 0 a *
            (P.p (pairUp r b) / P.marginal 1 b) = _
          ring
      · intro r
        refine ⟨fun y => if y = b then P.p (pairUp a r) / P.marginal 0 a / P.marginal 1 b else 0,
          fun x => ?_, fun o => ?_⟩
        · dsimp only
          split_ifs
          exacts [div_nonneg (div_nonneg (P.nonneg _) (hm 0 a).le) (hm 1 b).le, le_rfl]
        · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            glue_one_pairUp]
          change P.p (pairUp a r) / P.marginal 0 a *
            (P.p (pairUp (o ⟨0, by decide⟩) b) / P.marginal 1 b) = _
          ring
    exact (congrFun (h R hR h1) (pairUp x y)).symm
  have k0 : ∀ (x : Θ 0) (b : Θ 1), P.p (pairUp x b) / P.marginal 1 b = P.marginal 0 x := by
    intro x b
    rw [marginal_zero_pairUp P x, Finset.sum_congr rfl fun y _ => key x x b y, ← Finset.sum_mul,
      ← Finset.sum_div, ← marginal_zero_pairUp, div_self (hm 0 x).ne', one_mul]
  have k1 : ∀ (a : Θ 0) (y : Θ 1), P.p (pairUp a y) / P.marginal 0 a = P.marginal 1 y := by
    intro a y
    have h2 := (div_eq_iff (hm 1 y).ne').1 (k0 a y)
    rw [h2, mul_comm, mul_div_assoc, div_self (hm 0 a).ne', mul_one]
  refine independent_of_beliefs_eq ?_
  rw [Fin.forall_fin_two]
  constructor
  · intro x y o
    change P.p (glue 0 x o) / P.marginal 0 x = P.p (glue 0 y o) / P.marginal 0 y
    rw [glue_zero_pairUp, glue_zero_pairUp, k1, k1]
  · intro x y o
    change P.p (glue 1 x o) / P.marginal 1 x = P.p (glue 1 y o) / P.marginal 1 y
    rw [glue_one_pairUp, glue_one_pairUp, k0, k0]

/-- **With two agents Proposition 6.6 is empty** (Börgers, p. 127): if a prior of full support
satisfies the Crémer-McLean and the identifiability condition, both agents have only one type. -/
theorem cremerMcLean_identifiable_two_agents {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
    {P : SignalLaw Θ} (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    (i : Fin 2) : Subsingleton (Θ i) := by
  refine ⟨fun x y => ?_⟩
  by_contra hne
  exact claim_6_4_independent_violates ((identifiable_two_agents_iff hP).1 hI) hne hc

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Budget balance with correlated types: the theorem of Kosenok and Severinov

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.5, Proposition 6.6
(p. 127), which the book states without a proof.

* `proposition_6_6`: under the Crémer-McLean condition and identifiability every ex ante budget
  balanced direct mechanism has an equivalent one (with the same interim expected payments of
  truthful agents) which is Bayesian incentive-compatible and ex post budget balanced.
* `proposition_6_6_individual_rationality`: individual rationality is preserved.
* `proposition_6_6_iff`: with at least two agents and a prior of full support the two conditions are
  also necessary.

The proof is our own. The payments to be added are the solution of a finite system of linear
equations and inequalities, and `affine_alternative` gives multipliers if there is none. The
multipliers of the budget equations, after a multiple of the prior has been added, are proportional
to a distribution of full support that is reproducible from the prior. So identifiability says that
they are proportional to the prior; then the Crémer-McLean condition makes all multipliers of the
incentive constraints vanish, and ex ante budget balance contradicts the choice of the multipliers.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne glue_eta sum_glue)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  {P : SignalLaw Θ} {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
  {t : ι → ((i : ι) → Θ i) → ℝ}

omit [Fintype ι] [∀ i, Fintype (Θ i)] in
/-- `glue i r o` determines `r` and `o`. -/
theorem glue_eq_iff (i : ι) (r r' : Θ i) (o o' : Others Θ i) :
    glue i r o = glue i r' o' ↔ r = r' ∧ o = o' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← glue_self i r o, h, glue_self]
    · rw [← others_glue i r o, h, others_glue]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The multipliers vanish.** If `ν(glue i r o) = ∑ x, m i x r P(glue i x o)` with `m ≥ 0` for a
positive function `ν`, then identifiability implies `ν = S P` for a constant `S`, and the
Crémer-McLean condition implies `m i x r = 0` for `x ≠ r`. -/
theorem multipliers_vanish (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    {ν : ((i : ι) → Θ i) → ℝ} (hν : ∀ θ, 0 < ν θ) {m : (i : ι) → Θ i → Θ i → ℝ}
    (hm : ∀ i x r, 0 ≤ m i x r)
    (h : ∀ i r o, ν (glue i r o) = ∑ x, m i x r * P.p (glue i x o)) :
    (∃ S, ∀ θ, ν θ = S * P.p θ) ∧ ∀ i x r, x ≠ r → m i x r = 0 := by
  have hpos := marginal_pos hP
  have hne : Nonempty ((i : ι) → Θ i) := by
    by_contra h1
    have := not_nonempty_iff.1 h1
    simpa using P.total
  have hS : 0 < ∑ θ, ν θ := Finset.sum_pos (fun θ _ => hν θ) Finset.univ_nonempty
  let Q : SignalLaw Θ :=
    { p := fun θ => ν θ / ∑ θ, ν θ
      nonneg := fun θ => (div_pos (hν θ) hS).le
      total := by rw [← Finset.sum_div, div_self hS.ne'] }
  have hQ : ∀ θ, 0 < Q.p θ := fun θ => div_pos (hν θ) hS
  have hR : Reproducible P Q := by
    rw [reproducible_iff_joint hpos (marginal_pos hQ)]
    refine fun i r => ⟨fun x => m i x r / ∑ θ, ν θ, fun x => div_nonneg (hm i x r) hS.le,
      fun o => ?_⟩
    change ν (glue i r o) / _ = _
    rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : ∀ θ, ν θ = (∑ θ, ν θ) * P.p θ := fun θ => by
    have := congrFun (identifiable_iff.1 hI Q hQ hR) θ
    change ν θ / _ = _ at this
    rw [← this, mul_div_cancel₀ _ hS.ne']
  refine ⟨⟨_, h1⟩, fun i x r hxr => ?_⟩
  obtain ⟨z, hz0, hz⟩ := exists_beliefScheme hc i r
  have h2 : ∀ y, ∑ o, P.p (glue i y o) * z o = P.marginal i y * interimMean P i y z := fun y =>
    (marginal_mul_interimMean i y z).symm
  have h3 : ∑ y, m i y r * (P.marginal i y * interimMean P i y z) = 0 := by
    have e1 : ∑ o, ν (glue i r o) * z o = 0 := by
      have e2 : ∑ o, ν (glue i r o) * z o = (∑ θ, ν θ) * ∑ o, P.p (glue i r o) * z o := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by rw [h1 (glue i r o), mul_assoc]
      rw [e2, h2, hz0, mul_zero, mul_zero]
    rw [← e1]
    simp only [h, Finset.sum_mul, ← h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∀ y ∈ Finset.univ, 0 ≤ m i y r * (P.marginal i y * interimMean P i y z) := by
    intro y _
    refine mul_nonneg (hm i y r) (mul_nonneg (hpos i y).le ?_)
    by_cases hy : y = r
    · rw [hy, hz0]
    · exact (hz y hy).le
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 h3 x (Finset.mem_univ x)
  exact (mul_eq_zero.1 h5).resolve_right (mul_pos (hpos i x) (hz x hxr)).ne'

/-- The gain of the type `x` of agent `i` from the report `r`, times the probability of `x`. -/
noncomputable def reportGain (P : SignalLaw Θ) (u : (i : ι) → A → Θ i → ℝ)
    (q : ((i : ι) → Θ i) → A) (t : ι → ((i : ι) → Θ i) → ℝ) (i : ι) (x r : Θ i) : ℝ :=
  P.marginal i x * (interimMean P i x (fun o => u i (q (glue i r o)) x - t i (glue i r o)) -
    interimMean P i x fun o => u i (q (glue i x o)) x - t i (glue i x o))

/-- **Proposition 6.6** (Kosenok and Severinov; Börgers, p. 127), with a proof. Let the prior have
full support and satisfy the Crémer-McLean condition and the identifiability condition. For every
ex ante budget balanced direct mechanism `(q, t)` there are payments `t'` with the same interim
expected payments of truthful agents such that `(q, t')` is Bayesian incentive-compatible and ex
post budget balanced. The alternatives, the utilities and the decision rule are arbitrary. -/
theorem proposition_6_6 (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P) (hI : Identifiable P)
    (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) {t : ι → ((i : ι) → Θ i) → ℝ}
    (hBB : IsExAnteBBFin P t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
      IsExPostBB t' := by
  classical
  have hpos := marginal_pos hP
  let e : ((i : ι) → Θ i) ⊕ (Σ i, Θ i) → (ι × ((i : ι) → Θ i) → ℝ) → ℝ := fun j x =>
    Sum.elim (fun θ => ∑ i, x (i, θ))
      (fun s => ∑ o, P.p (glue s.1 s.2 o) * x (s.1, glue s.1 s.2 o)) j
  let d : ((i : ι) → Θ i) ⊕ (Σ i, Θ i) → ℝ := Sum.elim (fun θ => -∑ i, t i θ) fun _ => 0
  let g : (Σ i, Θ i × Θ i) → (ι × ((i : ι) → Θ i) → ℝ) → ℝ := fun s x =>
    ∑ o, P.p (glue s.1 s.2.1 o) * x (s.1, glue s.1 s.2.2 o)
  let c : (Σ i, Θ i × Θ i) → ℝ := fun s => reportGain P u q t s.1 s.2.1 s.2.2
  have he : ∀ j, IsLinearMap ℝ (e j) := by
    rintro (θ | s)
    · constructor
      · intro x y; simp [e, Finset.sum_add_distrib]
      · intro a x; simp [e, Finset.mul_sum]
    · constructor
      · intro x y; simp [e, mul_add, Finset.sum_add_distrib]
      · intro a x
        simp only [e, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
  have hg : ∀ j, IsLinearMap ℝ (g j) := by
    intro s
    constructor
    · intro x y; simp [g, mul_add, Finset.sum_add_distrib]
    · intro a x
      simp only [g, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
  rcases affine_alternative he d hg c with ⟨x, hx1, hx2⟩ | ⟨ρ, lam, hlam, hz, hv⟩
  · have hm : ∀ i (y r : Θ i), P.marginal i y * interimMean P i y (fun o => x (i, glue i r o)) =
        ∑ o, P.p (glue i y o) * x (i, glue i r o) := fun i y r => marginal_mul_interimMean i y _
    have h0 : ∀ i (r : Θ i), interimMean P i r (fun o => x (i, glue i r o)) = 0 := by
      intro i r
      have h1 := hx1 (Sum.inr ⟨i, r⟩)
      simp only [e, d, Sum.elim_inr] at h1
      rw [← hm] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hpos i r).ne'
    refine ⟨fun i θ => t i θ + x (i, θ), ⟨rfl, fun i r => ?_⟩, fun i y r => ?_, fun θ => ?_⟩
    · rw [interimMean_add, h0, add_zero]
    · have h1 := hx2 ⟨i, y, r⟩
      simp only [g, c, reportGain] at h1
      rw [← hm] at h1
      have h2 := le_of_mul_le_mul_left h1 (hpos i y)
      have h3 : ∀ s, interimMean P i y (fun o => u i (q (glue i s o)) y -
          (t i (glue i s o) + x (i, glue i s o))) =
          interimMean P i y (fun o => u i (q (glue i s o)) y - t i (glue i s o)) -
            interimMean P i y fun o => x (i, glue i s o) := by
        intro s
        rw [← interimMean_sub]
        congr 1
        funext o
        ring
      rw [h3, h3, h0]
      linarith
    · have h1 := hx1 (Sum.inl θ)
      simp only [e, d, Sum.elim_inl] at h1
      rw [Finset.sum_add_distrib, h1, add_neg_cancel]
  · exfalso
    let κ : ℝ := 1 + ∑ θ, |ρ (Sum.inl θ)| / P.p θ + ∑ s : Σ i, Θ i, |ρ (Sum.inr s)|
    have hκ1 : ∀ θ, 0 < -ρ (Sum.inl θ) + κ * P.p θ := by
      intro θ
      have h1 : |ρ (Sum.inl θ)| / P.p θ < κ := by
        have h2 := Finset.single_le_sum (f := fun θ => |ρ (Sum.inl θ)| / P.p θ)
          (fun θ _ => div_nonneg (abs_nonneg _) (hP θ).le) (Finset.mem_univ θ)
        have h3 := Finset.sum_nonneg fun s (_ : s ∈ (Finset.univ : Finset (Σ i, Θ i))) =>
          abs_nonneg (ρ (Sum.inr s))
        simp only [κ]
        linarith
      rw [div_lt_iff₀ (hP θ)] at h1
      linarith [le_abs_self (ρ (Sum.inl θ))]
    have hκ2 : ∀ s, 0 ≤ ρ (Sum.inr s) + κ := by
      intro s
      have h2 := Finset.single_le_sum (f := fun s : Σ i, Θ i => |ρ (Sum.inr s)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      have h3 := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) =>
        div_nonneg (abs_nonneg (ρ (Sum.inl θ))) (hP θ).le
      have h4 := neg_abs_le (ρ (Sum.inr s))
      simp only [κ]
      linarith
    have hdual : ∀ i (r : Θ i) o, ρ (Sum.inl (glue i r o)) + ρ (Sum.inr ⟨i, r⟩) * P.p (glue i r o) +
        ∑ x, lam ⟨i, x, r⟩ * P.p (glue i x o) = 0 := by
      intro i r o
      have h1 := hz fun k => if k = (i, glue i r o) then 1 else 0
      rw [Fintype.sum_sum_type] at h1
      simp only [e, g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h1
      have e1 : ∑ θ, ρ (Sum.inl θ) * ∑ j, (if j = i ∧ θ = glue i r o then (1 : ℝ) else 0) =
          ρ (Sum.inl (glue i r o)) := by
        rw [Finset.sum_eq_single (glue i r o) (fun θ _ hθ => by simp [hθ]) (by simp)]
        simp
      have e2 : ∑ s : Σ i, Θ i, ρ (Sum.inr s) * ∑ o', P.p (glue s.1 s.2 o') *
          (if s.1 = i ∧ glue s.1 s.2 o' = glue i r o then (1 : ℝ) else 0) =
          ρ (Sum.inr ⟨i, r⟩) * P.p (glue i r o) := by
        rw [Finset.sum_eq_single (⟨i, r⟩ : Σ i, Θ i) ?_ (by simp)]
        · simp [glue_eq_iff]
        · rintro ⟨j, s⟩ _ hs
          rw [Finset.sum_eq_zero, mul_zero]
          intro o' _
          rw [ite_eq_right, mul_zero]
          rintro ⟨h2, h3⟩
          dsimp only at h2
          subst h2
          have h4 : s = r := ((glue_eq_iff _ _ _ _ _).1 h3).1
          exact hs (by rw [h4])
      have e3 : ∑ s : Σ i, Θ i × Θ i, lam s * ∑ o', P.p (glue s.1 s.2.1 o') *
          (if s.1 = i ∧ glue s.1 s.2.2 o' = glue i r o then (1 : ℝ) else 0) =
          ∑ x, lam ⟨i, x, r⟩ * P.p (glue i x o) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i ?_ (by simp)]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single r (fun s _ hs => ?_) (by simp)]
          · simp [glue_eq_iff]
          · simp [glue_eq_iff, hs]
        · intro j _ hj
          simp [hj]
      rw [e1, e2, e3] at h1
      exact h1
    obtain ⟨⟨S, hS⟩, h0⟩ := multipliers_vanish hP hc hI (ν := fun θ => -ρ (Sum.inl θ) + κ * P.p θ)
      hκ1 (m := fun i x r => lam ⟨i, x, r⟩ + if x = r then ρ (Sum.inr ⟨i, r⟩) + κ else 0)
      (fun i x r => add_nonneg (hlam _) (by split_ifs; exacts [hκ2 _, le_rfl]))
      (fun i r o => by
        have := hdual i r o
        simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        linarith)
    have h1 : ∀ s, lam s * c s = 0 := by
      rintro ⟨i, x, r⟩
      by_cases hxr : x = r
      · subst hxr
        simp [c, reportGain]
      · have := h0 i x r hxr
        simp only [hxr, ↓reduceIte, add_zero] at this
        rw [this, zero_mul]
    rw [Fintype.sum_sum_type] at hv
    simp only [h1, d, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero] at hv
    have h2 : ∀ θ, ρ (Sum.inl θ) = (κ - S) * P.p θ := fun θ => by
      have := hS θ
      linarith
    have h3 : ∑ θ, ρ (Sum.inl θ) * -∑ i, t i θ = -((κ - S) * ∑ θ, P.p θ * ∑ i, t i θ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun θ _ => by rw [h2]; ring
    rw [h3, hBB, mul_zero, neg_zero] at hv
    exact lt_irrefl _ hv

/-- **Proposition 6.6 with individual rationality** (Börgers, pp. 126-127): if the mechanism is also
individually rational, so is its equivalent. So under the two conditions every decision rule that
can be combined with ex ante budget balanced and individually rational payments has payments which
are Bayesian incentive-compatible, individually rational and ex post budget balanced. -/
theorem proposition_6_6_individual_rationality (hP : ∀ θ, 0 < P.p θ) (hc : CremerMcLean P)
    (hI : Identifiable P) {w : (i : ι) → Θ i → ℝ} (hBB : IsExAnteBBFin P t)
    (hIR : IsIRFin P u q t w) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
      IsExPostBB t' ∧ IsIRFin P u q t' w := by
  obtain ⟨t', h1, h2, h3⟩ := proposition_6_6 hP hc hI u q hBB
  exact ⟨t', h1, h2, h3, (h1.isIRFin_iff w).2 hIR⟩

/-- **The two conditions are necessary** for the conclusion of Proposition 6.6, if the prior has
full support and there are at least two agents. The mechanisms that show this let the type vector be
the decision and have no payments. -/
theorem proposition_6_6_iff [Nontrivial ι] (hP : ∀ θ, 0 < P.p θ) :
    (CremerMcLean P ∧ Identifiable P) ↔
      ∀ (u : (i : ι) → ((i : ι) → Θ i) → Θ i → ℝ) (q : ((i : ι) → Θ i) → (i : ι) → Θ i)
        (t : ι → ((i : ι) → Θ i) → ℝ), IsExAnteBBFin P t →
          ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsInterimEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧
            IsExPostBB t' := by
  classical
  refine ⟨fun h u q t hBB => proposition_6_6 hP h.1 h.2 u q hBB, fun h => ?_⟩
  have hpos := marginal_pos hP
  have key : ∀ i (x r : Θ i), x ≠ r → ∃ t' : ι → ((i : ι) → Θ i) → ℝ,
      (∀ j y, interimMean P j y (fun o => t' j (glue j y o)) = 0) ∧
      (∀ j y s, 0 ≤ interimMean P j y (fun o => t' j (glue j s o))) ∧
      1 ≤ interimMean P i x (fun o => t' i (glue i r o)) ∧ IsExPostBB t' := by
    intro i x r hxr
    obtain ⟨t', ⟨-, h1⟩, h2, h3⟩ := h
      (fun j a y => if ∃ hj : j = i, hj ▸ y = x ∧ a i = r then 1 else 0) id (fun _ _ => 0)
      (by simp [IsExAnteBBFin])
    have h4 : ∀ j y, interimMean P j y (fun o => t' j (glue j y o)) = 0 := by
      intro j y
      rw [h1, interimMean_const (hpos j y).ne']
    have h5 : ∀ j y s, interimMean P j y (fun o => if ∃ hj : j = i, hj ▸ y = x ∧
        glue j s o i = r then (1 : ℝ) else 0) ≤
          interimMean P j y (fun o => t' j (glue j s o)) := by
      intro j y s
      have h6 := h2 j y s
      simp only [id_eq] at h6
      rw [interimMean_sub, interimMean_sub, h4] at h6
      have h7 : interimMean P j y (fun o => if ∃ hj : j = i, hj ▸ y = x ∧
          glue j y o i = r then (1 : ℝ) else 0) = 0 := by
        rw [interimMean]
        refine Finset.sum_eq_zero fun o _ => ?_
        rw [ite_eq_right, mul_zero]
        rintro ⟨rfl, h8, h9⟩
        rw [glue_self] at h9
        exact hxr (h8.symm.trans h9)
      rw [h7] at h6
      linarith
    refine ⟨t', h4, fun j y s => le_trans ?_ (h5 j y s), le_trans ?_ (h5 i x r), h3⟩
    · exact Finset.sum_nonneg fun o _ => mul_nonneg (P.beliefs_nonneg j y o)
        (by dsimp only; split_ifs <;> norm_num)
    · simp only [exists_prop_of_true, true_and, glue_self, ↓reduceIte]
      exact (interimMean_const (hpos i x).ne' 1).ge
  constructor
  · intro i r
    rintro ⟨lam, h0, hr, hl⟩
    have h1 : ∀ x, x ≠ r → lam x = 0 := by
      intro x hx
      obtain ⟨t', h2, h3, h4, -⟩ := key i x r hx
      have h5 := interimMean_of_weights hl fun o => t' i (glue i r o)
      rw [h2] at h5
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (h0 y) (h3 i y r)).1 h5.symm x (Finset.mem_univ x)
      exact (mul_eq_zero.1 h6).resolve_right (by linarith)
    have h2 := sum_weights_eq_one hpos hl
    rw [Finset.sum_eq_zero fun x _ => ?_] at h2
    · norm_num at h2
    · by_cases hx : x = r
      · rw [hx, hr]
      · exact h1 x hx
  · rw [identifiable_iff]
    intro Q hQ hR
    rw [reproducible_iff_joint hpos (marginal_pos hQ)] at hR
    choose c h0 hc using hR
    have hoff : ∀ i r x, x ≠ r → c i r x = 0 := by
      intro i r x hx
      obtain ⟨t', -, h3, h4, h5⟩ := key i x r hx
      have h6 : ∑ j, ∑ s, ∑ y, c j s y *
          (P.marginal j y * interimMean P j y fun o => t' j (glue j s o)) = 0 := by
        have h7 : ∑ j, ∑ θ, Q.p θ * t' j θ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun θ _ => ?_
          rw [← Finset.mul_sum, h5 θ, mul_zero]
        rw [← h7]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_glue j]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [marginal_mul_interimMean, hc j s, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => by ring
      have hnn : ∀ j s y, 0 ≤ c j s y *
          (P.marginal j y * interimMean P j y fun o => t' j (glue j s o)) := fun j s y =>
        mul_nonneg (h0 j s y) (mul_nonneg (hpos j y).le (h3 j y s))
      have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun y _ => hnn j s y).1 h6 i (Finset.mem_univ i)
      have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        Finset.sum_nonneg fun y _ => hnn i s y).1 h8 r (Finset.mem_univ r)
      have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn i r y).1 h9 x
        (Finset.mem_univ x)
      exact (mul_eq_zero.1 h10).resolve_right
        (mul_pos (hpos i x) (lt_of_lt_of_le one_pos h4)).ne'
    have hdiag : ∀ i θ, Q.p θ = c i (θ i) (θ i) * P.p θ := by
      intro i θ
      have h1 := hc i (θ i) (others i θ)
      rw [glue_others] at h1
      rw [h1, Finset.sum_eq_single (θ i) (fun y _ hy => by rw [hoff i _ y hy, zero_mul]) (by simp),
        glue_others]
    have hratio : ∀ i θ, Q.p θ / P.p θ = c i (θ i) (θ i) := fun i θ => by
      rw [hdiag i θ, mul_div_assoc, div_self (hP θ).ne', mul_one]
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hconst : ∀ θ θ' : (i : ι) → Θ i, Q.p θ / P.p θ = Q.p θ' / P.p θ' := by
      intro θ θ'
      have h1 := hratio i θ
      have h2 := hratio i (Function.update θ' i (θ i))
      have h3 := hratio j (Function.update θ' i (θ i))
      have h4 := hratio j θ'
      rw [Function.update_self] at h2
      rw [Function.update_of_ne hij.symm] at h3
      rw [h1, ← h2, h3, h4]
    funext θ
    have h1 : ∀ θ', Q.p θ' = Q.p θ / P.p θ * P.p θ' := fun θ' => by
      rw [hconst θ θ', div_mul_cancel₀ _ (hP θ').ne']
    have h2 : Q.p θ / P.p θ = 1 := by
      have h3 := Q.total
      rw [Finset.sum_congr rfl fun θ' _ => h1 θ', ← Finset.mul_sum, P.total, mul_one] at h3
      exact h3
    rw [h1 θ, h2, one_mul]

end Borgers.BayesianDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An instance of Proposition 6.6, and the two meanings of "equivalent"

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 6.4.1 and 6.4.5 (pp. 121,
126-127) and note 1.

* `threeLaw`: three agents with two types each; a type vector has probability `1/6` if all types are
  equal and `1/9` otherwise. It satisfies the Crémer-McLean condition (`threeLaw_cremerMcLean`) and
  the identifiability condition (`threeLaw_identifiable`), so the assumptions of Proposition 6.6 are
  consistent (`proposition_6_6_instance`).
* `proposition_6_4_strong_false`, `proposition_6_6_strong_false`: note 1 and p. 127 refer to the
  notion of equivalence of Propositions 3.6 and 6.3, by which the expected payments agree for all
  *reports*. With this notion both propositions are false.
* `claim_6_4_5_no_straightforward_generalization`: Proposition 6.3 is false for correlated types
  (p. 126).
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne sum_glue)

/-! ## Three agents with two types -/



/-- The type vector in which agent `i` has the type `a`, and the next two agents, in cyclic order,
have the types `b` and `c`. -/
def tri (i : Fin 3) (a b c : Fin 2) : Fin 3 → Fin 2 := fun j =>
  if j = i then a else if j = i + 1 then b else c

/-- The types of the two agents after agent `i`, in cyclic order. -/
def otherTwo (i : Fin 3) (y : Fin 2 × Fin 2) : Others (fun _ : Fin 3 => Fin 2) i := fun j =>
  if (j : Fin 3) = i + 1 then y.1 else y.2

theorem glue_otherTwo (i : Fin 3) (a : Fin 2) (y : Fin 2 × Fin 2) :
    glue (X := fun _ : Fin 3 => Fin 2) i a (otherTwo i y) = tri i a y.1 y.2 := by
  funext j
  by_cases h : j = i
  · subst h; simp [tri]
  · refine (glue_ne (X := fun _ : Fin 3 => Fin 2) i a (otherTwo i y) ⟨j, h⟩).trans ?_
    simp [tri, h, otherTwo]

theorem otherTwo_bijective (i : Fin 3) : Function.Bijective (otherTwo i) := by
  have h1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
  have h2 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have h3 : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide
  have h4 : ∀ i j : Fin 3, j ≠ i → j ≠ i + 1 → j = i + 2 := by decide
  constructor
  · intro y y' h
    have e1 := congrFun h ⟨i + 1, h1 i⟩
    have e2 := congrFun h ⟨i + 2, h2 i⟩
    simp only [otherTwo, ↓reduceIte, h3 i] at e1 e2
    exact Prod.ext e1 e2
  · intro o
    refine ⟨(o ⟨i + 1, h1 i⟩, o ⟨i + 2, h2 i⟩), funext fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    by_cases h : j = i + 1
    · subst h; simp [otherTwo]
    · have h5 := h4 i j hj h
      subst h5
      simp [otherTwo, h3 i]

/-- Sums over the types of the two other agents. -/
theorem sum_otherTwo (i : Fin 3) (f : Others (fun _ : Fin 3 => Fin 2) i → ℝ) :
    ∑ o, f o = f (otherTwo i (0, 0)) + f (otherTwo i (0, 1)) + (f (otherTwo i (1, 0)) +
      f (otherTwo i (1, 1))) := by
  rw [← (otherTwo_bijective i).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

theorem sum_tri (i : Fin 3) (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ θ, f θ = ∑ a, (f (tri i a 0 0) + f (tri i a 0 1) + (f (tri i a 1 0) + f (tri i a 1 1))) := by
  rw [sum_glue (X := fun _ : Fin 3 => Fin 2) i f]
  simp only [sum_otherTwo, glue_otherTwo]

theorem tri_allEqual (i : Fin 3) (a b c : Fin 2) :
    (tri i a b c 0 = tri i a b c 1 ∧ tri i a b c 1 = tri i a b c 2) ↔ (a = b ∧ b = c) := by
  revert i a b c
  decide

/-- **The instance for Proposition 6.6** (Börgers, p. 127): three agents with two types each. A type
vector has probability `1/6` if the three types are equal, and `1/9` otherwise. -/
noncomputable def threeLaw : SignalLaw fun _ : Fin 3 => Fin 2 where
  p θ := if θ 0 = θ 1 ∧ θ 1 = θ 2 then 1 / 6 else 1 / 9
  nonneg θ := by split_ifs <;> norm_num
  total := by
    rw [sum_tri 0]
    simp only [tri_allEqual, Fin.sum_univ_two]
    norm_num

theorem threeLaw_pos (θ : Fin 3 → Fin 2) : 0 < threeLaw.p θ := by
  change (0 : ℝ) < if θ 0 = θ 1 ∧ θ 1 = θ 2 then 1 / 6 else 1 / 9
  split_ifs <;> norm_num

theorem threeLaw_tri (i : Fin 3) (a b c : Fin 2) :
    threeLaw.p (tri i a b c) = if a = b ∧ b = c then 1 / 6 else 1 / 9 := by
  change (if tri i a b c 0 = tri i a b c 1 ∧ tri i a b c 1 = tri i a b c 2 then (1 : ℝ) / 6
    else 1 / 9) = _
  simp only [tri_allEqual]

theorem threeLaw_mean (i : Fin 3) (x : Fin 2) (f : Others (fun _ : Fin 3 => Fin 2) i → ℝ) :
    threeLaw.marginal i x * interimMean threeLaw i x f =
      (if x = 0 then 1 / 6 else 1 / 9) * f (otherTwo i (0, 0)) +
      1 / 9 * f (otherTwo i (0, 1)) + (1 / 9 * f (otherTwo i (1, 0)) +
      (if x = 1 then 1 / 6 else 1 / 9) * f (otherTwo i (1, 1))) := by
  rw [marginal_mul_interimMean, sum_otherTwo]
  simp only [glue_otherTwo, threeLaw_tri]
  fin_cases x <;> norm_num

/-- `threeLaw` satisfies the Crémer-McLean condition. -/
theorem threeLaw_cremerMcLean : CremerMcLean threeLaw := by
  have hpos := marginal_pos threeLaw_pos
  rw [cremerMcLean_iff_scheme hpos]
  intro i r
  refine ⟨fun o => if o = otherTwo i (r, r) then -2 else
    if o = otherTwo i (1 - r, 1 - r) then 3 else 0, ?_, fun x hx => ?_⟩
  · have h := threeLaw_mean i r fun o => if o = otherTwo i (r, r) then -2 else
      if o = otherTwo i (1 - r, 1 - r) then 3 else 0
    refine (mul_eq_zero.1 (h.trans ?_)).resolve_left (hpos i r).ne'
    simp only [(otherTwo_bijective i).injective.eq_iff, Prod.mk.injEq]
    fin_cases r <;> norm_num
  · have h := threeLaw_mean i x fun o => if o = otherTwo i (r, r) then -2 else
      if o = otherTwo i (1 - r, 1 - r) then 3 else 0
    refine (mul_pos_iff_of_pos_left (hpos i x)).1 (lt_of_lt_of_eq ?_ h.symm)
    simp only [(otherTwo_bijective i).injective.eq_iff, Prod.mk.injEq]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num

/-- `threeLaw` satisfies the identifiability condition. -/
theorem threeLaw_identifiable : Identifiable threeLaw := by
  have hpos := marginal_pos threeLaw_pos
  rw [identifiable_iff]
  intro Q hQ hR
  rw [reproducible_iff_joint hpos (marginal_pos hQ)] at hR
  have h1 : ∀ i r, ∃ c0 c1 : ℝ, 0 ≤ c0 ∧ 0 ≤ c1 ∧
      Q.p (tri i r 0 0) = c0 / 6 + c1 / 9 ∧ Q.p (tri i r 0 1) = c0 / 9 + c1 / 9 ∧
      Q.p (tri i r 1 0) = c0 / 9 + c1 / 9 ∧ Q.p (tri i r 1 1) = c0 / 9 + c1 / 6 := by
    intro i r
    obtain ⟨c, h0, hc⟩ := hR i r
    have h2 : ∀ y : Fin 2 × Fin 2, Q.p (tri i r y.1 y.2) = c 0 * threeLaw.p (tri i 0 y.1 y.2) +
        c 1 * threeLaw.p (tri i 1 y.1 y.2) := by
      intro y
      have := hc (otherTwo i y)
      rw [Fin.sum_univ_two] at this
      simpa only [glue_otherTwo] using this
    refine ⟨c 0, c 1, h0 0, h0 1, ?_, ?_, ?_, ?_⟩
    · rw [h2 (0, 0), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (0, 1), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (1, 0), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (1, 1), threeLaw_tri, threeLaw_tri]; norm_num; ring
  have e0 : ∀ a b c, tri 0 a b c = ![a, b, c] := by decide
  have e1 : ∀ a b c, tri 1 a b c = ![c, a, b] := by decide
  obtain ⟨a0, a1, ha0, ha1, a2, a3, a4, a5⟩ := h1 0 0
  obtain ⟨b0, b1, hb0, hb1, b2, b3, b4, b5⟩ := h1 0 1
  obtain ⟨c0, c1, -, -, c2, c3, c4, c5⟩ := h1 1 0
  obtain ⟨d0, d1, -, -, d2, d3, d4, d5⟩ := h1 1 1
  have ht := Q.total
  rw [sum_tri 0, Fin.sum_univ_two] at ht
  simp only [e0, e1] at a2 a3 a4 a5 b2 b3 b4 b5 c2 c3 c4 c5 d2 d3 d4 d5 ht
  have hs : ∀ x y z, Q.p ![x, y, z] = threeLaw.p ![x, y, z] := by
    intro x y z
    rw [← e0, threeLaw_tri, e0]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num <;> linarith
  funext θ
  have hθ : θ = ![θ 0, θ 1, θ 2] := by
    funext j; fin_cases j <;> rfl
  rw [hθ]
  exact hs _ _ _

/-- **The assumptions of Proposition 6.6 are consistent** (Börgers, p. 127): `threeLaw` has full
support, and satisfies the Crémer-McLean and the identifiability condition. So every ex ante budget
balanced mechanism has an incentive-compatible and ex post budget balanced equivalent. -/
theorem proposition_6_6_instance :
    (∀ θ, 0 < threeLaw.p θ) ∧ CremerMcLean threeLaw ∧ Identifiable threeLaw ∧
      ∀ (A : Type) (u : Fin 3 → A → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → A)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ), IsExAnteBBFin threeLaw t →
          ∃ t' : Fin 3 → (Fin 3 → Fin 2) → ℝ, IsInterimEquivalentFin threeLaw q t q t' ∧
            IsBICFin threeLaw u q t' ∧ IsExPostBB t' :=
  ⟨threeLaw_pos, threeLaw_cremerMcLean, threeLaw_identifiable, fun _ u q _ h =>
    proposition_6_6 threeLaw_pos threeLaw_cremerMcLean threeLaw_identifiable u q h⟩

/-! ## The stronger notion of equivalence -/

/-- A rule that agent 1 wants to manipulate: the decision is `true` if agent 1 reports the type 0,
and agent 1 gets one unit from it, whatever the type; there are no payments. -/
theorem manipulable_rule :
    ¬ IsBICFin threeLaw (fun i a _ => if i = 0 ∧ a = true then 1 else 0)
      (fun θ : Fin 3 → Fin 2 => decide (θ 0 = 0)) fun _ _ => 0 := by
  intro h
  have h1 := h 0 1 0
  simp only [glue_self, one_ne_zero, decide_true, decide_false, and_self, ↓reduceIte,
    Bool.false_eq_true, and_false, sub_zero] at h1
  rw [interimMean_const (marginal_pos threeLaw_pos 0 1).ne',
    interimMean_const (marginal_pos threeLaw_pos 0 1).ne'] at h1
  norm_num at h1

/-- **Proposition 6.4 is false with the notion of equivalence of note 1** (Börgers, pp. 118, 121 and
129), by which the expected payments agree for all types *and all reports*: that notion preserves
incentive compatibility and its failure. Only the interim payments of truthful agents are kept. -/
theorem proposition_6_4_strong_false :
    ∃ P : SignalLaw fun _ : Fin 3 => Fin 2, (∀ θ, 0 < P.p θ) ∧ CremerMcLean P ∧
      ∃ (u : Fin 3 → Bool → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → Bool)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ),
        ¬ ∃ t', IsEquivalentFin P q t q t' ∧ IsBICFin P u q t' :=
  ⟨threeLaw, threeLaw_pos, threeLaw_cremerMcLean, _, _, _, fun ⟨_, h1, h2⟩ =>
    manipulable_rule (h1.isBICFin_iff.1 h2)⟩

/-- **Proposition 6.6 is false with the notion of equivalence of Proposition 6.3**, to which p. 127
of the book refers (Börgers, pp. 118 and 127). -/
theorem proposition_6_6_strong_false :
    ∃ P : SignalLaw fun _ : Fin 3 => Fin 2, (∀ θ, 0 < P.p θ) ∧ CremerMcLean P ∧ Identifiable P ∧
      ∃ (u : Fin 3 → Bool → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → Bool)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ), IsExAnteBBFin P t ∧
        ¬ ∃ t', IsEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧ IsExPostBB t' :=
  ⟨threeLaw, threeLaw_pos, threeLaw_cremerMcLean, threeLaw_identifiable, _, _, fun _ _ => 0,
    by simp [IsExAnteBBFin], fun ⟨_, h1, h2, _⟩ => manipulable_rule (h1.isBICFin_iff.1 h2)⟩

/-- **Proposition 6.3 does not extend to correlated types** (Börgers, p. 126). With the prior of
Figure 6.6 the expected payments for all types and reports determine the payments themselves. So the
ex ante budget balanced payments by which agent 1 pays 1 or receives 1, according to the own type,
have no equivalent ex post budget balanced ones, whatever the decision rule is. -/
theorem claim_6_4_5_no_straightforward_generalization {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4) :
    (∀ (A : Type) (q : (Fin 2 → Fin 2) → A) (t t' : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      IsEquivalentFin (buyersPrior ε h) q t q t' → t' = t) ∧
    ∃ t : Fin 2 → (Fin 2 → Fin 2) → ℝ, IsExAnteBBFin (buyersPrior ε h) t ∧
      ∀ (A : Type) (q : (Fin 2 → Fin 2) → A), ¬ ∃ t' : Fin 2 → (Fin 2 → Fin 2) → ℝ,
        IsEquivalentFin (buyersPrior ε h) q t q t' ∧ IsExPostBB t' := by
  have key : ∀ (A : Type) (q : (Fin 2 → Fin 2) → A) (t t' : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      IsEquivalentFin (buyersPrior ε h) q t q t' → t' = t := by
    rintro A q t t' ⟨-, h1⟩
    have h2 : ∀ i r y, t' i (pair i r y) = t i (pair i r y) := by
      intro i r y
      have e0 := h1 i 0 r
      have e1 := h1 i 1 r
      rw [buyersPrior_mean, buyersPrior_mean] at e0 e1
      simp only [glue_otherType, sub_zero, sub_self] at e0 e1
      have hε := h.1.ne'
      have d0 : ε * (t' i (pair i r 0) - t i (pair i r 0)) = 0 := by
        linear_combination (1 / 2 + 2 * ε) / 4 * e0 - (1 / 2 - 2 * ε) / 4 * e1
      have d1 : ε * (t' i (pair i r 1) - t i (pair i r 1)) = 0 := by
        linear_combination (1 / 2 + 2 * ε) / 4 * e1 - (1 / 2 - 2 * ε) / 4 * e0
      fin_cases y
      · exact sub_eq_zero.1 ((mul_eq_zero.1 d0).resolve_left hε)
      · exact sub_eq_zero.1 ((mul_eq_zero.1 d1).resolve_left hε)
    funext i θ
    have hθ : θ = pair i (θ i) (θ (1 - i)) := by
      have hd : ∀ i j : Fin 2, j = i ∨ j = 1 - i := by decide
      funext j
      rcases hd i j with hj | hj
      · rw [hj, pair_self]
      · rw [hj, pair_other]
    rw [hθ]
    exact h2 _ _ _
  refine ⟨key, fun i θ => if i = 0 then (if θ 0 = 0 then 1 else -1) else 0, ?_, fun A q => ?_⟩
  · rw [IsExAnteBBFin, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, Fin.sum_univ_two]
    norm_num
    ring
  · rintro ⟨t', h1, h2⟩
    have h3 := h2 ![0, 0]
    rw [key A q _ _ h1, Fin.sum_univ_two] at h3
    norm_num at h3

end Borgers.BayesianDesign

set_option linter.style.longLine false
#print axioms Borgers.BayesianDesign.Others
#print axioms Borgers.BayesianDesign.others
#print axioms Borgers.BayesianDesign.others_glue
#print axioms Borgers.BayesianDesign.glue_others
#print axioms Borgers.BayesianDesign.glue_eq_update
#print axioms Borgers.BayesianDesign.measurable_others
#print axioms Borgers.BayesianDesign.measurable_glue
#print axioms Borgers.BayesianDesign.measurable_glue_right
#print axioms Borgers.BayesianDesign.IsConditional
#print axioms Borgers.BayesianDesign.IsConditional.mk
#print axioms Borgers.BayesianDesign.IsConditional.prob
#print axioms Borgers.BayesianDesign.IsConditional.measurable
#print axioms Borgers.BayesianDesign.IsConditional.disintegrates
#print axioms Borgers.BayesianDesign.TypesIndependent
#print axioms Borgers.BayesianDesign.interimUtility
#print axioms Borgers.BayesianDesign.IsBIC
#print axioms Borgers.BayesianDesign.IsIR
#print axioms Borgers.BayesianDesign.IsExPostBB
#print axioms Borgers.BayesianDesign.IsExAnteBB
#print axioms Borgers.BayesianDesign.interimPayment
#print axioms Borgers.BayesianDesign.IsEquivalent
#print axioms Borgers.BayesianDesign.IsInterimEquivalent
#print axioms Borgers.BayesianDesign.HasInterimUtility
#print axioms Borgers.BayesianDesign.HasInterimPayments
#print axioms Borgers.BayesianDesign.interimUtility_eq
#print axioms Borgers.BayesianDesign.IsEquivalent.isInterimEquivalent
#print axioms Borgers.BayesianDesign.IsEquivalent.interimUtility_eq
#print axioms Borgers.BayesianDesign.IsEquivalent.isBIC_iff
#print axioms Borgers.BayesianDesign.IsInterimEquivalent.isIR_iff
#print axioms Borgers.BayesianDesign.interimMean
#print axioms Borgers.BayesianDesign.TypesIndependentFin
#print axioms Borgers.BayesianDesign.IsBICFin
#print axioms Borgers.BayesianDesign.IsIRFin
#print axioms Borgers.BayesianDesign.IsExAnteBBFin
#print axioms Borgers.BayesianDesign.IsEquivalentFin
#print axioms Borgers.BayesianDesign.IsInterimEquivalentFin
#print axioms Borgers.BayesianDesign.interimMean_add
#print axioms Borgers.BayesianDesign.interimMean_sub
#print axioms Borgers.BayesianDesign.interimMean_const_mul
#print axioms Borgers.BayesianDesign.interimMean_mono
#print axioms Borgers.BayesianDesign.interimMean_const
#print axioms Borgers.BayesianDesign.marginal_mul_interimMean
#print axioms Borgers.BayesianDesign.sum_prior_eq
#print axioms Borgers.BayesianDesign.marginal_pos
#print axioms Borgers.BayesianDesign.IsEquivalentFin.isInterimEquivalentFin
#print axioms Borgers.BayesianDesign.IsEquivalentFin.isBICFin_iff
#print axioms Borgers.BayesianDesign.IsInterimEquivalentFin.isIRFin_iff
#print axioms Borgers.BayesianDesign.IsInterimEquivalentFin.expected_payment
#print axioms Borgers.BayesianDesign.priorMeasure
#print axioms Borgers.BayesianDesign.beliefMeasure
#print axioms Borgers.BayesianDesign.integral_priorMeasure
#print axioms Borgers.BayesianDesign.integrable_beliefMeasure
#print axioms Borgers.BayesianDesign.integral_beliefMeasure
#print axioms Borgers.BayesianDesign.isBICFin_iff
#print axioms Borgers.BayesianDesign.isIRFin_iff
#print axioms Borgers.BayesianDesign.isExAnteBBFin_iff
#print axioms Borgers.BayesianDesign.isEquivalentFin_iff
#print axioms Borgers.BayesianDesign.isInterimEquivalentFin_iff
#print axioms Borgers.BayesianDesign.priorMeasure_apply
#print axioms Borgers.BayesianDesign.beliefMeasure_apply
#print axioms Borgers.BayesianDesign.sum_glue_ennreal
#print axioms Borgers.BayesianDesign.isConditional_finite
#print axioms Borgers.BayesianDesign.typesIndependentFin_iff
#print axioms Borgers.BayesianDesign.IsConditional.kernel
#print axioms Borgers.BayesianDesign.IsConditional.isMarkovKernel
#print axioms Borgers.BayesianDesign.IsConditional.map_eq_compProd
#print axioms Borgers.BayesianDesign.IsConditional.integral_eq
#print axioms Borgers.BayesianDesign.productBelief
#print axioms Borgers.BayesianDesign.productPrior_rect
#print axioms Borgers.BayesianDesign.isProbabilityMeasure_productBelief
#print axioms Borgers.BayesianDesign.isConditional_productPrior
#print axioms Borgers.BayesianDesign.typesIndependent_productPrior
#print axioms Borgers.BayesianDesign.typesIndependent_finset
#print axioms Borgers.BayesianDesign.claim_6_2_independent_iff_product
#print axioms Borgers.BayesianDesign.messages
#print axioms Borgers.BayesianDesign.IsBayesianEquilibrium
#print axioms Borgers.BayesianDesign.messages_update
#print axioms Borgers.BayesianDesign.revelation_principle
#print axioms Borgers.BayesianDesign.isBIC_iff_truthful
#print axioms Borgers.BayesianDesign.isBIC_of_dominant
#print axioms Borgers.BayesianDesign.mixedMessages
#print axioms Borgers.BayesianDesign.IsMixedEquilibrium
#print axioms Borgers.BayesianDesign.revelation_principle_mixed
#print axioms Borgers.BayesianDesign.revelation_principle_instance
#print axioms Borgers.BayesianDesign.interimDecision
#print axioms Borgers.BayesianDesign.lotteryUtility
#print axioms Borgers.BayesianDesign.IsRegularRule
#print axioms Borgers.BayesianDesign.IsRegularRule.mk
#print axioms Borgers.BayesianDesign.IsRegularRule.measurable_q
#print axioms Borgers.BayesianDesign.IsRegularRule.measurable_u
#print axioms Borgers.BayesianDesign.IsRegularRule.integrable
#print axioms Borgers.BayesianDesign.TypesIndependent.belief_eq
#print axioms Borgers.BayesianDesign.measurable_section
#print axioms Borgers.BayesianDesign.equation_6_1
#print axioms Borgers.BayesianDesign.lotteryUtility_interimDecision
#print axioms Borgers.BayesianDesign.claim_6_3_beliefs
#print axioms Borgers.BayesianDesign.interimUtility_eq_of_independent
#print axioms Borgers.BayesianDesign.isBIC_iff_interim
#print axioms Borgers.BayesianDesign.ownPayment_interim
#print axioms Borgers.BayesianDesign.proposition_6_1
#print axioms Borgers.BayesianDesign.proposition_6_1_display
#print axioms Borgers.BayesianDesign.interimLottery
#print axioms Borgers.BayesianDesign.implementable_iff_lotteries
#print axioms Borgers.BayesianDesign.claim_6_3_two_classes
#print axioms Borgers.BayesianDesign.claim_6_3_monotone_iff
#print axioms Borgers.BayesianDesign.claim_6_3_two_alternatives
#print axioms Borgers.BayesianDesign.claim_6_3_single_unit
#print axioms Borgers.BayesianDesign.claim_6_3_participation
#print axioms Borgers.BayesianDesign.claim_6_3_deficit
#print axioms Borgers.BayesianDesign.proposition_6_2_segment
#print axioms Borgers.BayesianDesign.convexOn_Icc_abs_le
#print axioms Borgers.BayesianDesign.interim_continuousOn_segment
#print axioms Borgers.BayesianDesign.proposition_6_2_lineSegments
#print axioms Borgers.BayesianDesign.proposition_6_2
#print axioms Borgers.BayesianDesign.endpointLaw
#print axioms Borgers.BayesianDesign.isProbabilityMeasure_endpointLaw
#print axioms Borgers.BayesianDesign.twoAgentJump
#print axioms Borgers.BayesianDesign.twoAgentJumpPayment
#print axioms Borgers.BayesianDesign.proposition_6_2_printed_false
#print axioms Borgers.BayesianDesign.proposition_6_2_instance
#print axioms Borgers.BayesianDesign.proposition_6_3
#print axioms Borgers.BayesianDesign.proposition_6_3_bic
#print axioms Borgers.BayesianDesign.proposition_6_3_finite
#print axioms Borgers.BayesianDesign.soloLaw
#print axioms Borgers.BayesianDesign.soloLaw_marginal
#print axioms Borgers.BayesianDesign.proposition_6_3_one_agent_false
#print axioms Borgers.BayesianDesign.proposition_6_5
#print axioms Borgers.BayesianDesign.affine_alternative
#print axioms Borgers.BayesianDesign.CremerMcLean
#print axioms Borgers.BayesianDesign.cremerMcLean_iff_subtype
#print axioms Borgers.BayesianDesign.CremerMcLean.marginal_pos
#print axioms Borgers.BayesianDesign.sum_weights_eq_one
#print axioms Borgers.BayesianDesign.interimMean_of_weights
#print axioms Borgers.BayesianDesign.claim_6_4_convex_hull
#print axioms Borgers.BayesianDesign.claim_6_4_rank
#print axioms Borgers.BayesianDesign.claim_6_4_identical
#print axioms Borgers.BayesianDesign.claim_6_4_independent_violates
#print axioms Borgers.BayesianDesign.claim_6_4_beliefs_injective
#print axioms Borgers.BayesianDesign.exists_beliefScheme
#print axioms Borgers.BayesianDesign.cremerMcLean_iff_scheme
#print axioms Borgers.BayesianDesign.addScheme
#print axioms Borgers.BayesianDesign.addScheme_glue
#print axioms Borgers.BayesianDesign.IsStrictBICFin
#print axioms Borgers.BayesianDesign.scheme_isBIC
#print axioms Borgers.BayesianDesign.proposition_6_4_scheme
#print axioms Borgers.BayesianDesign.proposition_6_4
#print axioms Borgers.BayesianDesign.proposition_6_4_converse
#print axioms Borgers.BayesianDesign.claim_6_4_interim_payments_free
#print axioms Borgers.BayesianDesign.claim_6_4_revenue_equivalence_fails
#print axioms Borgers.BayesianDesign.claim_6_4_individual_rationality
#print axioms Borgers.BayesianDesign.expectedRevenue
#print axioms Borgers.BayesianDesign.expectedSurplus
#print axioms Borgers.BayesianDesign.revenue_le_expectedSurplus
#print axioms Borgers.BayesianDesign.full_extraction_of_equivalent
#print axioms Borgers.BayesianDesign.claim_6_4_full_extraction
#print axioms Borgers.BayesianDesign.exists_efficient_allocation
#print axioms Borgers.BayesianDesign.logPayment
#print axioms Borgers.BayesianDesign.claim_6_4_log_rule
#print axioms Borgers.BayesianDesign.logLagrangian
#print axioms Borgers.BayesianDesign.equation_6_6
#print axioms Borgers.BayesianDesign.equation_6_6_solution
#print axioms Borgers.BayesianDesign.logScheme
#print axioms Borgers.BayesianDesign.beliefs_pos
#print axioms Borgers.BayesianDesign.logScheme_strict
#print axioms Borgers.BayesianDesign.claim_6_4_log_mechanism
#print axioms Borgers.BayesianDesign.claim_6_4_log_interim_payments
#print axioms Borgers.BayesianDesign.claim_6_4_log_alters_payments
#print axioms Borgers.BayesianDesign.pair
#print axioms Borgers.BayesianDesign.otherType
#print axioms Borgers.BayesianDesign.pair_zero
#print axioms Borgers.BayesianDesign.pair_one
#print axioms Borgers.BayesianDesign.one_sub_ne
#print axioms Borgers.BayesianDesign.pair_self
#print axioms Borgers.BayesianDesign.pair_other
#print axioms Borgers.BayesianDesign.typeOfOther
#print axioms Borgers.BayesianDesign.typeOfOther_otherType
#print axioms Borgers.BayesianDesign.glue_otherType
#print axioms Borgers.BayesianDesign.otherType_bijective
#print axioms Borgers.BayesianDesign.sum_otherType
#print axioms Borgers.BayesianDesign.sum_pair
#print axioms Borgers.BayesianDesign.marginal_two
#print axioms Borgers.BayesianDesign.beliefs_two
#print axioms Borgers.BayesianDesign.marginal_mul_mean_two
#print axioms Borgers.BayesianDesign.addScheme_two
#print axioms Borgers.BayesianDesign.iSup_two
#print axioms Borgers.BayesianDesign.isBICFin_two
#print axioms Borgers.BayesianDesign.isStrictBICFin_two
#print axioms Borgers.BayesianDesign.interimMean_eq_zero_two
#print axioms Borgers.BayesianDesign.interimMean_pos_two
#print axioms Borgers.BayesianDesign.exampleMatrix
#print axioms Borgers.BayesianDesign.examplePrior
#print axioms Borgers.BayesianDesign.examplePrior_pair
#print axioms Borgers.BayesianDesign.examplePrior_marginal
#print axioms Borgers.BayesianDesign.examplePrior_marginal_pos
#print axioms Borgers.BayesianDesign.exampleValue
#print axioms Borgers.BayesianDesign.exampleRule
#print axioms Borgers.BayesianDesign.examplePayment
#print axioms Borgers.BayesianDesign.exampleSchemeMatrix
#print axioms Borgers.BayesianDesign.exampleRevelation
#print axioms Borgers.BayesianDesign.exampleUtility
#print axioms Borgers.BayesianDesign.example_6_1_scheme
#print axioms Borgers.BayesianDesign.example_6_1_cremerMcLean
#print axioms Borgers.BayesianDesign.example_6_1_costs
#print axioms Borgers.BayesianDesign.example_6_1_values
#print axioms Borgers.BayesianDesign.addScheme_zero
#print axioms Borgers.BayesianDesign.example_6_1_bic_iff
#print axioms Borgers.BayesianDesign.example_6_1_strict_iff
#print axioms Borgers.BayesianDesign.example_6_1_not_bic
#print axioms Borgers.BayesianDesign.example_6_1_smallest_integer
#print axioms Borgers.BayesianDesign.example_6_1_printed_false
#print axioms Borgers.BayesianDesign.example_6_1_figure_6_5
#print axioms Borgers.BayesianDesign.exampleRule_mem
#print axioms Borgers.BayesianDesign.exampleRule_efficient
#print axioms Borgers.BayesianDesign.example_6_1_final
#print axioms Borgers.BayesianDesign.buyersPrior
#print axioms Borgers.BayesianDesign.buyersValue
#print axioms Borgers.BayesianDesign.buyersUtility
#print axioms Borgers.BayesianDesign.buyersRule
#print axioms Borgers.BayesianDesign.buyersSchemeValue
#print axioms Borgers.BayesianDesign.buyersScheme
#print axioms Borgers.BayesianDesign.buyersPayment
#print axioms Borgers.BayesianDesign.buyersPrior_pair
#print axioms Borgers.BayesianDesign.buyersPrior_vec
#print axioms Borgers.BayesianDesign.buyersPrior_marginal
#print axioms Borgers.BayesianDesign.buyersPrior_marginal_pos
#print axioms Borgers.BayesianDesign.buyersPrior_mean
#print axioms Borgers.BayesianDesign.problem_6_a_ii
#print axioms Borgers.BayesianDesign.problem_6_a_i
#print axioms Borgers.BayesianDesign.buyersPayment_values
#print axioms Borgers.BayesianDesign.buyersPayment_mean
#print axioms Borgers.BayesianDesign.problem_6_a_iii
#print axioms Borgers.BayesianDesign.problem_6_a_iv
#print axioms Borgers.BayesianDesign.problem_6_a_iv_necessary
#print axioms Borgers.BayesianDesign.beliefDistance
#print axioms Borgers.BayesianDesign.temptation
#print axioms Borgers.BayesianDesign.IsInterimEquivalentFin.temptation_eq
#print axioms Borgers.BayesianDesign.claim_6_4_6_payment_bound
#print axioms Borgers.BayesianDesign.continuousAt_belief
#print axioms Borgers.BayesianDesign.claim_6_4_6_near_independence
#print axioms Borgers.BayesianDesign.claim_6_4_6_two_buyers
#print axioms Borgers.BayesianDesign.claim_6_4_6_open
#print axioms Borgers.BayesianDesign.cremerMcLean_of_det
#print axioms Borgers.BayesianDesign.claim_6_4_6_dense
#print axioms Borgers.BayesianDesign.claim_6_4_6_generic
#print axioms Borgers.BayesianDesign.Reproducible
#print axioms Borgers.BayesianDesign.Identifiable
#print axioms Borgers.BayesianDesign.identifiable_iff
#print axioms Borgers.BayesianDesign.reproducible_iff_joint
#print axioms Borgers.BayesianDesign.sum_weights_eq_one'
#print axioms Borgers.BayesianDesign.claim_6_4_5_randomized_reports
#print axioms Borgers.BayesianDesign.identifiable_iff_all
#print axioms Borgers.BayesianDesign.independent_of_beliefs_eq
#print axioms Borgers.BayesianDesign.sum_marginal
#print axioms Borgers.BayesianDesign.independent_identifiable
#print axioms Borgers.BayesianDesign.glue_zero_pairUp
#print axioms Borgers.BayesianDesign.glue_one_pairUp
#print axioms Borgers.BayesianDesign.marginal_zero_pairUp
#print axioms Borgers.BayesianDesign.marginal_one_pairUp
#print axioms Borgers.BayesianDesign.identifiable_two_agents_iff
#print axioms Borgers.BayesianDesign.cremerMcLean_identifiable_two_agents
#print axioms Borgers.BayesianDesign.glue_eq_iff
#print axioms Borgers.BayesianDesign.multipliers_vanish
#print axioms Borgers.BayesianDesign.reportGain
#print axioms Borgers.BayesianDesign.proposition_6_6
#print axioms Borgers.BayesianDesign.proposition_6_6_individual_rationality
#print axioms Borgers.BayesianDesign.proposition_6_6_iff
#print axioms Borgers.BayesianDesign.tri
#print axioms Borgers.BayesianDesign.otherTwo
#print axioms Borgers.BayesianDesign.glue_otherTwo
#print axioms Borgers.BayesianDesign.otherTwo_bijective
#print axioms Borgers.BayesianDesign.sum_otherTwo
#print axioms Borgers.BayesianDesign.sum_tri
#print axioms Borgers.BayesianDesign.tri_allEqual
#print axioms Borgers.BayesianDesign.threeLaw
#print axioms Borgers.BayesianDesign.threeLaw_pos
#print axioms Borgers.BayesianDesign.threeLaw_tri
#print axioms Borgers.BayesianDesign.threeLaw_mean
#print axioms Borgers.BayesianDesign.threeLaw_cremerMcLean
#print axioms Borgers.BayesianDesign.threeLaw_identifiable
#print axioms Borgers.BayesianDesign.proposition_6_6_instance
#print axioms Borgers.BayesianDesign.manipulable_rule
#print axioms Borgers.BayesianDesign.proposition_6_4_strong_false
#print axioms Borgers.BayesianDesign.proposition_6_6_strong_false
#print axioms Borgers.BayesianDesign.claim_6_4_5_no_straightforward_generalization
