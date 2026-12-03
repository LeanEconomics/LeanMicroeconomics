/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ConditionalPaths
import DynamicChoice.HistoryEnvelopes

/-!
# Signed optimality from upper and lower convergence

Kreps I, Proposition A6.7, pp. 499–501. Partial histories are countable, as in the
source's rigorous treatment on pp. 492–494; strategies and complete-history spaces
need not be finite. Conditional path kernels and their one-step composition law are
primitive inputs. Conservation is iterated from its one-step definition, not assumed
as a finite-horizon conclusion. Utility may reach either infinite endpoint.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω H P : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [Countable H] [MeasurableSingletonClass H]

/-- Consistent conditional probability laws, observed histories and one-period transitions. -/
structure SignedPathProblem (Ω H P : Type*) [MeasurableSpace Ω] [MeasurableSpace H] where
  path : P → ℕ → Kernel H Ω
  next : P → ℕ → Kernel H H
  path_probability : ∀ σ t, IsMarkovKernel (path σ t)
  next_probability : ∀ σ t, IsMarkovKernel (next σ t)
  history : ℕ → Ω → H
  history_measurable : ∀ t, Measurable (history t)
  support : ∀ σ t h, ∀ᵐ ω ∂path σ t h, history t ω = h
  tower : ∀ σ t, (path σ (t + 1)) ∘ₖ (next σ t) = path σ t

attribute [instance] SignedPathProblem.path_probability SignedPathProblem.next_probability

/-- Conditional expected utility from a history under a given strategy. -/
noncomputable def signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (h : H) : EReal := extendedExpectation (D.path σ t h) u

/-- The extended supremum of feasible conditional strategy values. -/
noncomputable def signedOptimalValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (t : ℕ) (h : H) : EReal := ⨆ σ, signedPathValue D u σ t h

/-- Conservation preserves the optimal continuation value over one period. -/
def SignedConserving (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, signedOptimalValue D u t h =
    extendedExpectation (D.next σ t h) (signedOptimalValue D u (t + 1))

/-- Unimprovability rules out a profitable one-period deviation followed by the same plan. -/
def SignedUnimprovable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ π t h, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) ≤
    signedPathValue D u σ t h

omit [Countable H] [MeasurableSingletonClass H] in
/-- The conditional expectation of an already observed quantity is that quantity. -/
theorem observed_expectation (D : SignedPathProblem Ω H P) (σ : P) (t : ℕ)
    (h : H) (v : H → EReal) :
    extendedExpectation (D.path σ t h) (fun ω => v (D.history t ω)) = v h := by
  calc
    _ = extendedExpectation (D.path σ t h) (fun _ => v h) :=
      extendedExpectation_congr_ae _ ((D.support σ t h).mono fun _ he => congrArg v he)
    _ = _ := extendedExpectation_const_ereal _ _

/-- One-step conservation iterates through every finite number of periods. -/
theorem signed_conservation_iterates (D : SignedPathProblem Ω H P) (σ : P)
    (v : ℕ → H → EReal) (K : ℝ≥0) (hb : ∀ t h, v t h ≤ ((K : ℝ) : EReal))
    (hc : ∀ t h, v t h = extendedExpectation (D.next σ t h) (v (t + 1)))
    (n t : ℕ) (h : H) :
    v t h = extendedExpectation (D.path σ t h) (fun ω => v (t + n) (D.history (t + n) ω)) := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D σ t h (v t)).symm
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht := extendedExpectation_comp_upper (D.next σ t) (D.path σ (t + 1)) h
        hm K (fun ω => hb _ _)
      rw [D.tower] at ht
      rw [ht, hc t h]
      apply congrArg (extendedExpectation (D.next σ t h))
      funext k
      simpa only [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t + 1) k

/-- One-step no-improvement iterates through every finite block of deviations. -/
theorem signed_no_improvement_iterates (D : SignedPathProblem Ω H P) (π : P)
    (v : ℕ → H → EReal) (K : ℝ≥0) (hb : ∀ t h, -((K : ℝ) : EReal) ≤ v t h)
    (hc : ∀ t h, extendedExpectation (D.next π t h) (v (t + 1)) ≤ v t h)
    (n t : ℕ) (h : H) :
    extendedExpectation (D.path π t h) (fun ω => v (t + n) (D.history (t + n) ω)) ≤ v t h := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D π t h (v t)).le
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht := extendedExpectation_comp_lower (D.next π t) (D.path π (t + 1)) h
        hm K (fun ω => hb _ _)
      rw [D.tower] at ht
      rw [ht]
      apply le_trans (extendedExpectation_mono _ ?_) (hc t h)
      intro k
      simpa only [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (t + 1) k

omit [Countable H] [MeasurableSingletonClass H] in
/-- Conditional expected utility cannot exceed the best compatible complete-history utility. -/
theorem signedPathValue_le_upperEnvelope (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    signedPathValue D u σ t (D.history t ω) ≤ upperHistoryEnvelope D.history u t ω := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      le_iSup_of_le η (le_iSup_of_le he le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), u η ≤ upperHistoryEnvelope D.history u t ω)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

omit [Countable H] [MeasurableSingletonClass H] in
/-- Conditional expected utility cannot fall below the worst compatible utility. -/
theorem lowerEnvelope_le_signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    lowerHistoryEnvelope D.history u t ω ≤ signedPathValue D u σ t (D.history t ω) := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      iInf_le_of_le η (iInf_le_of_le he le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), lowerHistoryEnvelope D.history u t ω ≤ u η)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

/-- Countable partial histories make upper envelopes measurable without selecting a maximizer. -/
theorem upperEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (upperHistoryEnvelope D.history u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h => ⨆ η, ⨆ (_ : D.history t η = h), u η)).comp (D.history_measurable t)

/-- Countable partial histories also make lower envelopes measurable. -/
theorem lowerEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (lowerHistoryEnvelope D.history u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h => ⨅ η, ⨅ (_ : D.history t η = h), u η)).comp (D.history_measurable t)

/-- **Proposition A6.7**, upper-convergent case: conserving strategies are optimal. -/
theorem conserving_optimal_upper_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.history) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope D.history u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedConserving D u σ) (t : ℕ) (h : H) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    apply iSup_le
    intro π
    have hp := extendedExpectation_mono (D.path π s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  have hlim := extendedExpectation_tendsto_antitone (D.path σ t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.history u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.history hh u ω (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  change signedOptimalValue D u t h ≤ extendedExpectation (D.path σ t h) u
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [signed_conservation_iterates D σ (signedOptimalValue D u) K hv hσ n t h]
  apply extendedExpectation_mono
  intro ω
  exact iSup_le fun π => signedPathValue_le_upperEnvelope D u π (t + n) ω

/-- **Proposition A6.7**, lower-convergent case: unimprovable strategies are optimal. -/
theorem unimprovable_optimal_lower_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.history) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω, Tendsto (fun n => lowerHistoryEnvelope D.history u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedUnimprovable D u σ) (t : ℕ) (h : H) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hp
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  apply iSup_le
  intro π
  have hl n ω : -((K : ℝ) : EReal) ≤ lowerHistoryEnvelope D.history u (t + n) ω :=
    le_iInf fun η => le_iInf fun _ => hb η
  have hlim := extendedExpectation_tendsto_monotone (D.path π t h)
    (fun n => lowerEnvelope_measurable D u (t + n)) hu K hl hb
    (fun ω i j hij => lowerHistoryEnvelope_monotone D.history hh u ω
      (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  change extendedExpectation (D.path π t h) u ≤ signedPathValue D u σ t h
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hi := signed_no_improvement_iterates D π (signedPathValue D u σ) K hv (hσ π) n t h
  exact (extendedExpectation_mono _ fun ω =>
    lowerEnvelope_le_signedPathValue D u σ (t + n) ω).trans hi

/-- A fully observed persistent state supplies a nonvacuous conditional-kernel model. -/
noncomputable def fullyObservedProblem : SignedPathProblem H H P where
  path := fun _ _ => Kernel.id
  next := fun _ _ => Kernel.id
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := fun _ => id
  history_measurable := fun _ => measurable_id
  support := fun _ _ h => by
    simpa only [Kernel.id_apply, Filter.EventuallyEq, Function.const_apply, id_eq] using
      (ae_eq_dirac (a := h) id)
  tower := fun _ _ => Kernel.id_comp Kernel.id

omit [Countable H] in
/-- In the fully observed model the conditional value is exactly the observed utility. -/
theorem fullyObservedProblem_value (u : H → EReal) (σ : P) (t : ℕ) (h : H) :
    signedPathValue fullyObservedProblem u σ t h = u h :=
  observed_expectation fullyObservedProblem σ t h u

omit [Countable H] in
/-- The model's optimal value is also the observed utility, on arbitrary states. -/
theorem fullyObservedProblem_optimal [Nonempty P] (u : H → EReal) (t : ℕ) (h : H) :
    signedOptimalValue (fullyObservedProblem : SignedPathProblem H H P) u t h = u h := by
  simp only [signedOptimalValue, fullyObservedProblem_value, iSup_const]

end Kreps.DynamicChoice
