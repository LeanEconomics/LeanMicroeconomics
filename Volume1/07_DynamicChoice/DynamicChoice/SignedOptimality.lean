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

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

variable (Ω H P)

/-- Consistent conditional probability laws, observed histories and one-period transitions. -/
structure SignedPathProblem where
  path : P → (t : ℕ) → Kernel (H t) Ω
  next : P → (t : ℕ) → Kernel (H t) (H (t + 1))
  path_probability : ∀ σ t, IsMarkovKernel (path σ t)
  next_probability : ∀ σ t, IsMarkovKernel (next σ t)
  history : (t : ℕ) → Ω → H t
  history_measurable : ∀ t, Measurable (history t)
  support : ∀ σ t h, ∀ᵐ ω ∂path σ t h, history t ω = h
  tower : ∀ σ t, (path σ (t + 1)) ∘ₖ (next σ t) = path σ t

variable {Ω H P}

attribute [instance] SignedPathProblem.path_probability SignedPathProblem.next_probability

/-- Dating the observation places varying history spaces in one disjoint union. -/
def SignedPathProblem.record (D : SignedPathProblem Ω H P) (t : ℕ) (ω : Ω) : Sigma H :=
  ⟨t, D.history t ω⟩

/-- Conditional expected utility from a history under a given strategy. -/
noncomputable def signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (h : H t) : EReal := extendedExpectation (D.path σ t h) u

/-- The extended supremum of feasible conditional strategy values. -/
noncomputable def signedOptimalValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (t : ℕ) (h : H t) : EReal := ⨆ σ, signedPathValue D u σ t h

/-- Conservation preserves the optimal continuation value over one period. -/
def SignedConserving (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, signedOptimalValue D u t h =
    extendedExpectation (D.next σ t h) (signedOptimalValue D u (t + 1))

/-- Unimprovability rules out a profitable one-period deviation followed by the same plan. -/
def SignedUnimprovable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ π t h, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) ≤
    signedPathValue D u σ t h

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Signed strategy values satisfy one-step recursion under either uniform utility bound. -/
theorem signedPathValue_tower (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (σ : P) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h =
      extendedExpectation (D.next σ t h) (signedPathValue D u σ (t + 1)) := by
  unfold signedPathValue
  rw [← D.tower σ t]
  rcases hb with hl | hu'
  · exact extendedExpectation_comp_lower _ _ _ hu K hl
  · exact extendedExpectation_comp_upper _ _ _ hu K hu'

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- A6.4's conserving implication for optimal signed strategies on varying history spaces. -/
theorem signed_optimal_conserving (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    {σ : P} (hσ : ∀ t h, signedPathValue D u σ t h = signedOptimalValue D u t h) :
    SignedConserving D u σ := by
  have he t : signedPathValue D u σ t = signedOptimalValue D u t := funext (hσ t)
  intro t h
  rw [← hσ t h, signedPathValue_tower D hu K hb, he]

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- The one-period inequality is exactly the source's maximization equality for unimprovability. -/
theorem signedUnimprovable_iff_maximum (D : SignedPathProblem Ω H P) {u : Ω → EReal}
    (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (σ : P) : SignedUnimprovable D u σ ↔ ∀ t h,
      signedPathValue D u σ t h =
        ⨆ π, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) := by
  constructor
  · intro hs t h
    apply le_antisymm
    · rw [signedPathValue_tower D hu K hb]
      exact le_iSup (fun π => extendedExpectation (D.next π t h)
        (signedPathValue D u σ (t + 1))) σ
    · exact iSup_le fun π => hs π t h
  · intro hs π t h
    rw [hs t h]
    exact le_iSup (fun τ => extendedExpectation (D.next τ t h)
      (signedPathValue D u σ (t + 1))) π

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- The conditional expectation of an already observed quantity is that quantity. -/
theorem observed_expectation (D : SignedPathProblem Ω H P) (σ : P) (t : ℕ)
    (h : H t) (v : H t → EReal) :
    extendedExpectation (D.path σ t h) (fun ω => v (D.history t ω)) = v h := by
  calc
    _ = extendedExpectation (D.path σ t h) (fun _ => v h) :=
      extendedExpectation_congr_ae _ ((D.support σ t h).mono fun _ he => congrArg v he)
    _ = _ := extendedExpectation_const_ereal _ _

/-- One-step conservation iterates through every finite number of periods. -/
theorem signed_conservation_iterates (D : SignedPathProblem Ω H P) (σ : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, v t h = extendedExpectation (D.next σ t h) (v (t + 1)))
    (n t : ℕ) (h : H t) :
    v t h = extendedExpectation (D.path σ t h) (fun ω => v (t + n) (D.history (t + n) ω)) := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D σ t h (v t)).symm
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path σ (t + 1) ∘ₖ D.next σ t) h) f =
          extendedExpectation (D.next σ t h) (fun k =>
            extendedExpectation (D.path σ (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht, hc t h]
      apply congrArg (extendedExpectation (D.next σ t h))
      funext k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

/-- One-step no-improvement iterates through every finite block of deviations. -/
theorem signed_no_improvement_iterates (D : SignedPathProblem Ω H P) (π : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, extendedExpectation (D.next π t h) (v (t + 1)) ≤ v t h)
    (n t : ℕ) (h : H t) :
    extendedExpectation (D.path π t h) (fun ω => v (t + n) (D.history (t + n) ω)) ≤ v t h := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D π t h (v t)).le
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path π (t + 1) ∘ₖ D.next π t) h) f =
          extendedExpectation (D.next π t h) (fun k =>
            extendedExpectation (D.path π (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht]
      apply le_trans (extendedExpectation_mono _ ?_) (hc t h)
      intro k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Conditional expected utility cannot exceed the best compatible complete-history utility. -/
theorem signedPathValue_le_upperEnvelope (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    signedPathValue D u σ t (D.history t ω) ≤ upperHistoryEnvelope D.record u t ω := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      le_iSup_of_le η (le_iSup_of_le (congrArg (Sigma.mk t) he) le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), u η ≤ upperHistoryEnvelope D.record u t ω)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Conditional expected utility cannot fall below the worst compatible utility. -/
theorem lowerEnvelope_le_signedPathValue (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (σ : P) (t : ℕ) (ω : Ω) :
    lowerHistoryEnvelope D.record u t ω ≤ signedPathValue D u σ t (D.history t ω) := by
  have h := extendedExpectation_mono_ae (D.path σ t (D.history t ω))
    ((D.support σ t (D.history t ω)).mono fun η he =>
      iInf_le_of_le η (iInf_le_of_le (congrArg (Sigma.mk t) he) le_rfl) :
        ∀ᵐ η ∂D.path σ t (D.history t ω), lowerHistoryEnvelope D.record u t ω ≤ u η)
  simpa only [extendedExpectation_const_ereal, signedPathValue] using h

/-- Countable partial histories make upper envelopes measurable without selecting a maximizer. -/
theorem upperEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (upperHistoryEnvelope D.record u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h : H t => ⨆ η, ⨆ (_ : D.record t η = Sigma.mk t h), u η)).comp
      (D.history_measurable t)

/-- Countable partial histories also make lower envelopes measurable. -/
theorem lowerEnvelope_measurable (D : SignedPathProblem Ω H P) (u : Ω → EReal) (t : ℕ) :
    Measurable (lowerHistoryEnvelope D.record u t) := by
  exact (measurable_of_countable _ : Measurable
    (fun h : H t => ⨅ η, ⨅ (_ : D.record t η = Sigma.mk t h), u η)).comp
      (D.history_measurable t)

/-- **Proposition A6.7**, upper-convergent case: conserving strategies are optimal. -/
theorem conserving_optimal_upper_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    apply iSup_le
    intro π
    have hp := extendedExpectation_mono (D.path π s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  have hlim := extendedExpectation_tendsto_antitone (D.path σ t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  change signedOptimalValue D u t h ≤ extendedExpectation (D.path σ t h) u
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [signed_conservation_iterates D σ (signedOptimalValue D u) K (Or.inr hv) hσ n t h]
  apply extendedExpectation_mono
  intro ω
  exact iSup_le fun π => signedPathValue_le_upperEnvelope D u π (t + n) ω

/-- **Proposition A6.7**, lower-convergent case: unimprovable strategies are optimal. -/
theorem unimprovable_optimal_lower_convergent (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω, Tendsto (fun n => lowerHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω)))
    {σ : P} (hσ : SignedUnimprovable D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hp
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  apply iSup_le
  intro π
  have hl n ω : -((K : ℝ) : EReal) ≤ lowerHistoryEnvelope D.record u (t + n) ω :=
    le_iInf fun η => le_iInf fun _ => hb η
  have hlim := extendedExpectation_tendsto_monotone (D.path π t h)
    (fun n => lowerEnvelope_measurable D u (t + n)) hu K hl hb
    (fun ω i j hij => lowerHistoryEnvelope_monotone D.record hh u ω
      (Nat.add_le_add_left hij t))
    (fun ω => by
      simpa only [Function.comp_def, Nat.add_comm] using
        (ht ω).comp (tendsto_add_atTop_nat t))
  change extendedExpectation (D.path π t h) u ≤ signedPathValue D u σ t h
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hi := signed_no_improvement_iterates D π (signedPathValue D u σ) K (Or.inl hv)
    (hσ π) n t h
  exact (extendedExpectation_mono _ fun ω =>
    lowerEnvelope_le_signedPathValue D u σ (t + n) ω).trans hi

/-- A fully observed persistent state supplies a nonvacuous conditional-kernel model. -/
noncomputable def fullyObservedProblem {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] : SignedPathProblem S (fun _ => S) P where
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

/-- In the fully observed model the conditional value is exactly the observed utility. -/
theorem fullyObservedProblem_value {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (u : S → EReal) (σ : P) (t : ℕ) (h : S) :
    signedPathValue fullyObservedProblem u σ t h = u h :=
  observed_expectation fullyObservedProblem σ t h u

/-- The model's optimal value is also the observed utility, on arbitrary states. -/
theorem fullyObservedProblem_optimal {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nonempty P] (u : S → EReal) (t : ℕ) (h : S) :
    signedOptimalValue (fullyObservedProblem : SignedPathProblem S (fun _ => S) P) u t h = u h := by
  simp only [signedOptimalValue, fullyObservedProblem_value, iSup_const]

end Kreps.DynamicChoice
