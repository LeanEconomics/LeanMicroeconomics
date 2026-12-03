/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedRewardOptimality

/-!
# Optimality on constructed infinite trajectories

Kreps I, Appendix 6, pp. 492–501. The Ionescu–Tulcea path laws supply the
dependent-history signed verification interface. Support and composition are proved
from the construction, rather than imposed on the utility or optimal value. Partial
histories can have different types at every date, and complete paths can be uncountable.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder Filter
open scoped NNReal Topology

variable {X : ℕ → Type*} {P : Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSingletonClass (X n)]

/-- A family of measurable strategy transitions generates a consistent signed path problem. -/
noncomputable def trajectoryProblem (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] :
    SignedPathProblem (∀ n, X n) (PartialHistory X) P where
  path := fun σ t => conditionalPathLaw (κ σ) t
  next := fun σ t => Kernel.partialTraj (κ σ) t (t + 1)
  path_probability := fun _ _ => inferInstance
  next_probability := fun _ _ => inferInstance
  history := frestrictLe
  history_measurable := measurable_frestrictLe
  support := fun σ t h => conditionalPathLaw_support (κ σ) t h
  tower := fun σ t => conditionalPathLaw_comp (κ σ) (Nat.le_succ t)

/-- Prefix observations retain every previously observed coordinate. -/
theorem trajectoryProblem_perfect_recall (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] : HistoryRefines (trajectoryProblem κ).record := by
  intro s t hst ω η he
  change (⟨t, frestrictLe t ω⟩ : Sigma (PartialHistory X)) = ⟨t, frestrictLe t η⟩ at he
  have hp := sigma_mk_injective he
  change (⟨s, frestrictLe s ω⟩ : Sigma (PartialHistory X)) = ⟨s, frestrictLe s η⟩
  apply congrArg (Sigma.mk s)
  funext i
  exact congrFun hp ⟨i.val, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.property).trans hst)⟩

/-- The verification value is precisely expectation under the constructed strategy law. -/
theorem trajectoryProblem_value (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] (u : (∀ n, X n) → EReal) (σ : P) (t : ℕ)
    (h : PartialHistory X t) :
    signedPathValue (trajectoryProblem κ) u σ t h =
      extendedExpectation (conditionalPathLaw (κ σ) t h) u := rfl

variable [∀ n, Countable (X n)]

/-- A6.7's conserving implication, with all conditional laws constructed from transitions. -/
theorem constructed_conserving_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] {u : (∀ n, X n) → EReal}
    (hu : Measurable u) (K : ℝ≥0) (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope (trajectoryProblem κ).record u n ω)
      atTop (𝓝 (u ω))) {σ : P} (hσ : SignedConserving (trajectoryProblem κ) u σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h) u =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h) u :=
  conserving_optimal_upper_convergent (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    hu K hb ht hσ t h

/-- A6.7's unimprovable implication on the same constructed infinite-history laws. -/
theorem constructed_unimprovable_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] {u : (∀ n, X n) → EReal}
    (hu : Measurable u) (K : ℝ≥0) (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω, Tendsto (fun n => lowerHistoryEnvelope (trajectoryProblem κ).record u n ω)
      atTop (𝓝 (u ω))) {σ : P} (hσ : SignedUnimprovable (trajectoryProblem κ) u σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h) u =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h) u :=
  unimprovable_optimal_lower_convergent (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    hu K hb ht hσ t h

/-- Bounded discounted verification on actual constructed strategy-dependent path laws. -/
theorem constructed_discounted_optimal (κ : P → HistoryTransition X)
    [∀ σ n, IsMarkovKernel (κ σ n)] (r : ℕ → (∀ n, X n) → ℝ)
    (hm : ∀ n, Measurable (r n)) (hr : SignedRewardAdapted (trajectoryProblem κ).record r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (M : ℝ≥0)
    (hb : ∀ n ω, ‖r n ω‖ ≤ (M : ℝ)) {σ : P}
    (hσ : SignedConserving (trajectoryProblem κ) (fun ω => (discountedTotal δ r ω : EReal)) σ ∨
      SignedUnimprovable (trajectoryProblem κ) (fun ω => (discountedTotal δ r ω : EReal)) σ)
    (t : ℕ) (h : PartialHistory X t) :
    extendedExpectation (conditionalPathLaw (κ σ) t h)
      (fun ω => (discountedTotal δ r ω : EReal)) =
      ⨆ π, extendedExpectation (conditionalPathLaw (κ π) t h)
        (fun ω => (discountedTotal δ r ω : EReal)) :=
  proposition_A6_8c (trajectoryProblem κ) (trajectoryProblem_perfect_recall κ)
    r hm hr hδ hδ' M hb hσ t h

end Kreps.DynamicChoice
