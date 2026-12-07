/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedOptimality
import DynamicChoice.SignedSelection

/-!
# Signed Bellman principle under contingent kernel pasting

Kreps I, Proposition A6.1 and Proposition A6.4, pp. 494–497. The Bellman equation
follows from the conditional tower law and closure of strategy path kernels under
contingent pasting. Epsilon selection handles upper-bounded negative-infinite values;
monotone selection handles lower-bounded positive-infinite values.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Choose an entire continuation strategy separately at every next partial history. -/
noncomputable def continuationKernel (D : SignedPathProblem Ω H P) (t : ℕ)
    (c : H (t + 1) → P) : Kernel (H (t + 1)) Ω where
  toFun := fun h => D.path (c h) (t + 1) h
  measurable' := measurable_of_countable _

/-- Contingent continuation kernels preserve probability. -/
theorem continuationKernel_isMarkov (D : SignedPathProblem Ω H P) (t : ℕ)
    (c : H (t + 1) → P) : IsMarkovKernel (continuationKernel D t c) :=
  ⟨fun h => inferInstanceAs (IsProbabilityMeasure (D.path (c h) (t + 1) h))⟩

attribute [instance] continuationKernel_isMarkov

/-- Feasible strategy laws are closed under choosing a continuation after the next observation. -/
def KernelPasting (D : SignedPathProblem Ω H P) : Prop :=
  ∀ π t (c : H (t + 1) → P), ∃ σ,
    D.path σ t = (continuationKernel D t c) ∘ₖ (D.next π t)

/-- Kernel pasting yields the required conditional payoff equality, including infinite values. -/
theorem kernelPasting_values (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (π : P) (t : ℕ) (h : H t) (c : H (t + 1) → P) :
    ∃ σ, signedPathValue D u σ t h = extendedExpectation (D.next π t h)
      (fun k => signedPathValue D u (c k) (t + 1) k) := by
  obtain ⟨σ, hσ⟩ := hp π t c
  refine ⟨σ, ?_⟩
  unfold signedPathValue
  rw [hσ]
  rcases hb with hl | hu'
  · exact extendedExpectation_comp_lower _ _ _ hu K hl
  · exact extendedExpectation_comp_upper _ _ _ hu K hu'

/-- **Proposition A6.1** on signed, one-sided bounded utilities and countable partial histories. -/
theorem bellman_signed [Nonempty P] (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : H t) :
    signedOptimalValue D u t h =
      ⨆ π, extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) := by
  have hs π : extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) =
      ⨆ c : H (t + 1) → P, extendedExpectation (D.next π t h)
        (fun k => signedPathValue D u (c k) (t + 1) k) := by
    rcases hb with hl | hu'
    · apply signed_contingent_sup_lower _ (fun σ k => signedPathValue D u σ (t + 1) k) K
      intro σ k
      have hh := extendedExpectation_mono (D.path σ (t + 1) k) hl
      simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hh
    · apply signed_contingent_sup_upper _ (fun σ k => signedPathValue D u σ (t + 1) k) K
      intro σ k
      have hh := extendedExpectation_mono (D.path σ (t + 1) k) hu'
      simpa only [signedPathValue, extendedExpectation_const] using hh
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [signedPathValue_tower D hu K hb]
    exact le_iSup_of_le σ (extendedExpectation_mono _ fun k =>
      le_iSup (fun π => signedPathValue D u π (t + 1) k) σ)
  · apply iSup_le
    intro π
    rw [hs π]
    apply iSup_le
    intro c
    obtain ⟨σ, hσ⟩ := kernelPasting_values D hp hu K hb π t h c
    rw [← hσ]
    exact le_iSup (fun π => signedPathValue D u π t h) σ

/-- **Proposition A6.4**: an optimal signed strategy is unimprovable when pasting is feasible. -/
theorem signed_optimal_unimprovable (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    {σ : P} (hσ : ∀ t h, signedPathValue D u σ t h = signedOptimalValue D u t h) :
    SignedUnimprovable D u σ := by
  let : Nonempty P := ⟨σ⟩
  have he t : signedPathValue D u σ t = signedOptimalValue D u t := funext (hσ t)
  apply (signedUnimprovable_iff_maximum D hu K hb σ).mpr
  intro t h
  rw [he, he, bellman_signed D hp hu K hb]

end Kreps.DynamicChoice
