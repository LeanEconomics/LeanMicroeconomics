/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ControlledStrategies
import DynamicChoice.FullProbabilityRestriction

/-!
# Finite actions and existence of an optimal strategy

Kreps I, Proposition A6.7, pp. 500–501. Every history's finite feasible action set
has a maximizer of the optimal continuation value. These choices form one feasible
contingent strategy. Bellman's equation makes it conserving, and upper convergence
makes it optimal. Neither the history space nor the strategy space is assumed finite.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder MeasurableEquiv Filter
open scoped NNReal Topology

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)]

/-- Append the next observation drawn from a proposed law to the current partial history. -/
noncomputable def extendHistoryLaw (t : ℕ) (h : PartialHistory X t)
    (μ : Measure (X (t + 1))) : Measure (PartialHistory X (t + 1)) :=
  ((Measure.dirac h).prod (μ.map (piSingleton t))).map (_root_.IicProdIoc t (t + 1))

/-- The controlled next-history law is exactly extension by the chosen current law. -/
theorem controlled_next_eq_extend
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) (h : PartialHistory X t) :
    (controlledProblem F).next σ t h = extendHistoryLaw t h (σ t h).val := by
  change Kernel.partialTraj (strategyKernel F σ) t (t + 1) h = _
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (piSingleton t).measurable]
  rfl

/-- A finite nonempty set of admissible probability laws attains any extended-real criterion. -/
theorem finite_admissible_law_maximum {Y : Type*} [MeasurableSpace Y]
    (F : Set (Measure Y)) (hfin : F.Finite) (hne : ∃ μ ∈ F, IsProbabilityMeasure μ)
    (v : Measure Y → EReal) :
    ∃ μ, IsProbabilityMeasure μ ∧ μ ∈ F ∧
      ∀ ν, IsProbabilityMeasure ν → ν ∈ F → v ν ≤ v μ := by
  classical
  have hs : Set.Finite {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ∈ F} :=
    hfin.subset fun _ h => h.2
  have hn : hs.toFinset.Nonempty := by
    obtain ⟨μ, hm, hp⟩ := hne
    exact ⟨μ, hs.mem_toFinset.mpr ⟨hp, hm⟩⟩
  obtain ⟨μ, hm, hv⟩ := Finset.exists_max_image hs.toFinset v hn
  have hp := hs.mem_toFinset.mp hm
  exact ⟨μ, hp.1, hp.2, fun ν hν hν' => hv ν (hs.mem_toFinset.mpr ⟨hν, hν'⟩)⟩

/-- Pointwise finite action maximizers assemble into a conserving feasible strategy. -/
theorem controlled_exists_conserving_of_bellman
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (u : (∀ n, X n) → EReal)
    (hBell : ∀ t h, signedOptimalValue (controlledProblem F) u t h =
      ⨆ π, extendedExpectation ((controlledProblem F).next π t h)
        (signedOptimalValue (controlledProblem F) u (t + 1))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ := by
  classical
  choose a hp ha hm using fun t h => finite_admissible_law_maximum (F t h)
    (hfin t h) (hF t h) (fun μ => extendedExpectation (extendHistoryLaw t h μ)
      (signedOptimalValue (controlledProblem F) u (t + 1)))
  let σ : HistoryStrategy F := fun t h => ⟨a t h, hp t h, ha t h⟩
  refine ⟨σ, ?_⟩
  intro t h
  rw [hBell]
  apply le_antisymm
  · apply iSup_le
    intro π
    rw [controlled_next_eq_extend, controlled_next_eq_extend]
    exact hm t h (π t h).val (π t h).property.1 (π t h).property.2
  · exact le_iSup (fun π => extendedExpectation ((controlledProblem F).next π t h)
      (signedOptimalValue (controlledProblem F) u (t + 1))) σ

/-- Primitive feasible laws and a one-sided utility bound yield a conserving strategy. -/
theorem controlled_exists_conserving
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ :=
  controlled_exists_conserving_of_bellman F hF hfin u (controlled_bellman F hF hu K hb)

/-- A common probability-one bound suffices for finite-action conservation existence. -/
theorem controlled_exists_conserving_on_full_set
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (S : Set (∀ n, X n)) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂(controlledProblem F).path σ t h, ω ∈ S)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω) ∨
      (∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))) :
    ∃ σ : HistoryStrategy F, SignedConserving (controlledProblem F) u σ := by
  let : Nonempty (HistoryStrategy F) := historyStrategy_nonempty F hF
  exact controlled_exists_conserving_of_bellman F hF hfin u
    (bellman_signed_on_full_set (controlledProblem F) (controlledProblem_pasting F)
      S hS hfull hu K hb)

/-- **Proposition A6.7**: finite actions and upper convergence ensure an everywhere-optimal plan. -/
theorem controlled_exists_optimal_upper
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω, Tendsto (fun n => upperHistoryEnvelope (controlledProblem F).record u n ω)
      atTop (𝓝 (u ω))) :
    ∃ σ : HistoryStrategy F, ∀ t h,
      signedPathValue (controlledProblem F) u σ t h =
        signedOptimalValue (controlledProblem F) u t h := by
  obtain ⟨σ, hσ⟩ := controlled_exists_conserving F hF hfin hu K (Or.inr hb)
  exact ⟨σ, conserving_optimal_upper_convergent (controlledProblem F)
    (trajectoryProblem_perfect_recall (strategyKernel F)) hu K hb ht hσ⟩

/-- A6.7 finite-action optimal existence on the book's common full-probability domain. -/
theorem controlled_exists_optimal_on_full_set
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    (hfin : ∀ t h, (F t h).Finite)
    (S : Set (∀ n, X n)) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂(controlledProblem F).path σ t h, ω ∈ S)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω : S, Tendsto (fun n => upperHistoryEnvelope
      (restrictPathProblem (controlledProblem F) S hS hfull).record
        (fun η => u η.val) n ω) atTop (𝓝 (u ω.val))) :
    ∃ σ : HistoryStrategy F, ∀ t h,
      signedPathValue (controlledProblem F) u σ t h =
        signedOptimalValue (controlledProblem F) u t h := by
  obtain ⟨σ, hσ⟩ := controlled_exists_conserving_on_full_set F hF hfin S hS hfull
    hu K (Or.inr hb)
  exact ⟨σ, conserving_optimal_on_full_set (controlledProblem F)
    (trajectoryProblem_perfect_recall (strategyKernel F)) S hS hfull hu K hb ht hσ⟩

end Kreps.DynamicChoice
