/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedBellman
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Restriction to a common full-probability history set

Kreps I, Appendix 6, pp. 492–494. The uniform utility bound may hold on a common
measurable set having probability one under every conditional strategy law. Restricting
the path space to this set preserves the laws, values, pasting and verification conditions.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- Restriction of a kernel's output commutes with preceding stochastic transitions. -/
theorem kernel_comapRight_comp {A B C S : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace S] (κ : Kernel A B) (η : Kernel B C)
    {f : S → C} (hf : MeasurableEmbedding f) :
    (η.comapRight hf) ∘ₖ κ = (η ∘ₖ κ).comapRight hf := by
  ext a s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comapRight_apply' _ _ _ hs,
    Kernel.comp_apply' _ _ _ (hf.measurableSet_image.mpr hs)]
  exact lintegral_congr fun b => Kernel.comapRight_apply' η hf b hs

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]

/-- Restrict every conditional strategy law to the same almost-sure set of histories. -/
noncomputable def restrictPathProblem (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    SignedPathProblem S H P where
  path := fun σ t => (D.path σ t).comapRight (MeasurableEmbedding.subtype_coe hS)
  next := D.next
  path_probability := fun σ t => Kernel.IsMarkovKernel.comapRight _ _ fun h => by
    simpa only [Subtype.range_coe] using (mem_ae_iff_prob_eq_one hS).mp (hfull σ t h)
  next_probability := D.next_probability
  history := fun t ω => D.history t ω.val
  history_measurable := fun t => (D.history_measurable t).comp measurable_subtype_coe
  support := fun σ t h => (ae_restrict_iff_subtype hS).mp (ae_restrict_of_ae (D.support σ t h))
  tower := fun σ t => by rw [kernel_comapRight_comp, D.tower]

/-- Restriction preserves conditional strategy values without an extra integrability demand. -/
theorem restricted_path_value (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) (t : ℕ) (h : H t) :
    signedPathValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ t h =
      signedPathValue D u σ t h := by
  change ((∫⁻ ω : S, (u ω.val).toENNReal ∂(D.path σ t h).comap Subtype.val) : EReal) -
      ((∫⁻ ω : S, (-u ω.val).toENNReal ∂(D.path σ t h).comap Subtype.val) : EReal) = _
  rw [lintegral_subtype_comap hS (fun ω => (u ω).toENNReal),
    lintegral_subtype_comap hS (fun ω => (-u ω).toENNReal),
    Measure.restrict_eq_self_of_ae_mem (hfull σ t h)]
  rfl

/-- Optimal conditional values are unchanged when impossible histories are discarded. -/
theorem restricted_optimal_value (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (t : ℕ) (h : H t) :
    signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) t h =
      signedOptimalValue D u t h := by
  simp only [signedOptimalValue, restricted_path_value]

/-- Conservation is invariant under restriction to the common full-probability set. -/
theorem restricted_conserving_iff (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) :
    SignedConserving (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ ↔
      SignedConserving D u σ := by
  have he t : signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) t =
      signedOptimalValue D u t := funext (restricted_optimal_value D S hS hfull u t)
  simp only [SignedConserving, he]
  rfl

/-- One-period unimprovability is invariant under the same restriction. -/
theorem restricted_unimprovable_iff (D : SignedPathProblem Ω H P) (S : Set Ω)
    (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    (u : Ω → EReal) (σ : P) :
    SignedUnimprovable (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ ↔
      SignedUnimprovable D u σ := by
  have he t : signedPathValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) σ t =
      signedPathValue D u σ t := funext (restricted_path_value D S hS hfull u σ t)
  simp only [SignedUnimprovable, he]
  rfl

variable [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Feasible contingent pasting survives restriction to the almost-sure history domain. -/
theorem restricted_kernelPasting (D : SignedPathProblem Ω H P) (hp : KernelPasting D)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    KernelPasting (restrictPathProblem D S hS hfull) := by
  intro π t c
  obtain ⟨σ, hσ⟩ := hp π t c
  refine ⟨σ, ?_⟩
  change (D.path σ t).comapRight (MeasurableEmbedding.subtype_coe hS) = _
  rw [hσ, ← kernel_comapRight_comp]
  congr 1

/-- Bellman remains valid when the one-sided bound holds only on a common almost-sure set. -/
theorem bellman_signed_on_full_set [Nonempty P] (D : SignedPathProblem Ω H P)
    (hp : KernelPasting D) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : H t) :
    signedOptimalValue D u t h =
      ⨆ π, extendedExpectation (D.next π t h) (signedOptimalValue D u (t + 1)) := by
  have he s : signedOptimalValue (restrictPathProblem D S hS hfull) (fun ω => u ω.val) s =
      signedOptimalValue D u s := funext (restricted_optimal_value D S hS hfull u s)
  have hbound : (∀ ω : S, -((K : ℝ) : EReal) ≤ u ω.val) ∨
      (∀ ω : S, u ω.val ≤ ((K : ℝ) : EReal)) := by
    rcases hb with hl | hu'
    · exact Or.inl fun ω => hl ω.val ω.property
    · exact Or.inr fun ω => hu' ω.val ω.property
  have hBell := bellman_signed (restrictPathProblem D S hS hfull)
    (restricted_kernelPasting D hp S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K hbound t h
  rw [he, he] at hBell
  exact hBell

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Removing universally null histories preserves perfect recall. -/
theorem restricted_history_refines (D : SignedPathProblem Ω H P) (hh : HistoryRefines D.record)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S) :
    HistoryRefines (restrictPathProblem D S hS hfull).record := by
  intro s t hst ω η he
  exact hh s t hst ω.val η.val he

/-- A6.7 upper verification with bounds and convergence on the common almost-sure domain. -/
theorem conserving_optimal_on_full_set (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, u ω ≤ ((K : ℝ) : EReal))
    (ht : ∀ ω : S, Tendsto (fun n => upperHistoryEnvelope
      (restrictPathProblem D S hS hfull).record (fun η => u η.val) n ω) atTop (𝓝 (u ω.val)))
    {σ : P} (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have ho := conserving_optimal_upper_convergent (restrictPathProblem D S hS hfull)
    (restricted_history_refines D hh S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K (fun ω => hb ω.val ω.property) ht
    ((restricted_conserving_iff D S hS hfull u σ).mpr hσ) t h
  simpa only [restricted_path_value, restricted_optimal_value] using ho

/-- A6.7 lower verification with the same full-probability qualification. -/
theorem unimprovable_optimal_on_full_set (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) (S : Set Ω) (hS : MeasurableSet S)
    (hfull : ∀ σ t h, ∀ᵐ ω ∂D.path σ t h, ω ∈ S)
    {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω ∈ S, -((K : ℝ) : EReal) ≤ u ω)
    (ht : ∀ ω : S, Tendsto (fun n => lowerHistoryEnvelope
      (restrictPathProblem D S hS hfull).record (fun η => u η.val) n ω) atTop (𝓝 (u ω.val)))
    {σ : P} (hσ : SignedUnimprovable D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have ho := unimprovable_optimal_lower_convergent (restrictPathProblem D S hS hfull)
    (restricted_history_refines D hh S hS hfull) (u := fun ω => u ω.val)
    (hu.comp measurable_subtype_coe) K (fun ω => hb ω.val ω.property) ht
    ((restricted_unimprovable_iff D S hS hfull u σ).mpr hσ) t h
  simpa only [restricted_path_value, restricted_optimal_value] using ho

end Kreps.DynamicChoice
