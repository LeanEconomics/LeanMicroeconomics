/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProfitEnvelope

/-!
# Continuity of projected supply

Kreps, Problem 9.4, p. 230. The primitive recession and closedness assumptions
give continuity of a uniquely determined quantity, without unique full production plans.
The argument extends the existing Chapter 9 selection theorem to continuous observables.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Any continuous observable of optimal plans has continuous local selections at a singleton
image. -/
theorem continuousAt_projected_supply {P W : Type*} [TopologicalSpace P]
    [TopologicalSpace W] {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {π : P → Fin k → ℝ} {t : P} (hπ : ContinuousAt π t)
    (hfin : ∀ᶠ p in 𝓝 (π t), BddAbove ((fun z => p ⬝ᵥ z) '' Z))
    (g : (Fin k → ℝ) → W) (hg : Continuous g) (q : P → W)
    (hs : g '' supply Z (π t) = {q t})
    (hq : ∀ᶠ r in 𝓝 t, q r ∈ g '' supply Z (π r)) : ContinuousAt q t := by
  rw [continuousAt_def]
  intro U hU
  obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.mp hU
  have hu := supply_upperHemicontinuousAt hcl hne hfin
  have hsub : supply Z (π t) ⊆ g ⁻¹' V := by
    intro z hz
    have he : g z = q t := Set.mem_singleton_iff.mp (hs ▸ ⟨z, hz, rfl⟩)
    simpa only [Set.mem_preimage, he] using htV
  have hv := hu.forall_isOpen (g ⁻¹' V) (hVo.preimage hg) hsub
  filter_upwards [hπ.tendsto.eventually hv, hq] with r hr hqr
  obtain ⟨z, hz, he⟩ := hqr
  change q r ∈ U
  rw [← he]
  exact hVU (hr hz)

/-- Problem 9.4: a uniquely determined coordinate of supply varies continuously on its price
interval. -/
theorem problem_9_4 {k : ℕ} {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) (hrec : RecessionProperty Z) (p : Fin k → ℝ)
    (i : Fin k) (hp : ∀ j, j ≠ i → 0 < p j) {a b : ℝ}
    (hpos : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ)) (q : ℝ → ℝ)
    (hs : ∀ t ∈ Set.Ioo a b,
      (fun z : Fin k → ℝ => z i) '' supply Z (Function.update p i t) = {q t}) :
    ContinuousOn q (Set.Ioo a b) := by
  intro t ht
  have htpos : StrictlyPositive (Function.update p i t) := by
    intro j
    by_cases hji : j = i
    · subst j; simpa using hpos ht
    · simpa only [Function.update_of_ne hji] using hp j hji
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_projected_supply hcl hne
    (π := fun t => Function.update p i t) (by fun_prop)
    (finitePositiveProfit_eventually (finitePositiveProfit_of_recession hrec) htpos)
    (fun z => z i) (continuous_apply i) q (hs t ht)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [hs r hr]
  rfl

end Kreps.CompetitiveFirms
