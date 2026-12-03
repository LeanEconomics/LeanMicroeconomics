/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CostDuality
import CompetitiveFirms.ProfitEnvelope

/-!
# Continuity and derivatives of input costs

Kreps, Proposition 9.24g,j, pp. 225–226. Positive prices and nonnegative inputs
supply the needed local compactness. No convexity assumption enters the envelope result.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Proposition 9.24g: nonempty optimal input sets, a closed graph and continuous cost. -/
theorem proposition_9_24_g {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) :
    (∀ p : posPrices k, (supportArgmin V p.val).Nonempty) ∧
      SequentialUpper (fun p : posPrices k => supportArgmin V p.val) ∧
      Continuous (fun p : posPrices k => supportFn V p.val) := by
  refine ⟨fun p => proposition_9_24_b hcl hV hne p.property, ?_, ?_⟩
  · intro p x p₀ x₀ hp hx hm
    have hmem : x₀ ∈ V := hcl.mem_of_tendsto hx (Eventually.of_forall fun n => (hm n).1)
    refine ⟨hmem, fun y hy => ?_⟩
    have hpv := continuous_subtype_val.continuousAt.tendsto.comp hp
    have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds hx))
      (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun n => (hm n).2 y hy)
  · have hc : ConcaveOn ℝ (posPrices k) (supportFn V) :=
      (vcost_concaveOn hV hne).subset (fun _ hp i => (hp i).le)
        (exp_convex_strictlyPositive k)
    exact (hc.continuousOn (relations_isOpen_strictlyPositive k)).domRestrict

/-- Proposition 9.24j, converse: differentiability determines the unique minimizing input. -/
theorem proposition_9_24_j_converse {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (hd : DifferentiableAt ℝ (supportFn V) p) :
    ∃ x, supportArgmin V p = {x} ∧ fderiv ℝ (supportFn V) p = dualityDotCLM x := by
  have hb : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' V) := by
    filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
    exact bddBelow_of_subset_nonneg hV (fun i => (hq i).le)
  obtain ⟨x, hx, hu, hg⟩ := duality_unique_of_differentiable hcl hne ⟨hb, hd⟩
  exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hu⟩, hg⟩

/-- The pointwise equivalence also yields the equivalence on any open positive-price region. -/
theorem proposition_9_24_j_iff {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) :
    DifferentiableAt ℝ (supportFn V) p ↔ ∃ x, supportArgmin V p = {x} := by
  constructor
  · intro hd
    obtain ⟨x, hx, _⟩ := proposition_9_24_j_converse hcl hV hne hp hd
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact (proposition_9_24_j hcl hV hp hx).differentiableAt

/-- The neighborhood formulation in the printed Proposition 9.24j. -/
theorem proposition_9_24_j_neighborhood {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) (hne : V.Nonempty) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) :
    (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (supportFn V) q) ↔
      ∀ᶠ q in 𝓝 p, ∃ x, supportArgmin V q = {x} := by
  apply Filter.eventually_congr
  filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
  exact proposition_9_24_j_iff hcl hV hne hq

/-- Factor demand has a symmetric negative semidefinite derivative, with the cost Hessian. -/
theorem proposition_9_24_j_symmetry {V : Set (Fin k → ℝ)} (hcl : IsClosed V)
    (hV : NonnegativeInputs V) {s : (Fin k → ℝ) → (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : StrictlyPositive p) (hs : ∀ᶠ q in 𝓝 p, supportArgmin V q = {s q})
    {D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)} (hD : HasFDerivAt s D p) :
    hessianMatrix (supportFn V) p = jacobian D ∧
      (∀ i j, jacobian D i j = jacobian D j i) ∧ NegSemidef (jacobian D) ∧ D p = 0 :=
  vdemand_derivative hcl hV hp hs hD

end Kreps.CompetitiveFirms
