/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.CostSupport

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Shephard.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Differentiability and Hicksian demand

Kreps I, Propositions 10.5–10.6, pp. 239–240. Strict positivity of prices gives a
neighborhood where expenditure is finite. Differentiability identifies the unique
minimizer. Conversely, a unique minimizer gives differentiability even when the
utility's upper contour set is nonconvex.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {k : ℕ}

/-- Strictly positive prices remain positive in a neighborhood. -/
theorem eventually_positive_prices {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, StrictlyPositive q := by
  unfold StrictlyPositive
  rw [eventually_all]
  intro i
  exact (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (hp i))

/-- **Proposition 10.5:** differentiability identifies the unique minimizing bundle. -/
theorem proposition_10_5 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : AdmissibleTarget u v)
    (hd : DifferentiableAt ℝ (fun q => ExpenditureFunction u q v) p) :
    ∃ x, x ∈ HicksianDemand u p v ∧ (∀ y ∈ HicksianDemand u p v, y = x) ∧
      fderiv ℝ (fun q => ExpenditureFunction u q v) p = dualityDotCLM x := by
  obtain ⟨z, hz, hvz⟩ := hv.2
  apply duality_unique_of_differentiable (isClosed_empConstraintSet hu v) ⟨z, hz, hvz.le⟩
  refine ⟨?_, hd⟩
  filter_upwards [eventually_positive_prices hp] with q hq
  exact exp_bddBelow hq v

/-- **Proposition 10.6:** a unique Hicksian bundle is the expenditure gradient. -/
theorem proposition_10_6 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ} (hx : HicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => ExpenditureFunction u q v) (dualityDotCLM x) p :=
  vcost_shephard (isClosed_empConstraintSet hu v) (fun _ hz => hz.1) hp hx

end Kreps.ClassicDemandTheory.Expenditure
