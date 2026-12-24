/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous distributions on `[0, ω]`

The distributions of Krishna, *Auction Theory*, Appendix A, pp. 269-270: a density on `[0, ω]`,
with `ω = ∞` allowed, that is continuous and positive on the interior of the support. The book
also takes the density to be continuous at the endpoints. That is not required here, because the
book's own examples include `F(x) = x ^ a` with `0 < a < 1`.
-/

open MeasureTheory

namespace Krishna.Foundations

/-- Krishna, Appendix A, p. 269: a distribution with density `f` and support `[0, ω]`, where
`ω = ⊤` is allowed. The density is continuous and positive on the interior of the support and
vanishes outside the closed support. -/
structure ValueDist where
  ω : EReal
  f : ℝ → ℝ
  ω_pos : 0 < ω
  f_nonneg : ∀ x, 0 ≤ f x
  f_pos : ∀ x : ℝ, 0 < x → (x : EReal) < ω → 0 < f x
  f_zero : ∀ x : ℝ, x < 0 ∨ ω < (x : EReal) → f x = 0
  f_cont : ContinuousOn f {x : ℝ | 0 < x ∧ (x : EReal) < ω}
  f_int : Integrable f
  f_one : ∫ x, f x = 1

/-- Krishna, p. 269: the law of a random variable with distribution `D`. -/
noncomputable def ValueDist.law (D : ValueDist) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (D.f x)

/-- Krishna, (A.1), p. 269: the cumulative distribution function. -/
noncomputable def ValueDist.F (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, D.f t

/-- The law of a value distribution is a probability measure. -/
theorem ValueDist.isProbabilityMeasure_law (D : ValueDist) : IsProbabilityMeasure D.law := by
  refine ⟨?_⟩
  rw [ValueDist.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal D.f_int (Filter.Eventually.of_forall D.f_nonneg),
    D.f_one, ENNReal.ofReal_one]

end Krishna.Foundations
