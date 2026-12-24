/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One player's signal and the others' signals

Tools for independent draws `(X_i)_{i ∈ ι}`, used throughout Krishna, *Auction Theory*:

* `measurePreserving_own_others`: the pair (own signal, others' signals) has the product law, so
  expectations are iterated integrals, first over the others' signals (`integral_own_others`,
  `lintegral_own_others`);
* `ae_ne_of_ne`: ties between independent draws without atoms have probability zero.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- For independent signals, player `i`'s signal and the vector of the others' signals are
independent, with their original laws. -/
theorem measurePreserving_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι) :
    MeasurePreserving (fun x : ∀ j, X j => (x i, fun j : {j // j ≠ i} => x j)) (Measure.pi μ)
      ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd X fun j => j = i)
      (Measure.pi μ) ((Measure.pi fun j : {j // j = i} => μ j).prod
        (Measure.pi fun j : {j // ¬ j = i} => μ j)) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i)
  have h2 := measurePreserving_piUnique (ι := {j // j = i}) (fun j => μ j)
  exact (h2.prod (MeasurePreserving.id (Measure.pi fun j : {j // ¬ j = i} => μ j))).comp h1

/-- Expectations of nonnegative functions of independent signals, integrating first over the
others' signals. -/
theorem lintegral_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {h : X i × (∀ j : {j // j ≠ i}, X j) → ENNReal} (hh : Measurable h) :
    ∫⁻ x, h (x i, fun j : {j // j ≠ i} => x j) ∂(Measure.pi μ) =
      ∫⁻ t, ∫⁻ y, h (t, y) ∂(Measure.pi fun j : {j // j ≠ i} => μ j) ∂(μ i) := by
  rw [(measurePreserving_own_others μ i).lintegral_comp hh, lintegral_prod _ hh.aemeasurable]

/-- Expectations of functions of independent signals, integrating first over the others'
signals. -/
theorem integral_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {h : X i × (∀ j : {j // j ≠ i}, X j) → ℝ}
    (hh : Integrable h ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))) :
    ∫ x, h (x i, fun j : {j // j ≠ i} => x j) ∂(Measure.pi μ) =
      ∫ t, ∫ y, h (t, y) ∂(Measure.pi fun j : {j // j ≠ i} => μ j) ∂(μ i) := by
  have hp := measurePreserving_own_others μ i
  rw [← integral_prod _ hh, ← hp.map_eq, integral_map hp.measurable.aemeasurable]
  rw [hp.map_eq]
  exact hh.aestronglyMeasurable

omit [DecidableEq ι] in
/-- Independent real draws from laws without atoms are almost surely different. -/
theorem ae_ne_of_ne (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] {i j : ι} (hij : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi μ), x i ≠ x j := by
  classical
  have hp := measurePreserving_own_others μ i
  have hs : MeasurableSet {p : ℝ × ({j // j ≠ i} → ℝ) | p.1 = p.2 ⟨j, hij.symm⟩} :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply _).comp measurable_snd)
  have h0 : ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))
      {p : ℝ × ({j // j ≠ i} → ℝ) | p.1 = p.2 ⟨j, hij.symm⟩} = 0 := by
    rw [Measure.measure_prod_null hs]
    refine Filter.Eventually.of_forall fun t => ?_
    have := Measure.pi_hyperplane (fun j : {j // j ≠ i} => μ j) ⟨j, hij.symm⟩ t
    simpa [Set.preimage, eq_comm] using this
  rw [← hp.measure_preimage hs.nullMeasurableSet] at h0
  rw [ae_iff]
  simpa using h0

end Krishna.Foundations
