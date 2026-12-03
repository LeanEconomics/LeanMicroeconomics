/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Polynomial zero sets under independent real draws

Kreps I, Problem 16.8, pp. 433–434. The book permits assuming generic rank;
this module proves its probability foundation. A nonzero polynomial is nonzero
almost surely under a finite product of sigma-finite real laws with null singletons.
Induction uses finite univariate roots, a nonzero coefficient polynomial, Fubini,
and the measure-preserving split of a finite product. Reindexing handles arbitrary
finite labels. Coordinate scaling supplies the real-dividend specialization.
No density, genericity, rank conclusion or additional axiom is assumed.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

/-- A nonzero real polynomial vanishes only on a null set for any measure with null singletons. -/
theorem polynomial_ae_ne_zero (μ : Measure ℝ) [NullSingletonClass μ]
    (p : Polynomial ℝ) (hp : p ≠ 0) : ∀ᵐ x ∂μ, p.eval x ≠ 0 := by
  exact (Polynomial.finite_setOfPred_isRoot hp).countable.ae_notMem μ

/-- Induction in the number of variables proves almost-sure nonvanishing under independent
sigma-finite laws with null singletons. -/
theorem mvPolynomial_fin_ae_ne_zero (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x hx
    have he : p = MvPolynomial.C ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)) p) := by
      exact ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply p).symm
    apply hp
    rw [he] at hx ⊢
    simpa using hx
  | succ n ih =>
    obtain ⟨j, hj⟩ := MvPolynomial.nonempty_support_finSuccEquiv hp
    have hc : ((MvPolynomial.finSuccEquiv ℝ n) p).coeff j ≠ 0 :=
      Polynomial.mem_support_iff.mp hj
    have hrest := ih (fun i => μ i.succ) _ hc
    have hiter : ∀ᵐ y ∂Measure.pi (fun i : Fin n => μ i.succ),
        ∀ᵐ z ∂μ 0, MvPolynomial.eval (Fin.cons z y) p ≠ 0 := by
      filter_upwards [hrest] with y hy
      have hmap : Polynomial.map (MvPolynomial.eval y)
          ((MvPolynomial.finSuccEquiv ℝ n) p) ≠ 0 := by
        intro hz
        apply hy
        have := congrArg (fun q : Polynomial ℝ => q.coeff j) hz
        simpa using this
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using
        polynomial_ae_ne_zero (μ 0) _ hmap
    have hm : MeasurableSet {w : ℝ × (Fin n → ℝ) |
        MvPolynomial.eval (Fin.cons w.1 w.2) p ≠ 0} := by
      apply MeasurableSet.compl
      apply measurableSet_eq_fun _ measurable_const
      apply p.continuous_eval.measurable.comp
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hprod := (ae_prod_iff_ae_ae hm).mpr ((ae_ae_comm hm).mpr hiter)
    have hpres := measurePreserving_piFinSuccAbove μ 0
    have hback := hpres.quasiMeasurePreserving.ae hprod
    simpa [MeasurableEquiv.piFinSuccAbove] using hback

/-- The polynomial null-set theorem for an arbitrary finite coordinate type, via measure-
preserving reindexing. -/
theorem mvPolynomial_ae_ne_zero {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  have hr : MvPolynomial.rename e p ≠ 0 := by
    exact fun h => hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa using h))
  have h := mvPolynomial_fin_ae_ne_zero _ (fun j => μ (e.symm j)) _ hr
  have ht := (measurePreserving_piCongrLeft μ e.symm).symm.quasiMeasurePreserving.ae h
  simpa [MvPolynomial.eval_rename, Function.comp_def, MeasurableEquiv.piCongrLeft] using ht

/-- Independent nonzero coordinate scaling preserves every property valid for all finite laws
with null singletons; neither identical laws nor densities are required. -/
theorem scaled_draws_ae {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) {P : (ι → ℝ) → Prop}
    (hP : ∀ ν : ι → Measure ℝ, (∀ i, IsFiniteMeasure (ν i)) →
      (∀ i, NullSingletonClass (ν i)) → ∀ᵐ d ∂Measure.pi ν, P d) :
    ∀ᵐ d ∂Measure.pi μ, P (fun i => a i * d i) := by
  let ν := fun i => (μ i).map (fun z => a i * z)
  have hfinite (i : ι) : IsFiniteMeasure (ν i) := Measure.isFiniteMeasure_map _ _
  have hnull (i : ι) : NullSingletonClass (ν i) := by
    constructor
    intro z
    rw [show ν i = (μ i).map (fun x => a i * x) from rfl,
      Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    apply measure_mono_null (t := {z / a i}) _ (measure_singleton _)
    intro x hx
    change x = z / a i
    change a i * x = z at hx
    exact (eq_div_iff (ha i)).mpr (by simpa only [mul_comm] using hx)
  have h := hP ν hfinite hnull
  rw [← pi_map_pi (fun i => (show Measurable (fun z : ℝ => a i * z) by
    fun_prop).aemeasurable)] at h
  exact ae_of_ae_map (measurable_pi_iff.mpr
    (fun i => measurable_const.mul (measurable_pi_apply i))).aemeasurable h

end Kreps.TimeAndUncertainty
