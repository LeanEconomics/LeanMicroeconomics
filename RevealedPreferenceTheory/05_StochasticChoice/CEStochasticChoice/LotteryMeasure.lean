/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.LotteryBasics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Choice probabilities as Borel measures

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). `P_A` is a Borel
probability measure on the space `X` of lotteries with `P_A(A) = 1`, and mixture continuity is
continuity of `λ ↦ P_{λA + (1 - λ)A'}` on `[0, 1]` for the topology of weak convergence. This module
proves that the definition of `MixtureContinuous` through expected values says exactly this.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The space of lotteries is compact. -/
theorem compactSpace_lottery (Y : Type*) [Fintype Y] : CompactSpace (Lottery Y) := by
  have h1 : IsClosed {x : Y → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    have h2 : IsClosed {x : Y → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h3 : IsClosed {x : Y → ℝ | ∑ i, x i = 1} := isClosed_eq (by fun_prop) continuous_const
    exact h2.inter h3
  have h4 : IsCompact (Set.Icc (0 : Y → ℝ) 1) := isCompact_Icc
  refine isCompact_iff_compactSpace.1 (h4.of_isClosed_subset h1 fun x hx => ⟨hx.1, fun i => ?_⟩)
  have := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  rwa [hx.2] at this

/-- The Borel measure `P_A` on the space of lotteries (Chambers-Echenique, p. 109). -/
noncomputable def choiceMeasure (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y)) :
    MeasureTheory.Measure (Lottery Y) :=
  ∑ x ∈ A, ENNReal.ofReal (C.P A x) • MeasureTheory.Measure.dirac x

theorem choiceMeasure_apply (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y))
    {S : Set (Lottery Y)} (hS : MeasurableSet S) :
    choiceMeasure C A S = ∑ x ∈ A, ENNReal.ofReal (C.P A x) * S.indicator 1 x := by
  simp only [choiceMeasure, MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' _ hS, smul_eq_mul]

/-- `P_A` is a Borel probability measure on `X` with `P_A(A) = 1`, and it gives the point `x` the
probability `P_A(x)` (p. 109). -/
theorem claim_7_3_borel_measure (C : ChoiceProbabilities (Lottery Y)) {A : Finset (Lottery Y)}
    (hA : A.Nonempty) : MeasureTheory.IsProbabilityMeasure (choiceMeasure C A) ∧
      choiceMeasure C A (A : Set (Lottery Y)) = 1 ∧
      ∀ x, choiceMeasure C A {x} = ENNReal.ofReal (C.P A x) := by
  classical
  have h1 : ∑ x ∈ A, ENNReal.ofReal (C.P A x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => C.nonneg A x, C.sum_eq_one A hA,
      ENNReal.ofReal_one]
  refine ⟨⟨?_⟩, ?_, fun x => ?_⟩
  · rw [choiceMeasure_apply C A MeasurableSet.univ]
    simpa using h1
  · rw [choiceMeasure_apply C A A.measurableSet, ← h1]
    exact Finset.sum_congr rfl fun x hx => by
      rw [Set.indicator_of_mem (Finset.mem_coe.2 hx), Pi.one_apply, mul_one]
  · rw [choiceMeasure_apply C A (measurableSet_singleton x)]
    by_cases hx : x ∈ A
    · rw [Finset.sum_eq_single_of_mem x hx fun y _ hne => by
        rw [Set.indicator_of_notMem (by simpa using hne), mul_zero]]
      simp
    · rw [C.eq_zero A x hx, ENNReal.ofReal_zero]
      exact Finset.sum_eq_zero fun y hy => by
        rw [Set.indicator_of_notMem (fun h => hx (by rwa [← Set.mem_singleton_iff.1 h])), mul_zero]

/-- The integral against `P_A` is the expected value. -/
theorem integral_choiceMeasure (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y))
    {f : Lottery Y → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(choiceMeasure C A) = expect C A f := by
  have hi : ∀ x ∈ A, MeasureTheory.Integrable f
      (ENNReal.ofReal (C.P A x) • MeasureTheory.Measure.dirac x) := fun x _ =>
    (MeasureTheory.integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  rw [choiceMeasure, MeasureTheory.integral_finsetSum_measure hi, expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (C.nonneg A x), smul_eq_mul]

/-- `P_A` as an element of the space of probability measures with the weak topology. -/
noncomputable def choiceProb (C : ChoiceProbabilities (Lottery Y)) {A : Finset (Lottery Y)}
    (hA : A.Nonempty) : MeasureTheory.ProbabilityMeasure (Lottery Y) :=
  ⟨choiceMeasure C A, (claim_7_3_borel_measure C hA).1⟩

/-- **Mixture continuity is weak continuity** (p. 110): `MixtureContinuous` says that
`λ ↦ P_{λA + (1 - λ)B}` is continuous from `[0, 1]` to the Borel probability measures on the space
of lotteries, with the topology of weak convergence. -/
theorem claim_7_3_mixtureContinuous_iff (C : ChoiceProbabilities (Lottery Y)) :
    MixtureContinuous C ↔ ∀ A B : Finset (Lottery Y), ∀ (hA : A.Nonempty) (hB : B.Nonempty),
      Continuous fun t : unitInterval => choiceProb C (mixSet_nonempty t hA hB) := by
  have := compactSpace_lottery Y
  have key : ∀ (A B : Finset (Lottery Y)) (hA : A.Nonempty) (hB : B.Nonempty)
      (f : BoundedContinuousFunction (Lottery Y) ℝ) (t : unitInterval),
      ∫ x, f x ∂(choiceProb C (mixSet_nonempty t hA hB) : MeasureTheory.Measure (Lottery Y)) =
        expect C (mixSet t A B) f := fun A B hA hB f t =>
    integral_choiceMeasure C _ f.continuous
  refine forall₂_congr fun A B => ⟨fun h hA hB => ?_, fun h hA hB f hf => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    refine MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h2 := (h hA hB f f.continuous).tendsto t
    rw [← key A B hA hB f t] at h2
    exact h2.congr fun s => (key A B hA hB f s).symm
  · rw [continuous_iff_continuousAt]
    intro t
    have h1 := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      ((h hA hB).tendsto t) (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
    have h2 := h1.congr fun s => key A B hA hB (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩) s
    have h3 := key A B hA hB (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩) t
    rw [h3] at h2
    exact h2

end CE.StochasticChoice
