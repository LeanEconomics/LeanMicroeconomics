/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.Exchangeable
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Mixtures of i.i.d. sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65): a parameter is drawn
from a distribution `μ`, and given the parameter the variables are independent and identically
distributed. The parameter here is an arbitrary index (footnote 33 on p. 65): a point of a
measurable space `Θ`, with a Markov kernel `κ` giving the common law of the variables.

* `iidKernel κ`: the law of the i.i.d. sequence, as a kernel;
* `mixture μ κ`: the law of the sequence when the parameter is not observed;
* the finite-dimensional distributions of a mixture;
* every mixture of i.i.d. sequences is exchangeable;
* a mixture with a known parameter (a point mass) is an i.i.d. sequence.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory

variable {Ω Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace E]

/-- The law of an i.i.d. sequence depends measurably on the law of one variable. -/
theorem measurable_iid (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Measurable (fun θ => Measure.infinitePi (fun _ : ℕ => κ θ)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have h1 : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.infinitePi_pi _ (fun i _ => h1 i)]
  exact Finset.measurable_prod _ (fun i _ => κ.measurable_coe (h1 i))

/-- The kernel that sends a parameter `θ` to the law of an i.i.d. sequence with marginal `κ θ`. -/
noncomputable def iidKernel (κ : Kernel Θ E) [IsMarkovKernel κ] : Kernel Θ (ℕ → E) :=
  ⟨fun θ => Measure.infinitePi (fun _ : ℕ => κ θ), measurable_iid κ⟩

/-- The value of `iidKernel` is the infinite product measure. -/
theorem iidKernel_apply (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ) :
    iidKernel κ θ = Measure.infinitePi (fun _ : ℕ => κ θ) := rfl

/-- The i.i.d. laws are probability measures. -/
theorem isMarkovKernel_iidKernel (κ : Kernel Θ E) [IsMarkovKernel κ] :
    IsMarkovKernel (iidKernel κ) :=
  ⟨fun θ => by rw [iidKernel_apply]; infer_instance⟩

attribute [instance] isMarkovKernel_iidKernel

/-- The **mixture of i.i.d. sequences** (Gilboa, p. 65): the parameter is drawn from `μ`, and
given `θ` the variables are i.i.d. with law `κ θ`. This is the law of the sequence alone. -/
noncomputable def mixture (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Measure (ℕ → E) := μ.bind (iidKernel κ)

/-- A mixture over a probability measure is a probability measure. -/
theorem isProbabilityMeasure_mixture (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ E)
    [IsMarkovKernel κ] : IsProbabilityMeasure (mixture μ κ) := by
  unfold mixture
  infer_instance

attribute [instance] isProbabilityMeasure_mixture

/-- The mixture is the second marginal of the joint law of the parameter and the sequence. -/
theorem mixture_eq_snd (μ : Measure Θ) [SFinite μ] (κ : Kernel Θ E) [IsMarkovKernel κ] :
    mixture μ κ = (μ ⊗ₘ iidKernel κ).map Prod.snd := by
  exact (Measure.snd_compProd μ (iidKernel κ)).symm

/-- Finite-dimensional distributions of a mixture, in extended nonnegative reals. -/
theorem mixture_pi (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] (s : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    mixture μ κ (Set.pi s t) = ∫⁻ θ, ∏ i ∈ s, κ θ (t i) ∂μ := by
  rw [mixture, Measure.bind_apply (.pi s.countable_toSet (fun i hi => ht i hi))
    (iidKernel κ).measurable.aemeasurable]
  simp_rw [iidKernel_apply, Measure.infinitePi_pi _ ht]

/-- Finite-dimensional distributions of a mixture: the probability that the variables `i ∈ s` fall
in the sets `t i` is the average over the parameter of the product of the probabilities. -/
theorem mixture_real_pi (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] (s : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    (mixture μ κ).real (Set.pi s t) = ∫ θ, ∏ i ∈ s, (κ θ).real (t i) ∂μ := by
  rw [measureReal_def, mixture_pi μ κ s ht, ← integral_toReal]
  · simp [measureReal_def, ENNReal.toReal_prod]
  · exact (Finset.measurable_prod _ (fun i hi => κ.measurable_coe (ht i hi))).aemeasurable
  · exact Filter.Eventually.of_forall fun θ =>
      ENNReal.prod_lt_top (fun i _ => measure_lt_top _ _)

/-- **Mixtures of i.i.d. sequences are exchangeable** (Gilboa, pp. 64-65), for an arbitrary
parameter space and an arbitrary mixing measure. The whole infinite sequence is covered: this is
the completion of the joint distributions for all `n` that the book leaves to the reader. -/
theorem claim_6_3_3_mixture_exchangeable (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Exchangeable (fun (i : ℕ) (x : ℕ → E) => x i) (mixture μ κ) := by
  intro n σ
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA, mixture,
    Measure.bind_apply ((by fun_prop : Measurable _) hA) (iidKernel κ).measurable.aemeasurable,
    Measure.bind_apply ((by fun_prop : Measurable _) hA) (iidKernel κ).measurable.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ θ)
    (f := fun i : Fin n => (σ i : ℕ)) (Fin.val_injective.comp σ.injective)
  have h2 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ θ)
    (f := fun i : Fin n => (i : ℕ)) Fin.val_injective
  have h3 := congrArg (fun m => m A) (h1.trans h2.symm)
  simp only at h3
  rwa [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA] at h3

/-- Random variables whose law is a mixture of i.i.d. sequences are exchangeable. -/
theorem claim_6_3_3_mixture_exchangeable_variables {X : ℕ → Ω → E} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ]
    (h : P.map (fun ω i => X i ω) = mixture μ κ) : Exchangeable X P := by
  rw [exchangeable_iff_law hX, h]
  exact claim_6_3_3_mixture_exchangeable μ κ

/-- When the parameter is known, the mixture is the i.i.d. law of that parameter. -/
theorem mixture_dirac (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ) :
    mixture (Measure.dirac θ) κ = Measure.infinitePi (fun _ : ℕ => κ θ) := by
  rw [mixture, Measure.dirac_bind (iidKernel κ).measurable, iidKernel_apply]

/-- When the parameter is known, the variables are independent, with law `κ θ`. -/
theorem iid_of_law_mixture_dirac {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ)
    (h : P.map (fun ω i => X i ω) = mixture (Measure.dirac θ) κ) :
    iIndepFun X P ∧ ∀ i, P.map (X i) = κ θ := by
  rw [mixture_dirac] at h
  have h1 : ∀ i, P.map (X i) = κ θ := by
    intro i
    have h2 := congrArg (Measure.map (fun x : ℕ → E => x i)) h
    rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval] at h2
  refine ⟨?_, h1⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX, h]
  simp_rw [h1]

end Gilboa.Exchangeability
