/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Gumbel
import CEStochasticChoice.IndependentUtility
import Mathlib.MeasureTheory.Function.Jacobian
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Independent shocks with a density

Strzalecki, *Stochastic Choice Theory*, Section 1.7 (pp. 15-17): facts on distributions that the
book uses without comment. Independent shocks with absolutely continuous distributions are smooth
in the sense of Definition 1.11, also for infinite `X`; if in addition every single distribution
has a positive density, then so has the joint distribution. The Gumbel distribution has a positive
density.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Products of absolutely continuous measures -/

/-- Absolute continuity can be tested after a measurable equivalence. -/
theorem absolutelyContinuous_of_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ ν : Measure α} (h : μ.map e ≪ ν.map e) : μ ≪ ν := by
  have h1 : ∀ τ : Measure α, (τ.map e).map e.symm = τ := fun τ => by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  rw [← h1 μ, ← h1 ν]
  exact h.map e.symm.measurable

/-- A product of finitely many measures is absolutely continuous if the factors are; the index set
is `Fin n`. -/
theorem absolutelyContinuous_pi_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ 0, Measure.pi_of_empty ν 0]
  | n + 1, μ, ν, _, _, h => by
    refine absolutelyContinuous_of_map_equiv (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) ?_
    rw [(measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq]
    exact (h 0).prod (absolutelyContinuous_pi_fin n _ _ fun i => h _)

/-- A product of finitely many measures is absolutely continuous if the factors are. -/
theorem absolutelyContinuous_pi {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  let e := (Fintype.equivFin ι).symm
  refine absolutelyContinuous_of_map_equiv (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm ?_
  rw [((measurePreserving_piCongrLeft μ e).symm _).map_eq,
    ((measurePreserving_piCongrLeft ν e).symm _).map_eq]
  exact absolutelyContinuous_pi_fin _ _ _ fun i => h _

/-! ### Independent shocks -/

/-- The joint distribution of finitely many independent shocks is the product of their
distributions. -/
theorem map_restrict_independent {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x) (A : Finset X) :
    P.map (fun ω (x : A) => ε ω x) = Measure.pi fun x : A => P.map fun ω => ε ω x := by
  have := hind.isProbabilityMeasure
  exact (iIndepFun_iff_map_fun_eq_pi_map fun x : A => (hε x).aemeasurable).1
    (hind.precomp Subtype.val_injective)

/-- **Independent shocks with densities are smooth**; the set `X` is arbitrary. -/
theorem isSmooth_of_independent {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ x, P.map (fun ω => ε ω x) ≪ volume) : IsSmooth P ε := by
  have := hind.isProbabilityMeasure
  intro A
  rw [map_restrict_independent hind hε A]
  exact absolutelyContinuous_pi fun x => h x

/-- The shocks have an everywhere positive density iff their joint distribution and Lebesgue
measure have the same sets of measure zero. -/
theorem hasPositiveDensity_iff [Fintype X] {P : Measure Ω} [IsFiniteMeasure P] {ε : Ω → X → ℝ} :
    HasPositiveDensity P ε ↔ P.map ε ≪ volume ∧ volume ≪ P.map ε := by
  constructor
  · rintro ⟨f, hf, h0, h⟩
    rw [h]
    exact ⟨withDensity_absolutelyContinuous _ _,
      withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ fun e => (h0 e).ne')⟩
  · rintro ⟨h1, h2⟩
    let g := (P.map ε).rnDeriv volume
    have hg : Measurable g := Measure.measurable_rnDeriv _ _
    have h3 : ∀ᵐ e ∂(volume : Measure (X → ℝ)), 0 < g e := h2.ae_le (Measure.rnDeriv_pos h1)
    refine ⟨fun e => if 0 < g e then g e else 1,
      Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const, fun e => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · exact one_pos
    · refine (Measure.withDensity_rnDeriv_eq _ _ h1).symm.trans (withDensity_congr_ae ?_)
      exact h3.mono fun e he => (ite_eq_left he).symm

/-- **Independent shocks with positive densities have a positive joint density.** -/
theorem hasPositiveDensity_of_independent [Fintype X] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ x, P.map (fun ω => ε ω x) ≪ volume) (h' : ∀ x, volume ≪ P.map fun ω => ε ω x) :
    HasPositiveDensity P ε := by
  have := hind.isProbabilityMeasure
  have h1 : P.map ε = Measure.pi fun x => P.map fun ω => ε ω x :=
    (iIndepFun_iff_map_fun_eq_pi_map fun x => (hε x).aemeasurable).1 hind
  rw [hasPositiveDensity_iff, h1]
  exact ⟨absolutelyContinuous_pi h, absolutelyContinuous_pi h'⟩

/-! ### The Gumbel distribution -/

/-- The Gumbel distribution is absolutely continuous. -/
theorem gumbel_absolutelyContinuous :
    CE.StochasticChoice.gumbelMeasure 1 ≪ (volume : Measure ℝ) := by
  have h0 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hm : Measurable fun d : ℝ => -Real.log d := Real.measurable_log.neg
  rw [CE.StochasticChoice.gumbelMeasure, Measure.map_apply hm hN, h0,
    withDensity_apply_eq_zero hf]
  have h1 : volume ((fun t : ℝ => Real.exp (-t)) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (Differentiable.differentiableOn (by fun_prop)) hN0
  have h2 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  refine measure_mono_null (fun d hd => ?_) (measure_union_null h1 h2)
  rcases lt_trichotomy d 0 with h | h | h
  · exact absurd (exponentialPDF_of_neg h) hd.1
  · exact Or.inr h
  · exact Or.inl ⟨-Real.log d, hd.2, by simp only [neg_neg, Real.exp_log h]⟩

/-- Lebesgue measure is absolutely continuous with respect to the Gumbel distribution, so the
density of the Gumbel distribution is positive. -/
theorem volume_absolutelyContinuous_gumbel :
    (volume : Measure ℝ) ≪ CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hm : Measurable fun d : ℝ => -Real.log d := Real.measurable_log.neg
  rw [CE.StochasticChoice.gumbelMeasure, Measure.map_apply hm hN, h0,
    withDensity_apply_eq_zero hf] at hN0
  have h1 : volume (((fun d : ℝ => -Real.log d) ⁻¹' N) ∩ Set.Ioi 0) = 0 := by
    refine measure_mono_null ?_ hN0
    rintro d ⟨hd, hd0 : 0 < d⟩
    refine ⟨?_, hd⟩
    rw [Set.mem_ofPred_eq, exponentialPDF_of_nonneg hd0.le]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : volume ((fun d : ℝ => -Real.log d) '' (((fun d : ℝ => -Real.log d) ⁻¹' N) ∩
      Set.Ioi 0)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h1
    refine DifferentiableOn.neg fun d hd => ?_
    exact (Real.differentiableAt_log (ne_of_gt hd.2)).differentiableWithinAt
  refine measure_mono_null (fun t ht => ?_) h2
  have h3 : -Real.log (Real.exp (-t)) = t := by rw [Real.log_exp, neg_neg]
  exact ⟨Real.exp (-t), ⟨by rw [Set.mem_preimage, h3]; exact ht, Real.exp_pos _⟩, h3⟩

end Strzalecki.RandomUtility
