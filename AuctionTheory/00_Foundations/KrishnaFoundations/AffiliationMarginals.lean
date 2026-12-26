/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.FourFunctions
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Marginals of affiliated densities

Krishna, *Auction Theory*, Appendix D, pp. 285-287. The book uses throughout that a subset of
affiliated variables is affiliated. Here:

* `integral_mul_integral_le_of_four`: the four functions theorem for real functions.
* `Affiliated.integral_right`: integrating out some variables leaves an affiliated density;
  `AffiliatedOn.integral_right` allows slices that are not integrable outside a set.
* `Affiliated.integral_Iic_right`: the density of `X` times the conditional distribution function
  of the vector `Y`, `(x, b) ↦ ∫_{y ≤ b} f (x, y) dy`, is affiliated in `(x, b)`.
* `Affiliated.marginal_pi`: the marginal density of the coordinates in a set `p` of a density on
  `ℝ^ι`.
* `map_fst_withDensity_prod`: the integral is the density of the marginal law.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β : Type*}

/-- **Four functions theorem for real functions**: only the two dominating functions need be
integrable. -/
theorem integral_mul_integral_le_of_four [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) (n₁ : ∀ x, 0 ≤ f₁ x) (n₂ : ∀ x, 0 ≤ f₂ x)
    (n₃ : ∀ x, 0 ≤ f₃ x) (n₄ : ∀ x, 0 ≤ f₄ x) (i₃ : Integrable f₃ ν) (i₄ : Integrable f₄ μ)
    (hf : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫ x, f₁ x ∂μ) * ∫ x, f₂ x ∂ν ≤ (∫ x, f₃ x ∂ν) * ∫ x, f₄ x ∂μ := by
  have := h _ _ _ _ h₁.ennreal_ofReal h₂.ennreal_ofReal h₃.ennreal_ofReal h₄.ennreal_ofReal
    fun x y => by
      rw [← ENNReal.ofReal_mul (n₁ _), ← ENNReal.ofReal_mul (n₃ _)]
      exact ENNReal.ofReal_le_ofReal (hf x y)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top i₃.lintegral_lt_top.ne
    i₄.lintegral_lt_top.ne) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  rwa [integral_eq_lintegral_of_nonneg_ae (.of_forall n₁) h₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₂) h₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₃) h₃.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₄) h₄.aestronglyMeasurable]

/-- **Marginals of affiliated densities are affiliated**, on a sublattice `D` of points where the
marginal density is finite. -/
theorem AffiliatedOn.integral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ} {D : Set α}
    (hD : IsSublattice D) (hf : AffiliatedOn (D ×ˢ Set.univ) f) (hfm : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hi : ∀ x ∈ D, Integrable (fun y => f (x, y)) ν) :
    AffiliatedOn D fun x => ∫ y, f (x, y) ∂ν := by
  intro x hx x' hx'
  have m : ∀ x, Measurable fun y => f (x, y) := fun x => hfm.comp measurable_prodMk_left
  exact integral_mul_integral_le_of_four hν (m _) (m _) (m _) (m _) (fun _ => hf0 _)
    (fun _ => hf0 _) (fun _ => hf0 _) (fun _ => hf0 _) (hi _ (hD.supClosed hx hx'))
    (hi _ (hD.infClosed hx hx')) fun y y' => hf (x, y) ⟨hx, trivial⟩ (x', y') ⟨hx', trivial⟩

/-- **Marginals of affiliated densities are affiliated** (used in Krishna, Appendix D, and
throughout Chapter 6). The variables that are integrated out live in any space `β` whose reference
measure is affiliated: `ℝ`, `ι → ℝ` with Lebesgue measure, or products of these. -/
theorem Affiliated.integral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hi : ∀ x, Integrable (fun y => f (x, y)) ν) : Affiliated fun x => ∫ y, f (x, y) ∂ν :=
  affiliatedOn_univ.1 (AffiliatedOn.integral_right hν ⟨supClosed_univ, infClosed_univ⟩
    (hf.affiliatedOn _) hfm hf0 fun x _ => hi x)

/-- Integrating out the first variable. -/
theorem Affiliated.integral_left [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {μ : Measure α} (hμ : AffiliatedLaw μ) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hi : ∀ y, Integrable (fun x => f (x, y)) μ) : Affiliated fun y => ∫ x, f (x, y) ∂μ :=
  Affiliated.integral_right hμ (f := fun p : β × α => f p.swap)
    (hf.comp (φ := Prod.swap) (fun _ _ => rfl) fun _ _ => rfl) (hfm.comp measurable_swap)
    (fun _ => hf0 _) hi

/-- Two families of densities `f (x, ·)`, integrated over a sublattice `S`: affiliation of
`x ↦ ∫_S f (x, y) dy`, the density of `X` on the event that the other variables are in `S`. -/
theorem Affiliated.setIntegral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {S : Set β}
    (hS : IsSublattice S) (hSm : MeasurableSet S)
    (hi : ∀ x, IntegrableOn (fun y => f (x, y)) S ν) :
    Affiliated fun x => ∫ y in S, f (x, y) ∂ν :=
  hf.integral_right (AffLE.restrict hν hSm hSm (strongSetLE_self_iff.2 hS)) hfm hf0 hi

/-- **The conditional distribution function and affiliation**: `(x, b) ↦ ∫_{y ≤ b} f (x, y) dy`
is affiliated in `(x, b)` jointly, where `b` may be a vector of bounds. -/
theorem Affiliated.integral_Iic_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hIic : ∀ b : β, MeasurableSet (Set.Iic b))
    (hi : ∀ x, Integrable (fun y => f (x, y)) ν) :
    Affiliated fun p : α × β => ∫ y in Set.Iic p.2, f (p.1, y) ∂ν := by
  rintro ⟨x, b⟩ ⟨x', b'⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
  simp only [← integral_indicator (hIic _)]
  have m : ∀ x b, Measurable ((Set.Iic b).indicator fun y => f (x, y)) := fun x b =>
    (hfm.comp measurable_prodMk_left).indicator (hIic b)
  have n : ∀ x b y, 0 ≤ (Set.Iic b).indicator (fun y => f (x, y)) y := fun x b =>
    Set.indicator_nonneg fun _ _ => hf0 _
  refine integral_mul_integral_le_of_four hν (m _ _) (m _ _) (m _ _) (m _ _) (n _ _) (n _ _)
    (n _ _) (n _ _) ((hi _).indicator (hIic _)) ((hi _).indicator (hIic _)) fun y y' => ?_
  by_cases hy : y ≤ b
  · by_cases hy' : y' ≤ b'
    · rw [Set.indicator_of_mem (show y ∈ Set.Iic b from hy),
        Set.indicator_of_mem (show y' ∈ Set.Iic b' from hy'),
        Set.indicator_of_mem (show y ⊔ y' ∈ Set.Iic (b ⊔ b') from sup_le_sup hy hy'),
        Set.indicator_of_mem (show y ⊓ y' ∈ Set.Iic (b ⊓ b') from inf_le_inf hy hy')]
      exact hf (x, y) (x', y')
    · rw [Set.indicator_of_notMem (show y' ∉ Set.Iic b' from hy'), mul_zero]
      exact mul_nonneg (n _ _ _) (n _ _ _)
  · rw [Set.indicator_of_notMem (show y ∉ Set.Iic b from hy), zero_mul]
    exact mul_nonneg (n _ _ _) (n _ _ _)

/-- The point of `ℝ^ι` with coordinates `z` in `p` and `y` outside `p`. -/
def glueCoords {ι : Type*} (p : ι → Prop) [DecidablePred p] (q : ({i // p i} → ℝ) ×
    ({i // ¬p i} → ℝ)) (i : ι) : ℝ :=
  if h : p i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩

/-- Gluing coordinates is measurable. -/
theorem measurable_glueCoords {ι : Type*} (p : ι → Prop) [DecidablePred p] :
    Measurable (glueCoords p) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : p i
  · simp only [glueCoords, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [glueCoords, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd

/-- An affiliated density on `ℝ^ι` is affiliated as a function of the two groups of coordinates
in `p` and outside `p`. -/
theorem Affiliated.glue {ι : Type*} (p : ι → Prop) [DecidablePred p] {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) : Affiliated fun q => f (glueCoords p q) := by
  refine hf.comp (φ := glueCoords p) (fun x y => ?_) fun x y => ?_
  all_goals
    ext i
    by_cases h : p i <;> simp [glueCoords, h]

/-- **A subset of affiliated variables is affiliated**, for a density on `ℝ^ι`: the marginal
density of the coordinates in `p`. -/
theorem Affiliated.marginal_pi {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {f : (ι → ℝ) → ℝ} (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : ∀ z, Integrable fun y : {i // ¬p i} → ℝ => f (glueCoords p (z, y))) :
    Affiliated fun z : {i // p i} → ℝ =>
      ∫ y : {i // ¬p i} → ℝ, f (glueCoords p (z, y)) :=
  (hf.glue p).integral_right (affiliatedLaw_volume_pi _) (hfm.comp (measurable_glueCoords p))
    (fun _ => hf0 _) hi

/-- The marginal law of a law with a density has the integrated density. -/
theorem map_fst_withDensity_prod [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ENNReal} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst = μ.withDensity fun x => ∫⁻ y, f (x, y) ∂ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- The marginal law of an affiliated density `f` has the density `x ↦ ∫ f (x, y) dy`, when all
slices are integrable. -/
theorem map_fst_withDensity_ofReal [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hfm : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hi : ∀ x, Integrable (fun y => f (x, y)) ν) :
    ((μ.prod ν).withDensity fun p => ENNReal.ofReal (f p)).map Prod.fst =
      μ.withDensity fun x => ENNReal.ofReal (∫ y, f (x, y) ∂ν) := by
  rw [map_fst_withDensity_prod hfm.ennreal_ofReal]
  congr 1
  funext x
  rw [ofReal_integral_eq_lintegral_ofReal (hi x) (.of_forall fun _ => hf0 _)]

end Krishna.Foundations
