/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic

/-!
# Jointly distributed random variables

Krishna, *Auction Theory*, Appendix A, pp. 272-273: joint densities on `[0, ω_X] × [0, ω_Y]`,
marginal densities, independence as a product density, conditional densities, the conditional
expectation `E[Y | X = x]`, and the law of iterated expectation.

The book divides by `f_X(x)` for every `x > 0`. The integral defining `f_X(x)` is finite for
almost every `x`, and the statements about one given `x` assume it for that `x`
(`Integrable (J.f x)`). The iterated-expectation theorems need no such hypothesis. They are
proved for two arbitrary σ-finite spaces, which covers any finite number of variables, and the
conditional expectation is identified with Mathlib's.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-! ## Marginals and iterated expectations on general spaces -/

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- The conditional expectation of `γ(Y)` given `X = a` from a joint density `f`:
`∫ γ(b) f(a, b) / f_X(a) db`. -/
noncomputable def condExpDensity (ν : Measure β) (f : α → β → ℝ) (γ : β → ℝ) (a : α) : ℝ :=
  ∫ b, γ b * (f a b / ∫ b', f a b' ∂ν) ∂ν

/-- `E[γ(Y) | X = a] f_X(a) = ∫ γ(b) f(a, b) db` for almost every `a`. -/
theorem condExpDensity_mul_marginal [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hfi : Integrable (Function.uncurry f) (μ.prod ν)) (γ : β → ℝ) :
    ∀ᵐ a ∂μ, condExpDensity ν f γ a * ∫ b, f a b ∂ν = ∫ b, γ b * f a b ∂ν := by
  filter_upwards [hfi.prod_right_ae] with a ha
  by_cases h0 : ∫ b, f a b ∂ν = 0
  · have h1 := (integral_eq_zero_iff_of_nonneg (hf a) ha).mp h0
    rw [h0, mul_zero]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [h1] with b hb
    rw [hb, Pi.zero_apply, mul_zero]
  · rw [condExpDensity, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only
    rw [mul_assoc, div_mul_cancel₀ _ h0]

/-- **p. 273** (Krishna), "extensions to an arbitrary finite number of random variables": the law
of iterated expectation for `X` and `Y` with values in arbitrary σ-finite spaces (for example
`Fin n → ℝ`), on the event `X ∈ A`. -/
theorem iterated_expectation_general [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hfi : Integrable (Function.uncurry f) (μ.prod ν)) {γ : β → ℝ}
    (hγ : Integrable (fun p : α × β => γ p.2 * f p.1 p.2) (μ.prod ν)) (A : Set α) :
    ∫ a in A, condExpDensity ν f γ a * (∫ b, f a b ∂ν) ∂μ =
      ∫ p in A ×ˢ Set.univ, γ p.2 * f p.1 p.2 ∂(μ.prod ν) := by
  rw [integral_congr_ae (ae_restrict_of_ae (condExpDensity_mul_marginal hf hfi γ)),
    setIntegral_prod _ hγ.integrableOn]
  simp only [Measure.restrict_univ]

/-! ## Joint densities on a rectangle -/

/-- **p. 272** (Krishna). A joint density `f` on `[0, ω_X] × [0, ω_Y]`, continuous and positive on
`(0, ω_X) × (0, ω_Y)` and zero outside the closed rectangle. -/
structure JointDist where
  ωX : EReal
  ωY : EReal
  f : ℝ → ℝ → ℝ
  ωX_pos : 0 < ωX
  ωY_pos : 0 < ωY
  f_nonneg : ∀ x y, 0 ≤ f x y
  f_pos : ∀ x y, x ∈ openSupport ωX → y ∈ openSupport ωY → 0 < f x y
  f_zero : ∀ x y, x ∉ closedSupport ωX ∨ y ∉ closedSupport ωY → f x y = 0
  f_cont : ContinuousOn (Function.uncurry f) (openSupport ωX ×ˢ openSupport ωY)
  f_int : Integrable (Function.uncurry f) (volume.prod volume)
  f_one : ∫ p, Function.uncurry f p ∂(volume.prod volume) = 1

namespace JointDist

/-- The joint law of `(X, Y)`. -/
noncomputable def law (J : JointDist) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun p => ENNReal.ofReal (J.f p.1 p.2)

theorem f_ofReal_aemeasurable (J : JointDist) :
    AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J.f p.1 p.2)) (volume.prod volume) :=
  J.f_int.aemeasurable.ennreal_ofReal

theorem isProbabilityMeasure_law (J : JointDist) : IsProbabilityMeasure J.law := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal J.f_int
    (ae_of_all _ fun p => J.f_nonneg p.1 p.2)
  rw [J.f_one, ENNReal.ofReal_one] at h
  exact h.symm

/-- `E[h(X, Y)] = ∫∫ h(x, y) f(x, y)`. -/
theorem integral_law (J : JointDist) (h : ℝ × ℝ → ℝ) :
    ∫ p, h p ∂J.law = ∫ p, h p * J.f p.1 p.2 ∂(volume.prod volume) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ J.f_ofReal_aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (J.f_nonneg _ _), mul_comm]

theorem setIntegral_law (J : JointDist) (h : ℝ × ℝ → ℝ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    ∫ p in s, h p ∂J.law = ∫ p in s, h p * J.f p.1 p.2 ∂(volume.prod volume) := by
  rw [← integral_indicator hs, integral_law, ← integral_indicator hs]
  congr 1; ext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem integrable_law_iff (J : JointDist) (h : ℝ × ℝ → ℝ) :
    Integrable h J.law ↔
      Integrable (fun p : ℝ × ℝ => h p * J.f p.1 p.2) (volume.prod volume) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀' J.f_ofReal_aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (J.f_nonneg _ _), mul_comm]

theorem law_real_apply (J : JointDist) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    J.law.real s = ∫ p in s, J.f p.1 p.2 ∂(volume.prod volume) := by
  have := J.isProbabilityMeasure_law
  have h := J.setIntegral_law (fun _ => 1) hs
  simpa using h

/-- **p. 272** (Krishna), the defining property of a joint density:
`Prob[x' ≤ X ≤ x'' and y' ≤ Y ≤ y''] = ∫_{y'}^{y''} ∫_{x'}^{x''} f(x, y) dx dy`. -/
theorem prob_rectangle (J : JointDist) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    J.law.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) = ∫ y in y₁..y₂, ∫ x in x₁..x₂, J.f x y := by
  rw [J.law_real_apply (measurableSet_Icc.prod measurableSet_Icc), ← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict]; exact J.f_int.integrableOn),
    intervalIntegral.integral_of_le hy, integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]

/-! ## Marginal densities -/

/-- **p. 272** (Krishna). The marginal density of `X`, `f_X(x) = ∫ f(x, y) dy`. -/
noncomputable def margX (J : JointDist) (x : ℝ) : ℝ := ∫ y, J.f x y

/-- **p. 272** (Krishna). The marginal density of `Y`, `f_Y(y) = ∫ f(x, y) dx`. -/
noncomputable def margY (J : JointDist) (y : ℝ) : ℝ := ∫ x, J.f x y

/-- The same distribution with the two variables exchanged. -/
def swap (J : JointDist) : JointDist where
  ωX := J.ωY
  ωY := J.ωX
  f := fun y x => J.f x y
  ωX_pos := J.ωY_pos
  ωY_pos := J.ωX_pos
  f_nonneg := fun y x => J.f_nonneg x y
  f_pos := fun y x hy hx => J.f_pos x y hx hy
  f_zero := fun y x h => J.f_zero x y h.symm
  f_cont := J.f_cont.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  f_int := J.f_int.swap
  f_one := by
    rw [← J.f_one, ← integral_prod_swap]
    rfl

@[simp] theorem swap_margX (J : JointDist) : J.swap.margX = J.margY := rfl

@[simp] theorem swap_margY (J : JointDist) : J.swap.margY = J.margX := rfl

/-- The marginal density is an integral over the support `[0, ω_Y]`, as printed. -/
theorem margX_eq (J : JointDist) (x : ℝ) : J.margX x = ∫ y in closedSupport J.ωY, J.f x y := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  exact J.f_zero x y (Or.inr hy)

theorem margX_nonneg (J : JointDist) (x : ℝ) : 0 ≤ J.margX x := integral_nonneg (J.f_nonneg x)

theorem margY_nonneg (J : JointDist) (y : ℝ) : 0 ≤ J.margY y := J.swap.margX_nonneg y

theorem integrable_margX (J : JointDist) : Integrable J.margX := J.f_int.integral_prod_left

theorem integrable_margY (J : JointDist) : Integrable J.margY := J.swap.integrable_margX

/-- The marginal density integrates to one. -/
theorem integral_margX (J : JointDist) : ∫ x, J.margX x = 1 := by
  rw [← J.f_one, integral_prod _ J.f_int]
  rfl

theorem integral_margY (J : JointDist) : ∫ y, J.margY y = 1 := J.swap.integral_margX

/-- `f_X` is the density of the law of `X`. -/
theorem map_fst_law (J : JointDist) :
    J.law.map Prod.fst = volume.withDensity fun x => ENNReal.ofReal (J.margX x) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, law, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
    ← Measure.prod_restrict, lintegral_prod _ (by
      rw [Measure.prod_restrict]; exact J.f_ofReal_aemeasurable.restrict), Measure.restrict_univ]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [J.f_int.prod_right_ae] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ (J.f_nonneg x))).symm

theorem map_swap_law (J : JointDist) : J.law.map Prod.swap = J.swap.law := by
  ext s hs
  have h1 := J.f_ofReal_aemeasurable
  rw [Measure.map_apply measurable_swap hs, law, withDensity_apply _ (measurable_swap hs), law,
    withDensity_apply _ hs, ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs,
    ← lintegral_prod_swap]
  rfl

/-- `f_Y` is the density of the law of `Y`. -/
theorem map_snd_law (J : JointDist) :
    J.law.map Prod.snd = volume.withDensity fun y => ENNReal.ofReal (J.margY y) := by
  rw [← swap_margX, ← map_fst_law, ← map_swap_law, Measure.map_map measurable_fst measurable_swap]
  rfl

/-- The marginal density is positive on the interior wherever it is finite. -/
theorem margX_pos (J : JointDist) {x : ℝ} (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : 0 < J.margX x := by
  refine (integral_pos_iff_support_of_nonneg (J.f_nonneg x) hi).mpr ?_
  refine lt_of_lt_of_le ?_ (measure_mono (fun y hy => (J.f_pos x y hx hy).ne' :
    openSupport J.ωY ⊆ Function.support (J.f x)))
  exact (isOpen_openSupport _).measure_pos _ (openSupport_nonempty J.ωY_pos)

theorem margY_pos (J : JointDist) {y : ℝ} (hy : y ∈ openSupport J.ωY)
    (hi : Integrable fun x => J.f x y) : 0 < J.margY y := J.swap.margX_pos hy hi

/-- `f_X(x)` is finite and positive for almost every `x` in `(0, ω_X)`. -/
theorem ae_margX_pos (J : JointDist) :
    ∀ᵐ x, x ∈ openSupport J.ωX → Integrable (J.f x) ∧ 0 < J.margX x := by
  filter_upwards [J.f_int.prod_right_ae] with x hx h
  exact ⟨hx, J.margX_pos h hx⟩

/-- The marginal distribution of `X` as a `ValueDist`, when its density is finite and continuous
on the interior of the support. -/
noncomputable def margDistX (J : JointDist) (hi : ∀ x ∈ openSupport J.ωX, Integrable (J.f x))
    (hc : ContinuousOn J.margX (openSupport J.ωX)) : ValueDist where
  ω := J.ωX
  f := J.margX
  ω_pos := J.ωX_pos
  f_nonneg := J.margX_nonneg
  f_pos := fun x h1 h2 => J.margX_pos ⟨h1, h2⟩ (hi x ⟨h1, h2⟩)
  f_zero := fun x hx => by
    have h : ∀ y, J.f x y = 0 := fun y => J.f_zero x y (Or.inl fun h =>
      hx.elim (fun h1 => absurd h.1 (not_le.mpr h1)) fun h1 => absurd h.2 (not_le.mpr h1))
    simp [margX, h]
  f_cont := hc
  f_int := J.integrable_margX
  f_one := J.integral_margX

/-! ## Independence -/

theorem f_uncurry_zero (J : JointDist) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p ∈ openSupport J.ωX ×ˢ openSupport J.ωY ∨
        p.1 ∉ closedSupport J.ωX ∨ p.2 ∉ closedSupport J.ωY := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ)).ae
    (closedSupport_ae_eq_openSupport J.ωX)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume).ae
    (closedSupport_ae_eq_openSupport J.ωY)
  filter_upwards [h1, h2] with p hp1 hp2
  by_cases a : p.1 ∈ closedSupport J.ωX
  · by_cases b : p.2 ∈ closedSupport J.ωY
    · exact Or.inl ⟨hp1.mp a, hp2.mp b⟩
    · exact Or.inr (Or.inr b)
  · exact Or.inr (Or.inl a)

/-- **p. 272** (Krishna). `X` and `Y` are independent if and only if `f(x, y) = f_X(x) f_Y(y)`
at every point of the open rectangle. -/
theorem indepFun_iff (J : JointDist) :
    ProbabilityTheory.IndepFun Prod.fst Prod.snd J.law ↔
      ∀ x ∈ openSupport J.ωX, ∀ y ∈ openSupport J.ωY, J.f x y = J.margX x * J.margY y := by
  have := J.isProbabilityMeasure_law
  have hX := J.integrable_margX.aemeasurable.ennreal_ofReal
  have hY := J.integrable_margY.aemeasurable.ennreal_ofReal
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, J.map_fst_law, J.map_snd_law, prod_withDensity₀ hX hY]
  have hid : J.law.map (fun p : ℝ × ℝ => (p.1, p.2)) = J.law := Measure.map_id
  rw [hid, law]
  refine Iff.trans (withDensity_eq_iff_of_sigmaFinite J.f_ofReal_aemeasurable
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) ?_
  have hred : ((fun p : ℝ × ℝ => ENNReal.ofReal (J.f p.1 p.2)) =ᵐ[volume.prod volume]
      fun p => ENNReal.ofReal (J.margX p.1) * ENNReal.ofReal (J.margY p.2)) ↔
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), J.f p.1 p.2 = J.margX p.1 * J.margY p.2 := by
    refine eventually_congr (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [← ENNReal.ofReal_mul (J.margX_nonneg _), ENNReal.ofReal_eq_ofReal_iff (J.f_nonneg _ _)
      (mul_nonneg (J.margX_nonneg _) (J.margY_nonneg _))]
  refine hred.trans ⟨fun h => ?_, fun h => ?_⟩
  · -- the cross-ratio identity holds almost everywhere, hence everywhere by continuity
    set R := openSupport J.ωX ×ˢ openSupport J.ωY with hR
    have hRo : IsOpen R := (isOpen_openSupport _).prod (isOpen_openSupport _)
    have hcross : ∀ q ∈ R ×ˢ R, J.f q.1.1 q.1.2 * J.f q.2.1 q.2.2 =
        J.f q.1.1 q.2.2 * J.f q.2.1 q.1.2 := by
      have hc (a b : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (ha : Continuous a) (hb : Continuous b)
          (hm : ∀ q ∈ R ×ˢ R, a q ∈ openSupport J.ωX ∧ b q ∈ openSupport J.ωY) :
          ContinuousOn (fun q => J.f (a q) (b q)) (R ×ˢ R) :=
        J.f_cont.comp (ha.prodMk hb).continuousOn hm
      refine Measure.eqOn_open_of_ae_eq
        (μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ)))) ?_ (hRo.prod hRo) ?_ ?_
      · apply ae_restrict_of_ae
        have q1 : Measure.QuasiMeasurePreserving (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          Measure.quasiMeasurePreserving_fst
        have q2 : Measure.QuasiMeasurePreserving (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          Measure.quasiMeasurePreserving_snd
        have f1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) :=
          Measure.quasiMeasurePreserving_fst
        have f2 : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) :=
          Measure.quasiMeasurePreserving_snd
        have q3 : Measure.QuasiMeasurePreserving
            (Prod.map Prod.fst Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          MeasureTheory.QuasiMeasurePreserving.prodMap f1 f2
        have q4 := q3.comp
          (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
            (ν := (volume : Measure (ℝ × ℝ)))).quasiMeasurePreserving
        filter_upwards [q1.ae h, q2.ae h, q3.ae h, q4.ae h] with q h1 h2 h3 h4
        simp only [Prod.map, Function.comp, Prod.swap] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        ring
      · exact (hc _ _ (by fun_prop) (by fun_prop) fun q hq => hq.1).mul
          (hc _ _ (by fun_prop) (by fun_prop) fun q hq => hq.2)
      · exact (hc _ _ (by fun_prop) (by fun_prop) fun q hq => ⟨hq.1.1, hq.2.2⟩).mul
          (hc _ _ (by fun_prop) (by fun_prop) fun q hq => ⟨hq.2.1, hq.1.2⟩)
    intro x hx y hy
    have h1 : J.margX x * J.margY y =
        ∫ p : ℝ × ℝ, J.f p.1 y * J.f x p.2 ∂(volume.prod volume) := by
      rw [integral_prod_mul (fun x' => J.f x' y) (fun y' => J.f x y'), mul_comm]
      rfl
    rw [h1, ← mul_one (J.f x y), ← J.f_one, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [J.f_uncurry_zero] with p hp
    simp only [Function.uncurry]
    rcases hp with hp | hp | hp
    · have := hcross ((x, y), p) ⟨⟨hx, hy⟩, hp⟩
      simp only at this
      rw [this, mul_comm]
    · rw [J.f_zero _ _ (Or.inl hp), J.f_zero _ _ (Or.inl hp)]; ring
    · rw [J.f_zero _ _ (Or.inr hp), J.f_zero _ _ (Or.inr hp)]; ring
  · filter_upwards [J.f_uncurry_zero] with p hp
    rcases hp with hp | hp | hp
    · exact h _ hp.1 _ hp.2
    · have h0 : J.margX p.1 = 0 := by
        have : ∀ y, J.f p.1 y = 0 := fun y => J.f_zero _ _ (Or.inl hp)
        simp [margX, this]
      rw [J.f_zero _ _ (Or.inl hp), h0, zero_mul]
    · have h0 : J.margY p.2 = 0 := by
        have : ∀ x, J.f x p.2 = 0 := fun y => J.f_zero _ _ (Or.inr hp)
        simp [margY, this]
      rw [J.f_zero _ _ (Or.inr hp), h0, mul_zero]

/-- Two independent variables with given distributions, as a joint distribution. -/
noncomputable def product (D E : ValueDist) : JointDist where
  ωX := D.ω
  ωY := E.ω
  f := fun x y => D.f x * E.f y
  ωX_pos := D.ω_pos
  ωY_pos := E.ω_pos
  f_nonneg := fun x y => mul_nonneg (D.f_nonneg x) (E.f_nonneg y)
  f_pos := fun _ _ hx hy => mul_pos (D.f_pos_of_mem hx) (E.f_pos_of_mem hy)
  f_zero := fun x y h => by
    have key (G : ValueDist) (z : ℝ) (hz : z ∉ closedSupport G.ω) : G.f z = 0 := by
      apply G.f_zero
      by_contra hn
      push Not at hn
      exact hz hn
    rcases h with h | h
    · rw [key D x h, zero_mul]
    · rw [key E y h, mul_zero]
  f_cont := (D.f_continuousOn.comp continuousOn_fst fun _ hp => hp.1).mul
    (E.f_continuousOn.comp continuousOn_snd fun _ hp => hp.2)
  f_int := D.f_int.mul_prod E.f_int
  f_one := by
    have h := integral_prod_mul (μ := volume) (ν := volume) D.f E.f
    rw [D.f_one, E.f_one, mul_one] at h
    exact h

theorem product_margX (D E : ValueDist) : (product D E).margX = D.f := by
  ext x
  change ∫ y, D.f x * E.f y = D.f x
  rw [integral_const_mul, E.f_one, mul_one]

theorem product_margY (D E : ValueDist) : (product D E).margY = E.f := by
  ext y
  change ∫ x, D.f x * E.f y = E.f y
  rw [integral_mul_const, D.f_one, one_mul]

/-- The product of two distributions makes the variables independent. -/
theorem product_indepFun (D E : ValueDist) :
    ProbabilityTheory.IndepFun Prod.fst Prod.snd (product D E).law := by
  rw [indepFun_iff, product_margX, product_margY]
  exact fun _ _ _ _ => rfl

/-! ## Conditional densities and expectations -/

/-- **p. 272** (Krishna). The conditional density of `Y` at `y` given `X = x`,
`f_Y(y | X = x) = f(x, y) / f_X(x)`. -/
noncomputable def condDensity (J : JointDist) (x y : ℝ) : ℝ := J.f x y / J.margX x

/-- **p. 272** (Krishna). The conditional expectation `E[Y | X = x] = ∫ y f_Y(y | X = x) dy`. -/
noncomputable def condMean (J : JointDist) (x : ℝ) : ℝ := ∫ y, y * J.condDensity x y

/-- The conditional expectation `E[γ(Y) | X = x]`. -/
noncomputable def condExpect (J : JointDist) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, γ y * J.condDensity x y

theorem condDensity_nonneg (J : JointDist) (x y : ℝ) : 0 ≤ J.condDensity x y :=
  div_nonneg (J.f_nonneg x y) (J.margX_nonneg x)

/-- The conditional distribution of `Y` given `X = x` is a continuous distribution on
`[0, ω_Y]`, for every `x` in the interior at which `f_X(x)` is finite. -/
noncomputable def condDist (J : JointDist) (x : ℝ) (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : ValueDist where
  ω := J.ωY
  f := J.condDensity x
  ω_pos := J.ωY_pos
  f_nonneg := J.condDensity_nonneg x
  f_pos := fun y h1 h2 => div_pos (J.f_pos x y hx ⟨h1, h2⟩) (J.margX_pos hx hi)
  f_zero := fun y hy => by
    rw [condDensity, J.f_zero x y (Or.inr fun h => hy.elim
      (fun h1 => absurd h.1 (not_le.mpr h1)) fun h1 => absurd h.2 (not_le.mpr h1)), zero_div]
  f_cont := (J.f_cont.comp (Continuous.prodMk_right x).continuousOn
    fun _ hy => ⟨hx, hy⟩).div_const _
  f_int := hi.div_const _
  f_one := by
    change ∫ y, J.f x y / J.margX x = 1
    rw [integral_div]
    exact div_self (J.margX_pos hx hi).ne'

theorem condDist_mean (J : JointDist) {x : ℝ} (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : (J.condDist x hx hi).mean = J.condMean x :=
  (J.condDist x hx hi).integral_law _

/-- Under independence the conditional density of `Y` is its marginal density. -/
theorem condDensity_of_indep (J : JointDist)
    (h : ProbabilityTheory.IndepFun Prod.fst Prod.snd J.law) {x y : ℝ}
    (hx : x ∈ openSupport J.ωX) (hy : y ∈ openSupport J.ωY) :
    J.condDensity x y = J.margY y := by
  have h1 := J.indepFun_iff.mp h x hx y hy
  have h2 := J.f_pos x y hx hy
  rw [h1] at h2
  have h3 : J.margX x ≠ 0 := fun h0 => by simp [h0] at h2
  rw [condDensity, h1, mul_div_cancel_left₀ _ h3]

theorem margY_expect (J : JointDist) (γ : ℝ → ℝ)
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    ∫ p, γ p.2 * J.f p.1 p.2 ∂(volume.prod volume) = ∫ y, γ y * J.margY y := by
  rw [integral_prod_symm _ ((J.integrable_law_iff _).mp hγ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [margY]
  rw [integral_const_mul]

/-- **p. 273** (Krishna), the law of iterated expectation, for a function of `Y`:
`E_X[E[γ(Y) | X]] = E[γ(Y)]`. -/
theorem iterated_expectation_fun (J : JointDist) (γ : ℝ → ℝ)
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    ∫ x, J.condExpect γ x * J.margX x = ∫ y, γ y * J.margY y := by
  rw [← J.margY_expect γ hγ]
  have h := iterated_expectation_general J.f_nonneg J.f_int ((J.integrable_law_iff _).mp hγ)
    Set.univ
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ] at h
  exact h

/-- **p. 273** (Krishna), the law of iterated expectation: `E_X[E_Y[Y | X]] = E_Y[Y]`, the outer
expectation being taken with the marginal density of `X`. -/
theorem iterated_expectation (J : JointDist)
    (hY : Integrable (fun p : ℝ × ℝ => p.2) J.law) :
    ∫ x, J.condMean x * J.margX x = ∫ y, y * J.margY y :=
  J.iterated_expectation_fun (fun y => y) hY

theorem condExpect_aestronglyMeasurable (J : JointDist) {γ : ℝ → ℝ}
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    AEStronglyMeasurable (J.condExpect γ) volume := by
  have h1 := ((J.integrable_law_iff _).mp hγ).integral_prod_left.aestronglyMeasurable
  have h2 := h1.aemeasurable.div J.integrable_margX.aemeasurable
  refine h2.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
  simp only [condExpect, condDensity, Pi.div_apply]
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- The function `E[γ(Y) | X]` of p. 273 of Krishna, defined from the densities, is the
conditional expectation given the σ-algebra of `X` in the measure-theoretic sense. -/
theorem condExpect_eq_condExp (J : JointDist) {γ : ℝ → ℝ}
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    (fun p : ℝ × ℝ => J.condExpect γ p.1) =ᵐ[J.law]
      J.law[fun p => γ p.2 | MeasurableSpace.comap Prod.fst inferInstance] := by
  have := J.isProbabilityMeasure_law
  have hac : J.law.map Prod.fst ≪ volume := by
    rw [J.map_fst_law]; exact withDensity_absolutelyContinuous _ _
  have hm := (J.condExpect_aestronglyMeasurable hγ).mono_ac hac
  have hγ' := (J.integrable_law_iff _).mp hγ
  have hprod : Integrable (fun x => J.condExpect γ x * J.margX x) := by
    refine hγ'.integral_prod_left.congr ?_
    filter_upwards [condExpDensity_mul_marginal J.f_nonneg J.f_int γ] with x hx
    exact hx.symm
  have hgi : Integrable (fun p : ℝ × ℝ => J.condExpect γ p.1) J.law := by
    refine (integrable_map_measure hm measurable_fst.aemeasurable).mp ?_
    rw [J.map_fst_law, integrable_withDensity_iff_integrable_smul₀'
      J.integrable_margX.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hprod.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (J.margX_nonneg x), mul_comm]
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hγ
    (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨A, hA, rfl⟩ := hs
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by ext; simp
    rw [J.setIntegral_law _ (measurable_fst hA), J.setIntegral_law _ (measurable_fst hA), hpre,
      ← iterated_expectation_general J.f_nonneg J.f_int hγ' A,
      setIntegral_prod _ ((J.integrable_law_iff _).mp hgi).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Measure.restrict_univ]
    rw [integral_const_mul]
    rfl
  · exact hm.comp_ae_measurable' measurable_fst.aemeasurable

end JointDist

end Krishna.Foundations
