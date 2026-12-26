/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatisticsLaws

/-!
# Densities of the two highest order statistics

Krishna, *Auction Theory*, Appendix C, pp. 281-283, for draws from a distribution `F` with density
`f` on `[0, ω]` (`ValueDist`).

* `highestPDF`, `secondPDF`, `topPairPDF`, `secondCondPDF`: the book's formulas for the densities
  of `Y₁`, of `Y₂`, of `(Y₁, Y₂)`, and of `Y₂` given `Y₁ = y`.
* `claim_C_c`, `equation_C_3`, `claim_C_f`, `claim_C_g`: these are densities of the laws of the
  random variables, not only derivatives of distribution functions.
* `equation_C_4`, `equation_C_5`, `claim_C_d` (expectations) and `equation_C_6`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι]

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-! ### Preliminaries on `F` and `f` -/

/-- The law of a value distribution has no atoms. -/
theorem orderStat_nullSingletonClass_law (D : ValueDist) : NullSingletonClass D.law := by
  unfold ValueDist.law
  infer_instance

/-- The density is measurable: it is continuous away from `0` and `ω`. -/
theorem orderStat_measurable_f (D : ValueDist) : Measurable D.f := by
  refine measurable_of_measurable_on_compl_finite ({0, D.ω.toReal} : Set ℝ) (Set.toFinite _) ?_
  refine Continuous.measurable (continuous_iff_continuousAt.2 ?_)
  rintro ⟨x, hx⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  refine ContinuousAt.comp (f := Subtype.val) (g := D.f) ?_ continuous_subtype_val.continuousAt
  have hzero : ∀ U : Set ℝ, IsOpen U → x ∈ U → (∀ y ∈ U, D.f y = 0) → ContinuousAt D.f x := by
    intro U hU hxU h0
    exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) fun y hy => (h0 y hy).symm)
  have hopen1 : IsOpen {y : ℝ | (y : EReal) < D.ω} :=
    isOpen_lt continuous_coe_real_ereal continuous_const
  have hopen2 : IsOpen {y : ℝ | D.ω < (y : EReal)} :=
    isOpen_lt continuous_const continuous_coe_real_ereal
  rcases lt_or_gt_of_ne hx.1 with hneg | hpos
  · exact hzero (Set.Iio 0) isOpen_Iio hneg fun y hy => D.f_zero y (Or.inl hy)
  · rcases lt_trichotomy (x : EReal) D.ω with h | h | h
    · exact D.f_cont.continuousAt ((isOpen_Ioi.inter hopen1).mem_nhds ⟨hpos, h⟩)
    · exact absurd (by rw [← h, EReal.toReal_coe]) hx.2
    · exact hzero _ hopen2 h fun y hy => D.f_zero y (Or.inr hy)

/-- `0 ≤ F`. -/
theorem orderStat_F_nonneg (D : ValueDist) (y : ℝ) : 0 ≤ D.F y :=
  integral_nonneg fun x => D.f_nonneg x

/-- `F ≤ 1`. -/
theorem orderStat_F_le_one (D : ValueDist) (y : ℝ) : D.F y ≤ 1 := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic]
  exact measureReal_le_one

/-- `F` is increasing. -/
theorem orderStat_F_mono (D : ValueDist) : Monotone D.F := by
  have := D.isProbabilityMeasure_law
  intro a b hab
  rw [← orderStat_law_real_Iic, ← orderStat_law_real_Iic]
  exact measureReal_mono (Set.Iic_subset_Iic.2 hab)

/-- The probability of `X ≤ y` as an extended real. -/
theorem orderStat_law_Iic (D : ValueDist) (y : ℝ) :
    D.law (Set.Iic y) = ENNReal.ofReal (D.F y) := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic, ofReal_measureReal]

/-- Integrals against the law of `X` as integrals against the density. -/
theorem orderStat_lintegral_law (D : ValueDist) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂D.law = ∫⁻ y, ENNReal.ofReal (D.f y) * g y := by
  rw [ValueDist.law, lintegral_withDensity_eq_lintegral_mul _
    (orderStat_measurable_f D).ennreal_ofReal hg]
  rfl

/-! ### The book's formulas -/

/-- Krishna, p. 281: `f₁^{(n)}(y) = n F(y)^{n-1} f(y)`. -/
noncomputable def highestPDF (D : ValueDist) (n : ℕ) (y : ℝ) : ℝ :=
  n * D.F y ^ (n - 1) * D.f y

/-- Krishna, (C.3), p. 282: `f₂^{(n)}(y) = n (n-1) (1 - F(y)) F(y)^{n-2} f(y)`. -/
noncomputable def secondPDF (D : ValueDist) (n : ℕ) (y : ℝ) : ℝ :=
  n * (n - 1) * (1 - D.F y) * D.F y ^ (n - 2) * D.f y

/-- Krishna, p. 283: the joint density `n (n-1) f(y₁) f(y₂) F(y₂)^{n-2}` of `(Y₁, Y₂)` if
`y₁ ≥ y₂`, and `0` otherwise. -/
noncomputable def topPairPDF (D : ValueDist) (n : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  if y₂ ≤ y₁ then n * (n - 1) * D.f y₁ * D.f y₂ * D.F y₂ ^ (n - 2) else 0

/-- Krishna, p. 283: the density `(n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` of `Y₂` given `Y₁ = y` if
`y ≥ z`, and `0` otherwise. -/
noncomputable def secondCondPDF (D : ValueDist) (n : ℕ) (y z : ℝ) : ℝ :=
  if z ≤ y then (n - 1) * D.f z * D.F z ^ (n - 2) / D.F y ^ (n - 1) else 0

/-- The density of `Y₁` is measurable. -/
theorem measurable_highestPDF (D : ValueDist) (n : ℕ) : Measurable (highestPDF D n) :=
  (measurable_const.mul ((orderStat_F_mono D).measurable.pow_const _)).mul
    (orderStat_measurable_f D)

/-- The density of `Y₂` is measurable. -/
theorem measurable_secondPDF (D : ValueDist) (n : ℕ) : Measurable (secondPDF D n) :=
  ((measurable_const.mul (measurable_const.sub (orderStat_F_mono D).measurable)).mul
    ((orderStat_F_mono D).measurable.pow_const _)).mul (orderStat_measurable_f D)

/-- The density of `Y₁` is nonnegative. -/
theorem highestPDF_nonneg (D : ValueDist) (n : ℕ) (y : ℝ) : 0 ≤ highestPDF D n y :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (orderStat_F_nonneg D y) _))
    (D.f_nonneg y)

/-- The density of `Y₂` is nonnegative. -/
theorem secondPDF_nonneg (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : 0 ≤ secondPDF D n y := by
  have h1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1)
    (sub_nonneg.2 (orderStat_F_le_one D y))) (pow_nonneg (orderStat_F_nonneg D y) _))
    (D.f_nonneg y)

/-- **(C.4)** (Krishna, p. 282): `f₂^{(n)}(y) = n f₁^{(n-1)}(y) - (n-1) f₁^{(n)}(y)`. -/
theorem equation_C_4 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    secondPDF D n y = n * highestPDF D (n - 1) y - (n - 1) * highestPDF D n y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : m + 2 - 2 = m := by omega
  simp only [secondPDF, highestPDF, h1, h2, h3, pow_succ]
  push_cast
  ring

/-- **(C.5)** (Krishna, p. 282): `f₂^{(n)}(y) = n (1 - F(y)) f₁^{(n-1)}(y)`. -/
theorem equation_C_5 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    secondPDF D n y = n * (1 - D.F y) * highestPDF D (n - 1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : m + 2 - 2 = m := by omega
  simp only [secondPDF, highestPDF, h1, h2, h3]
  push_cast
  ring

/-! ### They are densities -/

/-- **Density of `Y₁`** (Krishna, p. 281): the law of the highest of `n ≥ 1` independent draws from
`F` has density `n F(y)^{n-1} f(y)`. -/
theorem claim_C_c (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) :
    orderStatLaw D.law n 1 = volume.withDensity fun y => ENNReal.ofReal (highestPDF D n y) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hF := (orderStat_F_mono D).measurable
  have hm : Measurable fun y => (n : ENNReal) * ENNReal.ofReal (D.F y) ^ (n - 1) :=
    measurable_const.mul (hF.ennreal_ofReal.pow_const _)
  rw [orderStatLaw_one _ hn]
  simp only [orderStat_law_Iic]
  rw [ValueDist.law, ← withDensity_mul _ (orderStat_measurable_f D).ennreal_ofReal hm]
  congr 1
  funext y
  rw [Pi.mul_apply, highestPDF, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (orderStat_F_nonneg D y) _)), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (orderStat_F_nonneg D y), ENNReal.ofReal_natCast, mul_comm]

/-- **(C.3)** (Krishna, p. 282): the law of the second-highest of `n ≥ 2` independent draws from
`F` has density `n (n-1) (1 - F(y)) F(y)^{n-2} f(y)`. -/
theorem equation_C_3 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) :
    orderStatLaw D.law n 2 = volume.withDensity fun y => ENNReal.ofReal (secondPDF D n y) := by
  have := D.isProbabilityMeasure_law
  have := isProbabilityMeasure_orderStatLaw D.law n 1
  have hadd := orderStatLaw_two_add D.law hn
  have hdens : (volume.withDensity fun y => ENNReal.ofReal (secondPDF D n y)) +
      ((n - 1 : ℕ) : ENNReal) • orderStatLaw D.law n 1 =
        (n : ENNReal) • orderStatLaw D.law (n - 1) 1 := by
    rw [claim_C_c D (by omega), claim_C_c D (by omega),
      ← withDensity_smul _ (measurable_highestPDF D n).ennreal_ofReal,
      ← withDensity_smul _ (measurable_highestPDF D (n - 1)).ennreal_ofReal,
      ← withDensity_add_left (measurable_secondPDF D n).ennreal_ofReal]
    congr 1
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (secondPDF_nonneg D (by omega) y) (mul_nonneg (by positivity) (highestPDF_nonneg D n y)),
      equation_C_4 D hn, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  refine Measure.ext fun s hs => ?_
  have h := congrArg (fun P => P s) (hadd.trans hdens.symm)
  simp only [Measure.add_apply] at h
  exact (ENNReal.add_left_inj (by
    rw [Measure.smul_apply, smul_eq_mul]; finiteness)).1 h

/-- Expectations of functions of `Y₁` are integrals against the density `n F^{n-1} f`. -/
theorem integral_orderStat_one_eq (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h1 : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (orderStat 1 x) ∂(Measure.pi fun _ : ι => D.law) = ∫ y, highestPDF D n y * φ y := by
  have := D.isProbabilityMeasure_law
  rw [← integral_map (measurable_orderStat 1).aemeasurable hφ.aestronglyMeasurable,
    map_orderStat_pi _ hn, claim_C_c D h1, integral_withDensity_eq_integral_toReal_smul
      (measurable_highestPDF D n).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (highestPDF_nonneg D n _), smul_eq_mul]

/-- Expectations of functions of `Y₂` are integrals against the density (C.3). -/
theorem integral_orderStat_two_eq (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (orderStat 2 x) ∂(Measure.pi fun _ : ι => D.law) = ∫ y, secondPDF D n y * φ y := by
  have := D.isProbabilityMeasure_law
  rw [← integral_map (measurable_orderStat 2).aemeasurable hφ.aestronglyMeasurable,
    map_orderStat_pi _ hn, equation_C_3 D h2, integral_withDensity_eq_integral_toReal_smul
      (measurable_secondPDF D n).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (secondPDF_nonneg D (one_le_two.trans h2) _), smul_eq_mul]

/-- **Expectations** (Krishna, p. 282): if `E[X]` is finite,
`E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`. -/
theorem claim_C_d (D : ValueDist) (hD : Integrable fun x => x * D.f x) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, orderStat 2 x ∂(Measure.pi fun _ => D.law) =
      n * ∫ x : Fin (n - 1) → ℝ, orderStat 1 x ∂(Measure.pi fun _ => D.law) -
        (n - 1) * ∫ x : Fin n → ℝ, orderStat 1 x ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  refine integral_orderStat_two ?_ hn
  rw [ValueDist.law, integrable_withDensity_iff (orderStat_measurable_f D).ennreal_ofReal (by simp)]
  simpa only [ENNReal.toReal_ofReal (D.f_nonneg _)] using hD

/-- If `ω` is finite, the mean is finite. -/
theorem orderStat_integrable_mean (D : ValueDist) (h : D.ω ≠ ⊤) :
    Integrable fun x => x * D.f x := by
  have hbot : D.ω ≠ ⊥ := (EReal.bot_lt_zero.trans D.ω_pos).ne'
  refine (D.f_int.const_mul D.ω.toReal).mono'
    (measurable_id.mul (orderStat_measurable_f D)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖x * D.f x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (D.f_nonneg x)]
  by_cases hx : x < 0 ∨ D.ω < (x : EReal)
  · rw [D.f_zero x hx]; simp
  · rw [not_or, not_lt, not_lt] at hx
    refine mul_le_mul_of_nonneg_right ?_ (D.f_nonneg x)
    rw [abs_of_nonneg hx.1, ← EReal.coe_le_coe_iff, EReal.coe_toReal h hbot]
    exact hx.2

/-- The joint density of `(Y₁, Y₂)` is measurable. -/
theorem measurable_topPairPDF (D : ValueDist) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => topPairPDF D n p.1 p.2 := by
  have hf := orderStat_measurable_f D
  have hF := (orderStat_F_mono D).measurable
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact ((measurable_const.mul (hf.comp measurable_fst)).mul (hf.comp measurable_snd)).mul
    ((hF.comp measurable_snd).pow_const _)

/-- **Joint density of `(Y₁, Y₂)`** (Krishna, p. 283): the law of the two highest of `n ≥ 2`
independent draws has density `n (n-1) f(y₁) f(y₂) F(y₂)^{n-2}` on `y₁ ≥ y₂`. -/
theorem claim_C_f (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    (Measure.pi fun _ : ι => D.law).map (fun x => (orderStat 1 x, orderStat 2 x)) =
      volume.withDensity fun p : ℝ × ℝ => ENNReal.ofReal (topPairPDF D n p.1 p.2) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hm : Measurable fun x : ι → ℝ => (orderStat 1 x, orderStat 2 x) :=
    (measurable_orderStat 1).prodMk (measurable_orderStat 2)
  have hf := orderStat_measurable_f D
  refine Measure.ext fun s hs => ?_
  have hg : Measurable (s.indicator fun _ : ℝ × ℝ => (1 : ENNReal)) :=
    measurable_const.indicator hs
  have h12 := lintegral_orderStat_one_two D.law hn h2 hg
  rw [← lintegral_map hg hm, lintegral_indicator_const hs, one_mul] at h12
  have hinner : ∀ y, Measurable fun z => s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z) :=
    fun y => hg.comp measurable_prodMk_left
  rw [h12, withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_topPairPDF D n).ennreal_ofReal.indicator hs).aemeasurable]
  have hin : Measurable fun y => ∫⁻ z in Set.Iio y,
      s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z) ∂(orderStatLaw D.law (n - 1) 1) := by
    have := isProbabilityMeasure_orderStatLaw D.law (n - 1) 1
    simp only [← lintegral_indicator measurableSet_Iio]
    have hB : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    exact (hg.indicator hB).lintegral_prod_right'
  rw [orderStat_lintegral_law D hin, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_indicator measurableSet_Iio, claim_C_c D (by omega : 1 ≤ n - 1),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_highestPDF D (n - 1)).ennreal_ofReal
      ((hinner y).indicator measurableSet_Iio),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with z hz
  rw [Pi.mul_apply]
  by_cases hs' : (y, z) ∈ s
  · rw [Set.indicator_of_mem hs']
    rcases lt_or_ge z y with hzy | hzy
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hzy), Set.indicator_of_mem hs', mul_one,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (D.f_nonneg y),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [highestPDF, topPairPDF, hzy.le, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ n)]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (by simpa using hzy)]
      have : ¬ z ≤ y := fun h => hz (le_antisymm h hzy)
      simp [topPairPDF, this]
  · rw [Set.indicator_of_notMem hs']
    have : (Set.Iio y).indicator
        (fun z => s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z)) z = 0 := by
      by_cases hzy : z ∈ Set.Iio y
      · rw [Set.indicator_of_mem hzy, Set.indicator_of_notMem hs']
      · rw [Set.indicator_of_notMem hzy]
    rw [this]
    simp

/-! ### Conditional densities -/

/-- Krishna, p. 283: the ratio of the joint density of `(Y₁, Y₂)` and the density of `Y₁`, where
the latter is positive. -/
theorem claim_C_e (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : highestPDF D n y ≠ 0)
    (z : ℝ) : topPairPDF D n y z / highestPDF D n y = secondCondPDF D n y z := by
  have hf : D.f y ≠ 0 := fun h => hy (by simp [highestPDF, h])
  have hF : D.F y ≠ 0 := fun h => hy (by
    have : n - 1 ≠ 0 := by omega
    simp [highestPDF, h, this])
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold topPairPDF highestPDF secondCondPDF
  split_ifs
  · field_simp
  · simp

/-- **Density of `Y₁^{(n-1)}` conditional on `Y₁^{(n-1)} < y`** (Krishna, p. 283): it is
`(n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` for `z ≤ y`, whenever `F(y) > 0`. -/
theorem claim_C_g (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < D.F y) :
    ProbabilityTheory.cond (orderStatLaw D.law (n - 1) 1) (Set.Iio y) =
      volume.withDensity fun z => ENNReal.ofReal (secondCondPDF D n y z) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hpow : 0 < D.F y ^ (n - 1) := pow_pos hy _
  have hmc : Measurable fun z => ENNReal.ofReal (highestPDF D (n - 1) z) :=
    (measurable_highestPDF D (n - 1)).ennreal_ofReal
  refine Measure.ext fun s hs => ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio, orderStatLaw_one_Iio _ (by omega),
    orderStat_law_Iic, ← ENNReal.ofReal_pow hy.le, claim_C_c D (by omega),
    withDensity_apply _ (measurableSet_Iio.inter hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurableSet_Iio.inter hs), ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ (by simp [hpow]), ← ENNReal.ofReal_inv_of_pos hpow]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with z hz
  by_cases hs' : z ∈ s
  · rw [Set.indicator_of_mem hs']
    rcases lt_or_ge z y with hzy | hzy
    · rw [Set.indicator_of_mem (s := Set.Iio y ∩ s) ⟨hzy, hs'⟩,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hpow.le)]
      congr 1
      have : n - 1 - 1 = n - 2 := by omega
      simp only [highestPDF, secondCondPDF, hzy.le, ↓reduceIte, this,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 hzy))]
      have : ¬ z ≤ y := fun h => hz (le_antisymm h hzy)
      simp [secondCondPDF, this]
  · rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem fun h => hs' h.2, mul_zero]

/-- The density of `Y₁` is positive at almost every value of `Y₁`. -/
theorem ae_highestPDF_pos (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw D.law n 1), 0 < highestPDF D n y := by
  rw [claim_C_c D hn, ae_withDensity_iff (measurable_highestPDF D n).ennreal_ofReal]
  exact Filter.Eventually.of_forall fun y hy => not_le.1 fun h => hy (ENNReal.ofReal_of_nonpos h)

/-- **(C.6)** (Krishna, p. 283). For almost every value `y` of `Y₁^{(n)}`, the conditional law of
`Y₂^{(n)}` given `Y₁^{(n)} = y`

* is the law of `Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`, and
* has the density `f_{1,2}^{(n)}(y, z) / f₁^{(n)}(y) = (n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` for
  `z ≤ y`, and `0` otherwise. -/
theorem equation_C_6 (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw D.law n 1),
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1)
          (Measure.pi fun _ : ι => D.law) y =
        ProbabilityTheory.cond (orderStatLaw D.law (n - 1) 1) (Set.Iio y) ∧
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1)
          (Measure.pi fun _ : ι => D.law) y =
        volume.withDensity (fun z => ENNReal.ofReal (secondCondPDF D n y z)) ∧
      ∀ z, topPairPDF D n y z / highestPDF D n y = secondCondPDF D n y z := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  filter_upwards [condDistrib_orderStat_two D.law hn h2, ae_highestPDF_pos D (by omega)]
    with y hy hpos
  have hF : 0 < D.F y := by
    refine (orderStat_F_nonneg D y).lt_of_ne fun h => hpos.ne' ?_
    have : n - 1 ≠ 0 := by omega
    simp [highestPDF, ← h, this]
  exact ⟨hy, hy.trans (claim_C_g D h2 hF), claim_C_e D h2 hpos.ne'⟩

end Krishna.Foundations
