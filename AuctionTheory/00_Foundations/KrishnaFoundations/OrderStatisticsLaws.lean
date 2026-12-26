/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatistics
import KrishnaFoundations.ProductMeasures
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ConditionalProbability

/-!
# Order statistics: densities, the joint law of the two highest, and conditional laws

Krishna, *Auction Theory*, Appendix C, pp. 281-283.

For draws from a law without atoms the highest value is attained once, and conditional on bidder
`i` having it, the others' values are independent draws restricted to lie below. This gives the
joint law of `(Y₁, Y₂)` for any law without atoms (`lintegral_orderStat_one_two`), and from it

* the densities of `Y₁` and `Y₂`, (C.3), (C.4) and (C.5) (`map` of the product measure equals
  `volume.withDensity`), and `E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`;
* the joint density of `(Y₁, Y₂)`;
* (C.6): the regular conditional law of `Y₂^{(n)}` given `Y₁^{(n)} = y` is the law of
  `Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`, with the density printed in the book.

The identity between expectations needs a finite mean, which the book leaves implicit; the
version `lintegral_orderStat_two` for nonnegative functions does not.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-! ### Draws from a law without atoms -/

/-- If ties have probability zero, exactly one member of the family is highest, so an
expectation splits according to who is highest. -/
theorem lintegral_eq_sum_strictMax [Nonempty ι] {P : Measure (ι → ℝ)}
    (hP : ∀ i j, i ≠ j → ∀ᵐ x ∂P, x i ≠ x j) {h : (ι → ℝ) → ENNReal} (hh : Measurable h) :
    ∫⁻ x, h x ∂P =
      ∑ i, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator h x ∂P := by
  have hmeas : ∀ i, MeasurableSet {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} := by
    intro i
    have : {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} =
        ⋂ j, ⋂ (_ : j ≠ i), {x : ι → ℝ | x j < x i} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  rw [← lintegral_finsetSum _ fun i _ => hh.indicator (hmeas i)]
  refine lintegral_congr_ae ?_
  have hall : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · filter_upwards [hP i j hij] with x hx _ using hx
  filter_upwards [hall] with x hx
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hlt : ∀ j, j ≠ i → x j < x i := fun j hj =>
    lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hx j i hj)
  rw [Finset.sum_eq_single i]
  · exact (Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hlt h).symm
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hmem => ?_) h
    exact lt_asymm (hlt j hj) (hmem i hj.symm)
  · exact fun h => absurd (Finset.mem_univ i) h

/-- For independent draws from a law without atoms, the highest value is `n` times the draw of
one bidder on the event that the others' draws are lower. -/
theorem lintegral_orderStat_one (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : Fintype.card ι = n) (h1 : 1 ≤ n) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g (orderStat 1 x) ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, (n * μ (Set.Iic y) ^ (n - 1)) * g y ∂μ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine (lintegral_eq_sum_strictMax (fun i j hij => ae_ne_of_ne (fun _ => μ) hij)
    (hg.comp (measurable_orderStat 1))).trans ?_
  have hterm : ∀ i : ι, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
      (g ∘ orderStat 1) x ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, μ (Set.Iic y) ^ (n - 1) * g y ∂μ := by
    intro i
    have hB : MeasurableSet {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1} := by
      have : {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1} =
          ⋂ j, {p : ℝ × ({j // j ≠ i} → ℝ) | p.2 j < p.1} := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
    have hsplit := lintegral_own_others (fun _ : ι => μ) i
      (h := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator fun p => g p.1)
      ((hg.comp measurable_fst).indicator hB)
    have hcongr : ∀ x : ι → ℝ, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
        (g ∘ orderStat 1) x = {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator
          (fun p => g p.1) (x i, fun j : {j // j ≠ i} => x j) := by
      intro x
      by_cases hx : ∀ j, j ≠ i → x j < x i
      · rw [Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_mem (s := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1})
            (fun j => hx j j.2), Function.comp_apply, orderStat_one_eq_of_forall_le (i := i)]
        intro j
        rcases eq_or_ne j i with rfl | hj
        · exact le_rfl
        · exact (hx j hj).le
      · rw [Set.indicator_of_notMem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_notMem (s := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1})]
        exact fun h => hx fun j hj => h ⟨j, hj⟩
    simp only [hcongr]
    rw [hsplit]
    refine lintegral_congr fun y => ?_
    have hset : ∀ z : {j // j ≠ i} → ℝ,
        {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator (fun p => g p.1) (y, z) =
          (Set.univ.pi fun _ => Set.Iio y).indicator (fun _ => g y) z := by
      intro z
      simp [Set.indicator]
    simp only [hset]
    rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Iio),
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, mul_comm]
    congr 2
    · exact measure_congr Iio_ae_eq_Iic
    · simp [hn]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  simp only [mul_assoc]

/-- **Joint law of `(Y₁, Y₂)`** for `n ≥ 2` independent draws from a law without atoms: one of the
`n` bidders draws `y₁`, and `y₂` is the highest of `n - 1` further draws, restricted to
`y₂ < y₁`. -/
theorem lintegral_orderStat_one_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n)
    {g : ℝ × ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g (orderStat 1 x, orderStat 2 x) ∂(Measure.pi fun _ : ι => μ) =
      n * ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂(orderStatLaw μ (n - 1) 1) ∂μ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine (lintegral_eq_sum_strictMax (fun i j hij => ae_ne_of_ne (fun _ => μ) hij)
    (hg.comp ((measurable_orderStat 1).prodMk (measurable_orderStat 2)))).trans ?_
  have hterm : ∀ i : ι, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
      (g ∘ fun x => (orderStat 1 x, orderStat 2 x)) x ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂(orderStatLaw μ (n - 1) 1) ∂μ := by
    intro i
    have hcard : Fintype.card {j // j ≠ i} = n - 1 := by simp [hn]
    have hne : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
    have hB : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hmap : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2) :=
      measurable_fst.prodMk ((measurable_orderStat 1).comp measurable_snd)
    have hsplit := lintegral_own_others (fun _ : ι => μ) i
      (h := ({p : ℝ × ℝ | p.2 < p.1}.indicator g) ∘
        fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2))
      ((hg.indicator hB).comp hmap)
    have hcongr : ∀ x : ι → ℝ, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
        (g ∘ fun x => (orderStat 1 x, orderStat 2 x)) x =
          (({p : ℝ × ℝ | p.2 < p.1}.indicator g) ∘
            fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2))
              (x i, fun j : {j // j ≠ i} => x j) := by
      intro x
      simp only [Function.comp_apply]
      by_cases hx : ∀ j, j ≠ i → x j < x i
      · have hle : ∀ j, x j ≤ x i := by
          intro j
          rcases eq_or_ne j i with rfl | hj
          · exact le_rfl
          · exact (hx j hj).le
        rw [Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_mem (s := {p : ℝ × ℝ | p.2 < p.1})
            ((orderStat_one_lt_iff (fun j : {j // j ≠ i} => x j) _).2 fun j => hx j j.2),
          Function.comp_apply, orderStat_one_eq_of_forall_le hle,
          orderStat_two_eq_of_forall_le hle (hn ▸ h2)]
      · rw [Set.indicator_of_notMem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_notMem (s := {p : ℝ × ℝ | p.2 < p.1})]
        exact fun h => hx fun j hj => (orderStat_one_lt_iff _ _).1 h ⟨j, hj⟩
    simp only [hcongr]
    rw [hsplit]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_indicator measurableSet_Iio, ← map_orderStat_pi μ hcard]
    have hgy : Measurable fun z => g (y, z) := hg.comp measurable_prodMk_left
    rw [lintegral_map (hgy.indicator measurableSet_Iio) (measurable_orderStat 1)]
    rfl
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]

/-- **Law of `Y₁`** for a law without atoms: density `n F(y)^{n-1}` with respect to the law of one
draw. -/
theorem orderStatLaw_one (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : 1 ≤ n) :
    orderStatLaw μ n 1 = μ.withDensity fun y => n * μ (Set.Iic y) ^ (n - 1) := by
  refine Measure.ext fun s hs => ?_
  have h := lintegral_orderStat_one μ (Fintype.card_fin n) hn
    (measurable_const.indicator hs : Measurable (s.indicator fun _ => (1 : ENNReal)))
  rw [← lintegral_map (measurable_const.indicator hs) (measurable_orderStat 1),
    lintegral_indicator_const hs, one_mul] at h
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine h.trans (lintegral_congr fun y => ?_)
  by_cases hy : y ∈ s <;> simp [hy]

/-- **Relation between sample sizes** (Krishna, p. 282), as an identity between measures and for any
probability measure: the law of `Y₂^{(n)}` plus `n - 1` times the law of `Y₁^{(n)}` is `n` times
the law of `Y₁^{(n-1)}`. -/
theorem orderStatLaw_two_add (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) :
    orderStatLaw μ n 2 + ((n - 1 : ℕ) : ENNReal) • orderStatLaw μ n 1 =
      (n : ENNReal) • orderStatLaw μ (n - 1) 1 := by
  have := isProbabilityMeasure_orderStatLaw μ n 1
  have := isProbabilityMeasure_orderStatLaw μ n 2
  have := isProbabilityMeasure_orderStatLaw μ (n - 1) 1
  have : IsFiniteMeasure (((n - 1 : ℕ) : ENNReal) • orderStatLaw μ n 1) :=
    Measure.smul_finite _ (by simp)
  refine Measure.ext_of_Iic _ _ fun y => ?_
  have h := orderStatCDF_two_eq_one μ hn y
  simp only [orderStatCDF, measureReal_def] at h
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, h, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Krishna, p. 282, for nonnegative functions and without any integrability assumption:
`E[g(Y₂^{(n)})] + (n-1) E[g(Y₁^{(n)})] = n E[g(Y₁^{(n-1)})]`. -/
theorem lintegral_orderStat_two (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x : Fin n → ℝ, g (orderStat 2 x) ∂(Measure.pi fun _ => μ) +
      ((n - 1 : ℕ) : ENNReal) * ∫⁻ x : Fin n → ℝ, g (orderStat 1 x) ∂(Measure.pi fun _ => μ) =
      n * ∫⁻ x : Fin (n - 1) → ℝ, g (orderStat 1 x) ∂(Measure.pi fun _ => μ) := by
  have h := congrArg (fun P => ∫⁻ y, g y ∂P) (orderStatLaw_two_add μ hn)
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, orderStatLaw,
    lintegral_map hg (measurable_orderStat _)] at h
  exact h

/-- Order statistics of draws with a finite mean have a finite mean. -/
theorem integrable_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (k : ℕ) :
    Integrable (fun x : ι → ℝ => orderStat k x) (Measure.pi fun _ => μ) := by
  by_cases h : 1 ≤ k ∧ k ≤ Fintype.card ι
  · have hsum : Integrable (fun x : ι → ℝ => ∑ i, |x i|) (Measure.pi fun _ => μ) := by
      refine integrable_finsetSum _ fun i _ => ?_
      exact ((measurePreserving_eval (fun _ : ι => μ) i).integrable_comp
        hμ.aestronglyMeasurable).2 hμ |>.abs
    refine hsum.mono' (measurable_orderStat k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, hi⟩ := exists_orderStat_eq h.1 h.2 x
    rw [hi, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · have hzero : (fun x : ι → ℝ => orderStat k x) = fun _ => 0 := by
      funext x
      rcases Nat.lt_or_ge k 1 with hk | hk
      · obtain rfl : k = 0 := by omega
        simp [orderStat]
      · have hk' : Fintype.card ι < k := not_le.1 fun h' => h ⟨hk, h'⟩
        have : {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k} = Set.univ :=
          Set.eq_univ_of_forall fun y => (Finset.card_le_univ _).trans_lt hk'
        rw [orderStat, this, Real.sInf_univ]
    rw [hzero]
    exact integrable_zero _ _ _

/-- Krishna, p. 282, for any probability measure with a finite mean:
`E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`. -/
theorem integral_orderStat_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, orderStat 2 x ∂(Measure.pi fun _ => μ) =
      n * ∫ x : Fin (n - 1) → ℝ, orderStat 1 x ∂(Measure.pi fun _ => μ) -
        (n - 1) * ∫ x : Fin n → ℝ, orderStat 1 x ∂(Measure.pi fun _ => μ) := by
  have hint : ∀ m k, Integrable (fun y => y) (orderStatLaw μ m k) := fun m k =>
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_orderStat k).aemeasurable).2 (integrable_orderStat hμ k)
  have hE : ∀ m k, ∫ y, y ∂(orderStatLaw μ m k) =
      ∫ x : Fin m → ℝ, orderStat k x ∂(Measure.pi fun _ => μ) := fun m k =>
    integral_map (measurable_orderStat k).aemeasurable measurable_id.aestronglyMeasurable
  have h := congrArg (fun P => ∫ y, y ∂P) (orderStatLaw_two_add μ hn)
  rw [integral_add_measure (hint n 2) ((hint n 1).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, hE, hE, hE, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul, Nat.cast_sub (by omega)] at h
  push_cast at h
  linarith

/-! ### The law of `Y₂` given `Y₁` -/

/-- The law `ν` conditional on the event that the variable is below `y`, as a function of `y`.
It is the zero measure if the event has probability zero. -/
noncomputable def condBelow (ν : Measure ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun y := ProbabilityTheory.cond ν (Set.Iio y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [ProbabilityTheory.cond_apply measurableSet_Iio]
    refine Measurable.mul (Measurable.inv ?_) ?_
    · exact Monotone.measurable fun a b hab => measure_mono (Set.Iio_subset_Iio hab)
    · exact Monotone.measurable fun a b hab =>
        measure_mono (Set.inter_subset_inter_left s (Set.Iio_subset_Iio hab))

/-- `condBelow ν y` is `ν` conditional on `(-∞, y)`. -/
theorem condBelow_apply (ν : Measure ℝ) (y : ℝ) :
    condBelow ν y = ProbabilityTheory.cond ν (Set.Iio y) := rfl

/-- `condBelow ν` is a finite kernel. -/
theorem isFiniteKernel_condBelow (ν : Measure ℝ) :
    ProbabilityTheory.IsFiniteKernel (condBelow ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
  rw [condBelow_apply, ProbabilityTheory.cond_apply measurableSet_Iio, Set.inter_univ]
  exact ENNReal.inv_mul_le_one _

/-- The probability that `n - 1` draws are all below `y`. -/
theorem orderStatLaw_one_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    orderStatLaw μ m 1 (Set.Iio y) = μ (Set.Iic y) ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio]
  have : (orderStat 1 : (Fin m → ℝ) → ℝ) ⁻¹' Set.Iio y = Set.univ.pi fun _ => Set.Iio y := by
    ext x
    simp [orderStat_one_lt_iff]
  rw [this, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    measure_congr Iio_ae_eq_Iic]

/-- **The law of `(Y₁, Y₂)` disintegrated**: `Y₁^{(n)}` has its own law, and given
`Y₁^{(n)} = y`, `Y₂^{(n)}` has the law of `Y₁^{(n-1)}` conditional on `Y₁^{(n-1)} < y`. -/
theorem map_orderStat_one_two_eq_compProd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    (Measure.pi fun _ : ι => μ).map (fun x => (orderStat 1 x, orderStat 2 x)) =
      ((Measure.pi fun _ : ι => μ).map (orderStat 1)).compProd
        (condBelow (orderStatLaw μ (n - 1) 1)) := by
  have := isFiniteKernel_condBelow (orderStatLaw μ (n - 1) 1)
  have := isProbabilityMeasure_orderStatLaw μ (n - 1) 1
  have hm : Measurable fun x : ι → ℝ => (orderStat 1 x, orderStat 2 x) :=
    (measurable_orderStat 1).prodMk (measurable_orderStat 2)
  refine Measure.ext fun s hs => ?_
  have h12 := lintegral_orderStat_one_two μ hn h2
    (measurable_const.indicator hs : Measurable (s.indicator fun _ => (1 : ENNReal)))
  rw [← lintegral_map (measurable_const.indicator hs) hm, lintegral_indicator_const hs,
    one_mul] at h12
  rw [h12, Measure.compProd_apply hs, lintegral_map
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) (measurable_orderStat 1),
    lintegral_orderStat_one μ hn (by omega)
      (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  have hsy : MeasurableSet (Prod.mk y ⁻¹' s) := measurable_prodMk_left hs
  have hleft : ∫⁻ z in Set.Iio y, s.indicator (fun _ => (1 : ENNReal)) (y, z)
      ∂(orderStatLaw μ (n - 1) 1) = orderStatLaw μ (n - 1) 1 (Set.Iio y ∩ Prod.mk y ⁻¹' s) := by
    have : ∀ z, s.indicator (fun _ => (1 : ENNReal)) (y, z) =
        (Prod.mk y ⁻¹' s).indicator (fun _ => (1 : ENNReal)) z := fun z => rfl
    simp only [this]
    rw [lintegral_indicator_const hsy, one_mul, Measure.restrict_apply hsy, Set.inter_comm]
  rw [hleft, condBelow_apply, ProbabilityTheory.cond_apply measurableSet_Iio,
    ← orderStatLaw_one_Iio μ (by omega : 1 ≤ n - 1) y, mul_assoc, ← mul_assoc _ _⁻¹]
  rcases eq_or_ne (orderStatLaw μ (n - 1) 1 (Set.Iio y)) 0 with h0 | h0
  · rw [measure_mono_null Set.inter_subset_left h0]
    simp
  · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- **(C.6)** (Krishna, p. 283), for any law without atoms. The regular conditional law of
`Y₂^{(n)}` given `Y₁^{(n)} = y` is, for almost every `y` in the law of `Y₁^{(n)}`, the law of
`Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`. -/
theorem condDistrib_orderStat_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw μ n 1),
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1) (Measure.pi fun _ : ι => μ) y =
        ProbabilityTheory.cond (orderStatLaw μ (n - 1) 1) (Set.Iio y) := by
  have := isFiniteKernel_condBelow (orderStatLaw μ (n - 1) 1)
  rw [← map_orderStat_pi μ hn]
  exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_orderStat 1).aemeasurable (measurable_orderStat 2).aemeasurable
    (map_orderStat_one_two_eq_compProd μ hn h2)

end Krishna.Foundations
