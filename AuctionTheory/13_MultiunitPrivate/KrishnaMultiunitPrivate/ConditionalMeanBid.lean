/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Bidding the conditional expectation

Analytic part of Krishna, *Auction Theory*, §13.5.2 (p. 200). `L` is the distribution of a
nonnegative random variable `Y` without mass points (the value to be defeated), and
`conditionalMean L x = E[Y | Y < x]`.

* `conditionalMean_mem`, `conditionalMean_mono`, `conditionalMean_lt`: the bid is between `0` and
  the value, and increasing.
* `conditionalMean_optimal`: if the bid to be defeated is `E[Y | Y < y]` at `Y = y`, then no bid
  gives more than `E[(x - Y)^+]` to a bidder with the value `x`, and `conditionalMean L x` gives
  this.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory

variable {L : Measure ℝ} [IsProbabilityMeasure L]

/-- `E[Y | Y < x]` for a random variable `Y` with the distribution `L` (and `0` if `P(Y < x) = 0`).
-/
noncomputable def conditionalMean (L : Measure ℝ) (x : ℝ) : ℝ :=
  (∫ y in Set.Iio x, y ∂L) / L.real (Set.Iio x)

omit [IsProbabilityMeasure L] in
/-- If every initial segment that ends in `A` has at most the probability `c`, so has `A`. -/
theorem measure_le_of_initial [NullSingletonClass L] {A : Set ℝ} {c : ENNReal}
    (hdown : ∀ s ∈ A, ∀ r ≤ s, r ∈ A) (h : ∀ s ∈ A, L (Set.Iio s) ≤ c) : L A ≤ c := by
  by_cases hm : ∃ m ∈ A, ∀ s ∈ A, s ≤ m
  · obtain ⟨m, hmA, hmax⟩ := hm
    calc L A ≤ L (Set.Iic m) := measure_mono hmax
      _ = L (Set.Iio m) := measure_congr Iio_ae_eq_Iic.symm
      _ ≤ c := h m hmA
  · push Not at hm
    have h1 : A ⊆ ⋃ q : {q : ℚ // (q : ℝ) ∈ A}, Set.Iio ((q : ℚ) : ℝ) := fun s hs => by
      obtain ⟨u, hu, hsu⟩ := hm s hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsu
      exact Set.mem_iUnion.2 ⟨⟨q, hdown u hu _ hq2.le⟩, hq1⟩
    refine (measure_mono h1).trans ?_
    rw [Directed.measure_iUnion (Monotone.directed_le fun q r hqr => Set.Iio_subset_Iio (by
      exact_mod_cast hqr))]
    exact iSup_le fun q => h _ q.2

omit [IsProbabilityMeasure L] in
/-- Almost surely `Y` is not in the interior or at the left end of an interval of probability zero.
-/
theorem ae_interval_pos [NullSingletonClass L] :
    ∀ᵐ y ∂L, ∀ x, y < x → 0 < L (Set.Ico y x) := by
  have h1 : ∀ q : ℚ, ∀ᵐ y : ℝ ∂L, y < (q : ℝ) → 0 < L (Set.Ico y (q : ℝ)) := fun q => by
    set E : Set ℝ := {y | y < q ∧ L (Set.Ico y q) = 0} with hE
    have h2 : E ⊆ {sInf E} ∪ ⋃ r : {r : ℚ // L (Set.Ico (r : ℝ) (q : ℝ)) = 0},
        Set.Ico ((r : ℚ) : ℝ) q := fun y hy => by
      by_cases h3 : ∃ e ∈ E, e < y
      · obtain ⟨e, he, hey⟩ := h3
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hey
        exact Or.inr (Set.mem_iUnion.2 ⟨⟨r, measure_mono_null
          (Set.Ico_subset_Ico_left hr1.le) he.2⟩, hr2.le, hy.1⟩)
      · push Not at h3
        exact Or.inl (IsLeast.csInf_eq ⟨hy, h3⟩).symm
    have h3 : L E = 0 := measure_mono_null h2
      (measure_union_null (measure_singleton _) (measure_iUnion_null fun r => r.2))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with y hy hyq
    exact pos_iff_ne_zero.2 fun h0 => hy ⟨hyq, h0⟩
  filter_upwards [ae_all_iff.2 h1] with y hy x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
  exact (hy q hq1).trans_le (measure_mono (Set.Ico_subset_Ico_right hq2.le))

variable (h0 : ∀ᵐ y ∂L, 0 ≤ y)

include h0

theorem integrableOn_below (x : ℝ) : IntegrableOn (fun y => y) (Set.Iio x) L := by
  refine Integrable.of_bound aestronglyMeasurable_id |x| ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae h0] with y hy hy0
  have hy' : y < x := hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy0]
  exact hy'.le.trans (le_abs_self x)

omit h0 in
/-- The product of `P(Y < x)` and the conditional expectation is `E[Y; Y < x]`. -/
theorem conditionalMean_mul (x : ℝ) :
    L.real (Set.Iio x) * conditionalMean L x = ∫ y in Set.Iio x, y ∂L := by
  rcases eq_or_ne (L.real (Set.Iio x)) 0 with h | h
  · rw [h, zero_mul]
    rw [measureReal_eq_zero_iff] at h
    rw [Measure.restrict_eq_zero.2 h, integral_zero_measure]
  · exact mul_div_cancel₀ _ h

theorem conditionalMean_mem {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ conditionalMean L x ∧ conditionalMean L x ≤ x := by
  have h1 : 0 ≤ ∫ y in Set.Iio x, y ∂L := integral_nonneg_of_ae (ae_restrict_of_ae h0)
  refine ⟨div_nonneg h1 measureReal_nonneg, div_le_of_le_mul₀ measureReal_nonneg hx ?_⟩
  have h2 := setIntegral_mono_on (integrableOn_below h0 x)
    (integrableOn_const (C := x) (s := Set.Iio x) (measure_ne_top L _)) measurableSet_Iio
    fun y (hy : y < x) => hy.le
  rw [setIntegral_const, smul_eq_mul] at h2
  linarith

/-- The contribution of the values between `y` and `x`. -/
theorem conditionalMean_split {x y : ℝ} (hyx : y ≤ x) :
    L.real (Set.Iio x) * conditionalMean L x = L.real (Set.Iio y) * conditionalMean L y +
      ∫ z in Set.Ico y x, z ∂L ∧
        L.real (Set.Iio x) = L.real (Set.Iio y) + L.real (Set.Ico y x) := by
  have hd : Disjoint (Set.Iio y) (Set.Ico y x) :=
    Set.disjoint_left.2 fun z (h1 : z < y) h2 => absurd h2.1 (not_le.2 h1)
  have hu : Set.Iio x = Set.Iio y ∪ Set.Ico y x := (Set.Iio_union_Ico_eq_Iio hyx).symm
  constructor
  · rw [conditionalMean_mul, conditionalMean_mul, ← setIntegral_union hd measurableSet_Ico
      (integrableOn_below h0 y) ((integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self), ← hu]
  · rw [← measureReal_union hd measurableSet_Ico, ← hu]

theorem conditionalMean_mono_aux {x y : ℝ} :
    y * L.real (Set.Ico y x) ≤ ∫ z in Set.Ico y x, z ∂L ∧
      ((L {y} = 0 ∧ 0 < L (Set.Ico y x)) →
        y * L.real (Set.Ico y x) < ∫ z in Set.Ico y x, z ∂L) := by
  have hi : IntegrableOn (fun z => z) (Set.Ico y x) L :=
    (integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self
  have hc : IntegrableOn (fun _ => y) (Set.Ico y x) L := integrableOn_const (measure_ne_top L _)
  have h1 : ∫ z in Set.Ico y x, (z - y) ∂L =
      (∫ z in Set.Ico y x, z ∂L) - y * L.real (Set.Ico y x) := by
    rw [integral_sub hi hc, setIntegral_const, smul_eq_mul, mul_comm y]
  have hnn : ∀ᵐ z ∂(L.restrict (Set.Ico y x)), 0 ≤ z - y := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz using sub_nonneg.2 hz.1
  have h2 : 0 ≤ ∫ z in Set.Ico y x, (z - y) ∂L := integral_nonneg_of_ae hnn
  refine ⟨by linarith, fun h => ?_⟩
  have h3 : 0 < ∫ z in Set.Ico y x, (z - y) ∂L := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hi.sub hc)]
    rw [Measure.restrict_apply' measurableSet_Ico]
    refine h.2.trans_le ?_
    rw [← measure_sdiff_null h.1]
    exact measure_mono fun z hz => ⟨fun h4 => hz.2 (sub_eq_zero.1 h4), hz.1⟩
  linarith

/-- The conditional expectation increases with `x`. -/
theorem conditionalMean_mono {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    conditionalMean L y ≤ conditionalMean L x := by
  obtain ⟨h1, h2⟩ := conditionalMean_split h0 hyx
  have h3 := (conditionalMean_mono_aux (x := x) (y := y) h0).1
  have h4 := (conditionalMean_mem h0 hy).2
  have h5 : (0 : ℝ) ≤ L.real (Set.Ico y x) := measureReal_nonneg
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rcases (measureReal_nonneg (μ := L) (s := Set.Iio x)).eq_or_lt with h7 | h7
  · have h8 : (0 : ℝ) ≤ L.real (Set.Iio y) := measureReal_nonneg
    have h9 : L.real (Set.Iio y) = 0 := by linarith
    rw [conditionalMean, conditionalMean, h9, ← h7, div_zero, div_zero]
  · refine le_of_mul_le_mul_left ?_ h7
    rw [h1, h2]
    linarith

/-- It is strictly larger if `Y` has positive probability between `y` and `x`. -/
theorem conditionalMean_lt [NullSingletonClass L] {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hpos : 0 < L (Set.Ico y x)) : conditionalMean L y < conditionalMean L x := by
  obtain ⟨h1, h2⟩ := conditionalMean_split h0 hyx
  have h3 := (conditionalMean_mono_aux (x := x) (y := y) h0).2 ⟨measure_singleton _, hpos⟩
  have h5 : (0 : ℝ) < L.real (Set.Ico y x) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have h6 := mul_le_mul_of_nonneg_right (conditionalMean_mem h0 hy).2 h5.le
  have h7 : 0 < L.real (Set.Iio x) := by
    linarith [measureReal_nonneg (μ := L) (s := Set.Iio y)]
  refine lt_of_mul_lt_mul_left ?_ h7.le
  rw [h1, h2]
  linarith

/-- A bidder with the value `x` who has to defeat the bid `conditionalMean L Y` cannot do better
than to bid `conditionalMean L x`: for every bid `b`, even if all ties are won,
`P(conditionalMean L Y ≤ b) (x - b) ≤ P(Y < x) (x - conditionalMean L x)`. -/
theorem conditionalMean_optimal [NullSingletonClass L] {x b : ℝ} (hx : 0 ≤ x) (hbx : b ≤ x) :
    L.real {y | 0 ≤ y ∧ conditionalMean L y ≤ b} * (x - b) ≤
      L.real (Set.Iio x) * (x - conditionalMean L x) := by
  have hR : 0 ≤ L.real (Set.Iio x) * (x - conditionalMean L x) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.2 (conditionalMean_mem h0 hx).2)
  rcases hbx.eq_or_lt with h | h
  · rw [h, sub_self, mul_zero]; exact hR
  have hd : 0 < x - b := sub_pos.2 h
  rw [← le_div_iff₀ hd]
  set c := L.real (Set.Iio x) * (x - conditionalMean L x) / (x - b) with hc
  have hc0 : 0 ≤ c := div_nonneg hR hd.le
  set A : Set ℝ := {y | conditionalMean L (max y 0) ≤ b} with hA
  have h1 : ∀ s ∈ A, L (Set.Iio s) ≤ ENNReal.ofReal c := fun s hs => by
    rw [← ofReal_measureReal (measure_ne_top L _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total s 0 with hs0 | hs0
    · have : L (Set.Iio s) = 0 := measure_mono_null (t := {y | ¬ 0 ≤ y})
        (fun y (hy : y < s) h' => absurd (hy.trans_le hs0) (not_lt.2 h')) (ae_iff.1 h0)
      rw [measureReal_def, this]
      exact hc0
    have hs' : conditionalMean L s ≤ b := by
      have h2 : conditionalMean L (max s 0) ≤ b := hs
      rwa [max_eq_left hs0] at h2
    rw [hc, le_div_iff₀ hd]
    have h3 := mul_le_mul_of_nonneg_left hs' (measureReal_nonneg (μ := L) (s := Set.Iio s))
    rcases le_total s x with hsx | hsx
    · obtain ⟨e1, e2⟩ := conditionalMean_split h0 hsx
      have e3 : ∫ z in Set.Ico s x, z ∂L ≤ L.real (Set.Ico s x) * x := by
        have := setIntegral_mono_on ((integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self)
          (integrableOn_const (C := x) (s := Set.Ico s x) (measure_ne_top L _)) measurableSet_Ico
          fun y hy => hy.2.le
        rwa [setIntegral_const, smul_eq_mul] at this
      have e4 := conditionalMean_mem h0 hs0
      have e5 : L.real (Set.Iio s) * (x - conditionalMean L s) ≤
          L.real (Set.Iio x) * (x - conditionalMean L x) := by
        rw [mul_sub, mul_sub, e1, e2]; linarith
      by_cases hb : conditionalMean L s ≤ b
      · exact (mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg).trans e5
      · exact absurd hs' hb
    · obtain ⟨e1, e2⟩ := conditionalMean_split h0 hsx
      have e3 := (conditionalMean_mono_aux (x := s) (y := x) h0).1
      rw [mul_sub, mul_sub]
      rw [e1] at h3
      have e4 : L.real (Set.Iio s) * x = L.real (Set.Iio x) * x + x * L.real (Set.Ico x s) := by
        rw [e2]; ring
      linarith
  have h2 := measure_le_of_initial (L := L) (A := A) (fun s hs r hr =>
    (conditionalMean_mono h0 (le_max_right _ _) (max_le_max hr le_rfl)).trans hs) h1
  have h3 : L.real {y | 0 ≤ y ∧ conditionalMean L y ≤ b} ≤ L.real A :=
    measureReal_mono fun y hy => by
      change conditionalMean L (max y 0) ≤ b
      rw [max_eq_left hy.1]; exact hy.2
  exact h3.trans (ENNReal.toReal_le_of_le_ofReal hc0 h2)

end Krishna.MultiunitPrivate
