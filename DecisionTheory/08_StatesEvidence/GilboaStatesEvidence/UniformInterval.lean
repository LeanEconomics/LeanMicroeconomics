/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-!
# A confidence interval that knows better

Gilboa, Section 6.3.5 (pp. 68-69), the example of DeGroot. Two independent draws come from the
uniform law on an interval of length one with unknown midpoint `t`, and the interval between them
is used as a confidence interval for `t`. This module proves that

* the confidence level is one half for every `t`, and each of the two ways to miss has probability
  one quarter;
* if the draws are more than one half apart, the interval contains `t` for sure;
* given that the draws are at most `d ≤ 1/2` apart, the probability of a hit is `d / (2 - d)`, which
  is 1/1999 for `d = .001`.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

/-- The uniform law on the interval of length one with midpoint `t`. -/
noncomputable def unitWindow (t : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc (t - 1 / 2) (t + 1 / 2))

/-- The law of two independent draws. -/
noncomputable def twoDraws (t : ℝ) : Measure (ℝ × ℝ) := (unitWindow t).prod (unitWindow t)

theorem unitWindow_prod_real (t : ℝ) (A B : Set ℝ) :
    (twoDraws t).real (A ×ˢ B) = (unitWindow t).real A * (unitWindow t).real B := by
  unfold twoDraws unitWindow
  exact measureReal_prod_prod A B

theorem unitWindow_isProbability (t : ℝ) : IsProbabilityMeasure (unitWindow t) := by
  constructor
  rw [unitWindow, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem twoDraws_isProbability (t : ℝ) : IsProbabilityMeasure (twoDraws t) := by
  have := unitWindow_isProbability t
  rw [twoDraws]
  infer_instance

/-- The event that the interval between the two draws contains `t`. -/
def hitEvent (t : ℝ) : Set (ℝ × ℝ) := {x | t ∈ Set.Icc (min x.1 x.2) (max x.1 x.2)}

/-- The event that the two draws are at most `d` apart. -/
def closeEvent (d : ℝ) : Set (ℝ × ℝ) := {x | |x.1 - x.2| ≤ d}

theorem measurableSet_hitEvent (t : ℝ) : MeasurableSet (hitEvent t) :=
  (measurableSet_le (measurable_fst.min measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.max measurable_snd))

theorem measurableSet_closeEvent (d : ℝ) : MeasurableSet (closeEvent d) :=
  measurableSet_le (by fun_prop) measurable_const

theorem unitWindow_real (t : ℝ) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : a ≤ b)
    (h : A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) = Set.Ico a b ∨
      A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) = Set.Ioc a b) : (unitWindow t).real A = b - a := by
  rw [unitWindow, measureReal_restrict_apply hA]
  rcases h with h | h <;> rw [h, measureReal_def]
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  · rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- **The two ways to miss** (Gilboa, p. 68). The interval misses `t` exactly when both draws are
below `t` or both are above it, and each of these events has probability .25. -/
theorem claim_6_3_5_misses (t : ℝ) :
    (hitEvent t)ᶜ = Set.Iio t ×ˢ Set.Iio t ∪ Set.Ioi t ×ˢ Set.Ioi t ∧
      (twoDraws t).real (Set.Iio t ×ˢ Set.Iio t) = 0.25 ∧
      (twoDraws t).real (Set.Ioi t ×ˢ Set.Ioi t) = 0.25 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [hitEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, min_le_iff,
      le_max_iff, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_or,
      not_le]
    exact or_comm
  · rw [unitWindow_prod_real, unitWindow_real t measurableSet_Iio
      (a := t - 1 / 2) (b := t) (by linarith) (Or.inl ?_)]
    · norm_num
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
  · rw [unitWindow_prod_real, unitWindow_real t measurableSet_Ioi
      (a := t) (b := t + 1 / 2) (by linarith) (Or.inr ?_)]
    · norm_num
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith, h2⟩

/-- **The confidence level is 50%** (Gilboa, p. 68), whatever `t` is. -/
theorem claim_6_3_5_confidence_level (t : ℝ) : (twoDraws t).real (hitEvent t) = 0.5 := by
  have := twoDraws_isProbability t
  obtain ⟨h1, h2, h3⟩ := claim_6_3_5_misses t
  have h4 := probReal_compl_eq_one_sub (μ := twoDraws t) (measurableSet_hitEvent t)
  rw [h1, measureReal_union ?_ (measurableSet_Ioi.prod measurableSet_Ioi), h2, h3] at h4
  · norm_num at h4 ⊢
    linarith
  · refine Set.disjoint_left.2 fun x hx hy ↦ ?_
    exact lt_asymm (Set.mem_Iio.1 hx.1) (Set.mem_Ioi.1 hy.1)

theorem twoDraws_support (t : ℝ) :
    ∀ᵐ x ∂twoDraws t, x.1 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) ∧
      x.2 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) := by
  rw [twoDraws, unitWindow, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  exact hx

/-- **What the sample tells** (Gilboa, p. 68). If both draws are possible for `t` and the interval
misses `t`, the draws are less than one half apart. So draws further apart, like `0` and `0.6`,
reveal that `t` is in the interval; in this case `t` is in `[0.1, 0.5]`. -/
theorem claim_6_3_5_far_apart (t : ℝ) :
    (∀ x : ℝ × ℝ, x.1 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) → x.2 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) →
      x ∉ hitEvent t → |x.1 - x.2| < 1 / 2) ∧
      ((0 : ℝ) ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) → (0.6 : ℝ) ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) →
        t ∈ Set.Icc 0.1 0.5 ∧ (0, 0.6) ∈ hitEvent t) := by
  constructor
  · intro x h1 h2 h3
    rw [← Set.mem_compl_iff, (claim_6_3_5_misses t).1] at h3
    rw [abs_lt]
    rcases h3 with h3 | h3
    · have h4 := Set.mem_Iio.1 h3.1
      have h5 := Set.mem_Iio.1 h3.2
      constructor <;> linarith [h1.1, h2.1]
    · have h4 := Set.mem_Ioi.1 h3.1
      have h5 := Set.mem_Ioi.1 h3.2
      constructor <;> linarith [h1.2, h2.2]
  · intro h1 h2
    have h3 : 0.1 ≤ t := by
      have := h2.2
      norm_num at this ⊢
      linarith
    have h4 : t ≤ 0.5 := by
      have := h1.1
      norm_num at this ⊢
      linarith
    refine ⟨⟨h3, h4⟩, ?_⟩
    rw [hitEvent, Set.mem_ofPred_eq, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    constructor
    · norm_num at h3 ⊢
      linarith
    · norm_num at h4 ⊢
      linarith

/-- The triangle of pairs with `a ≤ x`, `y ≤ b` and `x + d ≤ y`. -/
theorem triangle_upper (a b d : ℝ) (h : a + d ≤ b) :
    volume.real {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} = (b - a - d) ^ 2 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (measurable_fst.add_const d) measurable_snd))
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2}) =
      (Set.Icc a (b - d)).indicator (fun x ↦ ENNReal.ofReal (b - d - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc a (b - d)
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} =
          Set.Ioc (x + d) b := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hx.1, h.2, h.1⟩⟩
      rw [this, Real.volume_Ioc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [this, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (Continuous.integrableOn_Icc (by fun_prop))
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by simpa using hx.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg (b - d - a)])]
  ring

/-- The triangle of pairs with `x ≤ t ≤ y` and `y ≤ x + d`. -/
theorem triangle_corner (t d : ℝ) (h : 0 ≤ d) :
    volume.real {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} = d ^ 2 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const d)))
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d}) =
      (Set.Icc (t - d) t).indicator (fun x ↦ ENNReal.ofReal (x + d - t)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (t - d) t
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} =
          Set.Icc t (x + d) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.2, h⟩⟩
      rw [this, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨by linarith, h1⟩
      rw [this, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (Continuous.integrableOn_Icc (by fun_prop))
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      have := hx.1
      simp only [Pi.zero_apply]
      linarith),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg d])]
  ring

theorem volume_real_swap {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    volume.real (Prod.swap ⁻¹' A) = volume.real A := by
  have h : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact h.measureReal_preimage hA.nullMeasurableSet

theorem twoDraws_real (t : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    (twoDraws t).real A = volume.real
      (A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2)) := by
  rw [twoDraws, unitWindow, Measure.prod_restrict, measureReal_restrict_apply hA]
  rfl

theorem window_finite (t : ℝ) :
    volume (Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2)) ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

/-- The probability that the draws are at most `d` apart. -/
theorem twoDraws_close (t : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (twoDraws t).real (closeEvent d) = d * (2 - d) := by
  have := twoDraws_isProbability t
  set U : Set (ℝ × ℝ) := {x | t - 1 / 2 ≤ x.1 ∧ x.2 ≤ t + 1 / 2 ∧ x.1 + d < x.2} with hU
  have hUm : MeasurableSet U :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (measurable_fst.add_const d) measurable_snd))
  have hUv : volume.real U = (1 - d) ^ 2 / 2 := by
    rw [hU, triangle_upper _ _ _ (by linarith)]
    ring
  have hc : (twoDraws t).real (closeEvent d)ᶜ = (1 - d) ^ 2 := by
    rw [twoDraws_real t _ (measurableSet_closeEvent d).compl]
    have hset : (closeEvent d)ᶜ ∩
        Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2) =
          U ∪ Prod.swap ⁻¹' U := by
      ext x
      simp only [closeEvent, U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        lt_abs, Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_preimage, Prod.fst_swap,
        Prod.snd_swap]
      constructor
      · rintro ⟨h | h, ⟨h2, h3⟩, h4, h5⟩
        · exact Or.inr ⟨h4, h3, by linarith⟩
        · exact Or.inl ⟨h2, h5, by linarith⟩
      · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
        · exact ⟨Or.inr (by linarith), ⟨h2, by linarith⟩, by linarith, h3⟩
        · exact ⟨Or.inl (by linarith), ⟨by linarith, h3⟩, h2, by linarith⟩
    have hfin : volume (U ∪ Prod.swap ⁻¹' U) ≠ ⊤ :=
      ne_top_of_le_ne_top (window_finite t) (measure_mono (hset ▸ Set.inter_subset_right))
    rw [hset, measureReal_union ?_ (measurable_swap hUm)
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right)),
      volume_real_swap hUm, hUv]
    · ring
    · refine Set.disjoint_left.2 fun x hx hy ↦ ?_
      have h2 := hx.2.2
      have h3 := hy.2.2
      simp only [Prod.fst_swap, Prod.snd_swap] at h3
      linarith
  have h := probReal_compl_eq_one_sub (μ := twoDraws t) (measurableSet_closeEvent d)
  rw [hc] at h
  linarith

/-- The probability that the draws are at most `d` apart and the interval between them contains
`t`. -/
theorem twoDraws_close_hit (t : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) :
    (twoDraws t).real (closeEvent d ∩ hitEvent t) = d ^ 2 := by
  set T : Set (ℝ × ℝ) := {x | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const d)))
  rw [twoDraws_real t _ ((measurableSet_closeEvent d).inter (measurableSet_hitEvent t))]
  have hset : closeEvent d ∩ hitEvent t ∩
      Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2) =
        T ∪ Prod.swap ⁻¹' T := by
    ext x
    simp only [closeEvent, hitEvent, T, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le,
      Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap,
      min_le_iff, le_max_iff]
    constructor
    · rintro ⟨⟨⟨h2, h3⟩, h4 | h4, h5 | h5⟩, -⟩
      · rcases le_total t x.2 with h6 | h6
        · exact Or.inl ⟨h4, h6, by linarith⟩
        · exact Or.inr ⟨h6, h5, by linarith⟩
      · exact Or.inl ⟨h4, h5, by linarith⟩
      · exact Or.inr ⟨h4, h5, by linarith⟩
      · rcases le_total t x.1 with h6 | h6
        · exact Or.inr ⟨h4, h6, by linarith⟩
        · exact Or.inl ⟨h6, h5, by linarith⟩
    · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
      · exact ⟨⟨⟨by linarith, by linarith⟩, Or.inl h2, Or.inr h3⟩,
          ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · exact ⟨⟨⟨by linarith, by linarith⟩, Or.inr h2, Or.inl h3⟩,
          ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hfin : volume (T ∪ Prod.swap ⁻¹' T) ≠ ⊤ :=
    ne_top_of_le_ne_top (window_finite t) (measure_mono (hset ▸ Set.inter_subset_right))
  have hpoint : volume.real (T ∩ Prod.swap ⁻¹' T) = 0 := by
    have h2 : T ∩ Prod.swap ⁻¹' T ⊆ {(t, t)} := by
      rintro x ⟨hx, hy⟩
      exact Prod.ext (le_antisymm hx.1 hy.2.1) (le_antisymm hy.1 hx.2.1)
    have h3 : volume ({(t, t)} : Set (ℝ × ℝ)) = 0 := by
      rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    rw [measureReal_def, measure_mono_null h2 h3, ENNReal.toReal_zero]
  have h := measureReal_union_add_inter (μ := volume) (s := T) (measurable_swap hTm)
    (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
    (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right))
  rw [hpoint, volume_real_swap hTm, hT, triangle_corner t d h0, ← hT] at h
  rw [hset]
  linarith

theorem draws_cond_real {A B : Set (ℝ × ℝ)} (t : ℝ) (hA : MeasurableSet A) :
    (cond (twoDraws t) A).real B = (twoDraws t).real (A ∩ B) / (twoDraws t).real A := by
  rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **Hits for sure** (Gilboa, p. 68). Given that the draws are more than one half apart, an event
of probability one quarter, the interval contains `t` with probability one. -/
theorem claim_6_3_5_certain_hit (t : ℝ) :
    (twoDraws t).real (closeEvent (1 / 2))ᶜ = 0.25 ∧
      (cond (twoDraws t) (closeEvent (1 / 2))ᶜ).real (hitEvent t) = 1 := by
  have := twoDraws_isProbability t
  have h1 : (twoDraws t).real (closeEvent (1 / 2))ᶜ = 0.25 := by
    rw [probReal_compl_eq_one_sub (measurableSet_closeEvent _),
      twoDraws_close t (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, ?_⟩
  have h2 : ((closeEvent (1 / 2))ᶜ ∩ hitEvent t : Set (ℝ × ℝ)) =ᵐ[twoDraws t]
      (closeEvent (1 / 2))ᶜ := by
    filter_upwards [twoDraws_support t] with x hx
    refine propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    by_contra h3
    exact h (le_of_lt ((claim_6_3_5_far_apart t).1 x hx.1 hx.2 h3))
  rw [draws_cond_real t (measurableSet_closeEvent _).compl, measureReal_congr h2, h1]
  norm_num

/-- **Lucky hits** (Gilboa, pp. 68-69). Given that the draws are at most `d ≤ 1/2` apart, the
probability that the interval contains `t` is `d / (2 - d)`; for `d = 0.001` it is 1/1999. -/
theorem claim_6_3_5_close_draws (t : ℝ) :
    (∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      (cond (twoDraws t) (closeEvent d)).real (hitEvent t) = d / (2 - d)) ∧
      (cond (twoDraws t) (closeEvent 0.001)).real (hitEvent t) = 1 / 1999 := by
  have h : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      (cond (twoDraws t) (closeEvent d)).real (hitEvent t) = d / (2 - d) := by
    intro d h0 h1
    rw [draws_cond_real t (measurableSet_closeEvent d), twoDraws_close_hit t h0.le h1,
      twoDraws_close t h0.le (by linarith), sq, mul_div_mul_left _ _ h0.ne']
  refine ⟨h, ?_⟩
  rw [h 0.001 (by norm_num) (by norm_num)]
  norm_num

end Gilboa.StatesEvidence
