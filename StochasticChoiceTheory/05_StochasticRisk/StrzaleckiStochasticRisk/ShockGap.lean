/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The difference of two independent shocks

Background for Strzalecki, *Stochastic Choice Theory*, Sections 4.5-4.6 (pp. 56-59). In an additive
random expected utility with i.i.d. shocks, the probability that `p` is chosen over `q` is a
function of the difference `d = E_p v - E_q v`: it is the probability `gap ν d` that the difference
of two independent draws from the distribution `ν` of the shocks is at most `d`.

For every distribution without atoms, `gap ν` is continuous and increasing, `gap ν 0 = 1/2`,
`gap ν d + gap ν (-d) = 1`, and `gap ν d > 1/2` for every `d > 0`, however large the gaps in the
support of `ν` are. If every open interval has positive probability, then `gap ν` is strictly
increasing and its values are strictly between zero and one.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

/-- The probability that the difference of two independent draws from `ν` is at most `d`. -/
noncomputable def gap (ν : Measure ℝ) (d : ℝ) : ℝ := (ν.prod ν).real {x | x.2 - x.1 ≤ d}

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem measurableSet_gap (d : ℝ) : MeasurableSet {x : ℝ × ℝ | x.2 - x.1 ≤ d} :=
  measurableSet_le (measurable_snd.sub measurable_fst) measurable_const

theorem gap_mono : Monotone (gap ν) := fun _ _ h =>
  measureReal_mono fun _ (hx : _ ≤ _) => hx.trans h

omit [IsProbabilityMeasure ν] in
theorem gap_nonneg (d : ℝ) : 0 ≤ gap ν d := measureReal_nonneg

theorem gap_le_one (d : ℝ) : gap ν d ≤ 1 := measureReal_le_one

/-- The increase of `gap` is the probability of a strip. -/
theorem gap_sub_gap {d d' : ℝ} (h : d ≤ d') :
    gap ν d' - gap ν d = (ν.prod ν).real {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} := by
  have e : {x : ℝ × ℝ | x.2 - x.1 ≤ d'} =
      {x | x.2 - x.1 ≤ d} ∪ {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      rcases le_or_gt (x.2 - x.1) d with h' | h'
      exacts [Or.inl h', Or.inr ⟨h', hx⟩]
    · rintro (hx | hx)
      exacts [hx.trans h, hx.2]
  have hd : Disjoint {x : ℝ × ℝ | x.2 - x.1 ≤ d} {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1)
  have hm : MeasurableSet {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)).inter
      (measurableSet_gap d')
  rw [gap, gap, e, measureReal_union hd hm, add_sub_cancel_left]

/-- Lines of slope one have probability zero if there are no atoms. -/
theorem prod_line_null [NullSingletonClass ν] (d : ℝ) : (ν.prod ν) {x | x.2 - x.1 = d} = 0 := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.2 - x.1 = d} :=
    measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const
  rw [Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have e : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 = d} = {x + d} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change ν (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 = d}) = 0
  rw [e, measure_singleton]

/-- The difference of two independent draws has a symmetric distribution. -/
theorem gap_add_neg [NullSingletonClass ν] (d : ℝ) : gap ν d + gap ν (-d) = 1 := by
  have h1 : gap ν (-d) = (ν.prod ν).real {x | d ≤ x.2 - x.1} := by
    have hm : MeasurableSet {x : ℝ × ℝ | d ≤ x.2 - x.1} :=
      measurableSet_le measurable_const (measurable_snd.sub measurable_fst)
    rw [gap]
    conv_rhs => rw [← Measure.prod_swap, map_measureReal_apply measurable_swap hm]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  have h2 : (ν.prod ν).real {x | d ≤ x.2 - x.1} =
      (ν.prod ν).real {x : ℝ × ℝ | x.2 - x.1 ≤ d}ᶜ := by
    refine measureReal_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (prod_line_null ν d)] with x hx
    refine propext ?_
    change d ≤ x.2 - x.1 ↔ ¬ x.2 - x.1 ≤ d
    rw [not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => hx e.symm, le_of_lt⟩
  rw [h1, h2, gap, probReal_compl_eq_one_sub (measurableSet_gap d)]
  ring

theorem gap_zero [NullSingletonClass ν] : gap ν 0 = 1 / 2 := by
  have := gap_add_neg ν 0
  rw [neg_zero] at this
  linarith

/-- **Two independent draws are close to each other with positive probability**, for every
distribution: some interval of length `d` has positive probability. -/
theorem prod_near_pos {d : ℝ} (hd : 0 < d) : 0 < (ν.prod ν).real {x | |x.2 - x.1| < d} := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ν (Set.Ico (n • d) ((n + 1) • d)) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := measure_iUnion_null h
    rw [iUnion_Ico_zsmul hd, measure_univ] at h1
    exact one_ne_zero h1
  have hsub : Set.Ico (n • d) ((n + 1) • d) ×ˢ Set.Ico (n • d) ((n + 1) • d) ⊆
      {x : ℝ × ℝ | |x.2 - x.1| < d} := by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    have e : (n + 1) • d = n • d + d := by rw [add_smul, one_smul]
    rw [e] at h2 h4
    change |y - x| < d
    rw [abs_lt]
    constructor <;> linarith
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le ?_ (measure_mono hsub), measure_lt_top _ _⟩
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.2 (mul_ne_zero hn hn)

/-- **The better alternative is chosen with probability more than one half**, for every
distribution without atoms. -/
theorem gap_gt_half [NullSingletonClass ν] {d : ℝ} (hd : 0 < d) : 1 / 2 < gap ν d := by
  have h1 := gap_sub_gap ν (show -d ≤ d by linarith)
  have h2 : (ν.prod ν).real {x | |x.2 - x.1| < d} ≤
      (ν.prod ν).real {x | -d < x.2 - x.1 ∧ x.2 - x.1 ≤ d} :=
    measureReal_mono fun x (hx : |x.2 - x.1| < d) => ⟨(abs_lt.1 hx).1, (abs_lt.1 hx).2.le⟩
  have h3 := prod_near_pos ν hd
  have h4 := gap_add_neg ν d
  linarith

theorem half_le_gap_iff [NullSingletonClass ν] {d : ℝ} : 1 / 2 ≤ gap ν d ↔ 0 ≤ d := by
  constructor
  · intro h
    by_contra hd
    have h1 := gap_gt_half ν (show 0 < -d by linarith)
    have h2 := gap_add_neg ν d
    linarith
  · intro h
    rw [← gap_zero ν]
    exact gap_mono ν h

/-- The probability is a continuous function of the difference. -/
theorem continuous_gap [NullSingletonClass ν] : Continuous (gap ν) := by
  refine continuous_iff_continuousAt.2 fun d₀ => ?_
  have e : gap ν = fun d => ∫ x, ({x | x.2 - x.1 ≤ d} : Set (ℝ × ℝ)).indicator 1 x ∂ν.prod ν :=
    funext fun d => (integral_indicator_one (measurableSet_gap d)).symm
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun d =>
      (measurable_one.indicator (measurableSet_gap d)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun d => Filter.Eventually.of_forall fun x => ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (prod_line_null ν d₀)] with x hx
    have hne : x.2 - x.1 ≠ d₀ := hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [lt_mem_nhds h] with d hd
      rw [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 - x.1 ≤ d₀} from h.le),
        Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 - x.1 ≤ d} from hd.le)]
    · filter_upwards [gt_mem_nhds h] with d hd
      rw [Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | x.2 - x.1 ≤ d₀} from not_le.2 h),
        Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | x.2 - x.1 ≤ d} from not_le.2 hd)]

/-- With full support the probability is strictly increasing in the difference. -/
theorem gap_strictMono [ν.IsOpenPosMeasure] : StrictMono (gap ν) := by
  intro d d' h
  have ho : IsOpen {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
  have hne : ({x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, (d + d') / 2), by
      change d < (d + d') / 2 - 0 ∧ (d + d') / 2 - 0 < d'
      constructor <;> linarith⟩
  have h1 : 0 < (ν.prod ν).real {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨ho.measure_pos _ hne, measure_lt_top _ _⟩
  have h2 := gap_sub_gap ν h.le
  have h3 : (ν.prod ν).real {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} ≤
      (ν.prod ν).real {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    measureReal_mono fun x hx => ⟨hx.1, hx.2.le⟩
  linarith

theorem gap_pos [ν.IsOpenPosMeasure] (d : ℝ) : 0 < gap ν d :=
  lt_of_le_of_lt (gap_nonneg ν (d - 1)) (gap_strictMono ν (by linarith))

theorem gap_lt_one [ν.IsOpenPosMeasure] (d : ℝ) : gap ν d < 1 :=
  lt_of_lt_of_le (gap_strictMono ν (show d < d + 1 by linarith)) (gap_le_one ν (d + 1))

/-- If the support of the shocks has length at most `d`, a difference of `d` decides for sure. -/
theorem gap_eq_one {a b d : ℝ} (h : ν (Set.Icc a b) = 1) (hd : b - a ≤ d) : gap ν d = 1 := by
  have h1 : (ν.prod ν) (Set.Icc a b ×ˢ Set.Icc a b) = 1 := by rw [Measure.prod_prod, h, one_mul]
  have h2 : (ν.prod ν) {x | x.2 - x.1 ≤ d} = 1 := by
    refine le_antisymm prob_le_one (h1 ▸ measure_mono ?_)
    rintro ⟨x, y⟩ ⟨⟨h3, -⟩, -, h4⟩
    change y - x ≤ d
    have h3' : a ≤ x := h3
    have h4' : y ≤ b := h4
    linarith
  rw [gap, measureReal_def, h2, ENNReal.toReal_one]

end Strzalecki.StochasticRisk
