/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatisticsLaws
import KrishnaFoundations.ProductMeasures

/-!
# Removing the highest of independent draws

Krishna, *Auction Theory*, (15.2) and (C.6): given that the highest of `n` independent values is
`t`, the other `n - 1` values are independent draws, conditional on being below `t`. This is the
step from one auction of a sequential sale to the next.

* `Below A s`: the event that the values of all bidders in `A` lie in `s`.
* `kth A m v`: the `m`-th highest of the values of the bidders in `A`.
* `setIntegral_below`: the integral over `Below A s`, for a lower set `s`, as the sum over the
  bidder `j ∈ A` with the highest value and the integral over this value `t` and over the values of
  the others, which are below `t`. `ae_integrable_below`, `integrable_below`: the integrals exist.
* `kth_update`: when the highest is removed, the `m + 1`-st highest becomes the `m`-th highest.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The event that the values of all bidders in `A` lie in `s`. -/
def Below (A : Finset ι) (s : Set ℝ) : Set (ι → ℝ) := {v | ∀ j ∈ A, v j ∈ s}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_below {A : Finset ι} {s : Set ℝ} {v : ι → ℝ} : v ∈ Below A s ↔ ∀ j ∈ A, v j ∈ s :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem below_univ (A : Finset ι) : Below A Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => trivial

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_below (A : Finset ι) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (Below A s) := by
  have : Below A s = ⋂ j ∈ A, (fun v : ι → ℝ => v j) ⁻¹' s := by ext; simp [Below]
  rw [this]
  exact Finset.measurableSet_biInter A fun j _ => measurable_pi_apply j hs

omit [DecidableEq ι] in
/-- The probability that the values of all bidders in `A` lie in `s`. -/
theorem measure_below (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) (s : Set ℝ) :
    (Measure.pi fun _ : ι => μ) (Below A s) = μ s ^ A.card := by
  classical
  have : Below A s = Set.univ.pi fun j => if j ∈ A then s else Set.univ := by
    ext v
    simp only [mem_below, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [this, Measure.pi_pi]
  have h : ∀ j, μ (if j ∈ A then s else Set.univ) = if j ∈ A then μ s else 1 := fun j => by
    split_ifs <;> simp
  simp only [h, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

omit [DecidableEq ι] in
theorem measureReal_below (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) (s : Set ℝ) :
    (Measure.pi fun _ : ι => μ).real (Below A s) = μ.real s ^ A.card := by
  rw [measureReal_def, measure_below, ENNReal.toReal_pow, measureReal_def]

omit [DecidableEq ι] in
/-- Two events for a single value that differ with probability zero give the same event `Below`. -/
theorem below_congr_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) {s s' : Set ℝ}
    (h : s =ᵐ[μ] s') : Below A s =ᵐ[Measure.pi fun _ : ι => μ] Below A s' := by
  have : ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), ∀ j, v j ∈ s ↔ v j ∈ s' := by
    rw [ae_all_iff]
    exact fun j => (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving.ae
      (h.mono fun t ht => iff_of_eq ht)
  filter_upwards [this] with v hv
  exact propext (forall₂_congr fun j _ => hv j)

/-! ### Replacing one coordinate -/

/-- Independent draws: replacing the value of one bidder by a new independent draw does not change
the joint law. -/
theorem measurePreserving_replace (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1)
      (μ.prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1 := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases h : l = j
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply l).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1) ⁻¹' Set.univ.pi s =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun l => ?_⟩
      by_cases hl : l = j
      · subst hl; simp
      · simpa [Function.update_of_ne hl] using h l
    · rintro ⟨h1, h2⟩ l
      by_cases hl : l = j
      · subst hl; simpa using h1
      · simpa [Function.update_of_ne hl] using h2 l
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l => μ (s l)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-! ### The bidder with the highest value -/

omit [Fintype ι] in
/-- The event that `j` has the highest value among the bidders in `A`, that this value lies in `s`,
and that no other bidder has the same value. -/
def TopAt (A : Finset ι) (s : Set ℝ) (j : ι) : Set (ι → ℝ) :=
  {v | v j ∈ s ∧ ∀ l ∈ A.erase j, v l < v j}

omit [Fintype ι] in
theorem measurableSet_topAt (A : Finset ι) {s : Set ℝ} (hs : MeasurableSet s) (j : ι) :
    MeasurableSet (TopAt A s j) := by
  have : TopAt A s j = (fun v : ι → ℝ => v j) ⁻¹' s ∩
      ⋂ l ∈ A.erase j, {v : ι → ℝ | v l < v j} := by ext; simp [TopAt]
  rw [this]
  exact (measurable_pi_apply j hs).inter (Finset.measurableSet_biInter _ fun l _ =>
    measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply j))

omit [DecidableEq ι] in
/-- Ties have probability zero. -/
theorem ae_injective (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), Function.Injective v := by
  have h : ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), ∀ i j, i ≠ j → v i ≠ v j := by
    classical
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun v h => absurd hij h
    · exact (ae_ne_of_ne (fun _ : ι => μ) hij).mono fun v hv _ => hv
  filter_upwards [h] with v hv i j hij
  by_contra hne
  exact hv i j hne hij

theorem below_ae_eq_iUnion_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {A : Finset ι} (hA : A.Nonempty) {s : Set ℝ} (hs : IsLowerSet s) :
    Below A s =ᵐ[Measure.pi fun _ : ι => μ] ⋃ j ∈ A, TopAt A s j := by
  filter_upwards [ae_injective μ] with v hv
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, hj, hmax⟩ := A.exists_max_image v hA
    refine Set.mem_iUnion₂.2 ⟨j, hj, h j hj, fun l hl => ?_⟩
    exact lt_of_le_of_ne (hmax l (Finset.mem_of_mem_erase hl))
      fun h' => Finset.ne_of_mem_erase hl (hv h')
  · obtain ⟨j, hj, h1, h2⟩ := Set.mem_iUnion₂.1 h
    intro l hl
    by_cases hlj : l = j
    · rw [hlj]; exact h1
    · exact hs (h2 l (Finset.mem_erase.2 ⟨hlj, hl⟩)).le h1

omit [Fintype ι] in
theorem pairwiseDisjoint_topAt (A : Finset ι) (s : Set ℝ) :
    (A : Set ι).PairwiseDisjoint (TopAt A s) := by
  intro j hj l hl hjl
  refine Set.disjoint_left.2 fun v hv hv' => ?_
  exact lt_asymm (hv.2 l (Finset.mem_erase.2 ⟨hjl.symm, hl⟩))
    (hv'.2 j (Finset.mem_erase.2 ⟨hjl, hj⟩))

omit [Fintype ι] in
theorem update_mem_topAt {A : Finset ι} {s : Set ℝ} {j : ι} {t : ℝ} {w : ι → ℝ} :
    Function.update w j t ∈ TopAt A s j ↔ t ∈ s ∧ w ∈ Below (A.erase j) (Set.Iio t) := by
  simp only [TopAt, Set.mem_ofPred_eq, Function.update_self, Below, Set.mem_Iio]
  refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- The integrals over the event that `j` has the highest value. -/
theorem integrable_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Finset ι} {s : Set ℝ}
    (hs : MeasurableSet s) (j : ι) {g : (ι → ℝ) → ℝ}
    (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    Integrable (fun q : ℝ × (ι → ℝ) => s.indicator (fun t =>
      (Below (A.erase j) (Set.Iio t)).indicator (fun w => g (Function.update w j t)) q.2) q.1)
      (μ.prod (Measure.pi fun _ : ι => μ)) := by
  have hp := measurePreserving_replace (ι := ι) μ j
  have h1 := (integrable_indicator_iff (measurableSet_topAt A hs j)).2 hg
  have h2 := (hp.integrable_comp h1.aestronglyMeasurable).2 h1
  refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply]
  by_cases hq : Function.update q.2 j q.1 ∈ TopAt A s j
  · have := update_mem_topAt.1 hq
    rw [Set.indicator_of_mem hq, Set.indicator_of_mem this.1, Set.indicator_of_mem this.2]
  · rw [Set.indicator_of_notMem hq]
    by_cases h : q.1 ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem fun h' => hq (update_mem_topAt.2 ⟨h, h'⟩)]
    · rw [Set.indicator_of_notMem h]

theorem setIntegral_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Finset ι} {s : Set ℝ}
    (hs : MeasurableSet s) (j : ι) {g : (ι → ℝ) → ℝ}
    (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    ∫ v in TopAt A s j, g v ∂(Measure.pi fun _ : ι => μ) =
      ∫ t in s, ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
        ∂(Measure.pi fun _ : ι => μ) ∂μ := by
  have hp := measurePreserving_replace (ι := ι) μ j
  have h1 := (integrable_indicator_iff (measurableSet_topAt A hs j)).2 hg
  have hI := integrable_topAt μ hs j hg
  have hmap := integral_map (f := (TopAt A s j).indicator g) hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact h1.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  rw [← integral_indicator (measurableSet_topAt A hs j), hmap, ← integral_indicator hs]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    ((integral_prod _ hI).trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)))
  · by_cases hq : Function.update q.2 j q.1 ∈ TopAt A s j
    · have := update_mem_topAt.1 hq
      simp only
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem this.1, Set.indicator_of_mem this.2]
    · simp only
      rw [Set.indicator_of_notMem hq]
      by_cases h : q.1 ∈ s
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_notMem fun h' => hq (update_mem_topAt.2 ⟨h, h'⟩)]
      · rw [Set.indicator_of_notMem h]
  · by_cases h : t ∈ s
    · simp only [Set.indicator_of_mem h]
      rw [integral_indicator (measurableSet_below _ measurableSet_Iio)]
    · simp only [Set.indicator_of_notMem h, integral_zero]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem ae_integrableOn_topAt {A : Finset ι} {s : Set ℝ} (hs : MeasurableSet s) (j : ι)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ t ∂(μ.restrict s), IntegrableOn (fun w => g (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ : ι => μ) := by
  have h := (integrable_topAt μ hs j hg).prod_right_ae
  rw [ae_restrict_iff' hs]
  filter_upwards [h] with t ht hts
  simp only [Set.indicator_of_mem hts] at ht
  exact (integrable_indicator_iff (measurableSet_below _ measurableSet_Iio)).1 ht

theorem integrableOn_topAt {A : Finset ι} {s : Set ℝ} (hs : MeasurableSet s) (j : ι)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn (fun t => ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
      ∂(Measure.pi fun _ : ι => μ)) s μ := by
  have h := (integrable_topAt μ hs j hg).integral_prod_left
  rw [← integrable_indicator_iff hs]
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht]
    rw [integral_indicator (measurableSet_below _ measurableSet_Iio)]
  · simp only [Set.indicator_of_notMem ht, integral_zero]

variable [NullSingletonClass μ]

theorem integrableOn_topAt_of_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι}
    (hj : j ∈ A) {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ) :=
  (hg.congr_set_ae (below_ae_eq_iUnion_topAt μ ⟨j, hj⟩ hs).symm).mono_set
    (Set.subset_biUnion_of_mem (u := TopAt A s) hj)

/-- If a function is integrable over the event that all values in `A` lie in the lower set `s`, it
is integrable for almost every highest value `t`, over the event that the others are below `t`. -/
theorem ae_integrable_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι} (hj : j ∈ A)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ t ∂(μ.restrict s), IntegrableOn (fun w => g (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ : ι => μ) :=
  ae_integrableOn_topAt hs.ordConnected.measurableSet j (integrableOn_topAt_of_below hs hj hg)

theorem integrable_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι} (hj : j ∈ A)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn (fun t => ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
      ∂(Measure.pi fun _ : ι => μ)) s μ :=
  integrableOn_topAt hs.ordConnected.measurableSet j (integrableOn_topAt_of_below hs hj hg)

/-- **Removing the highest value** (Krishna, (15.2) and (C.6)). The integral over independent draws
that all lie in the lower set `s` is a sum over the bidder `j` with the highest value: integrate
over this value `t ∈ s` and over the values of the others, which are independent draws below `t`. -/
theorem setIntegral_below {A : Finset ι} (hA : A.Nonempty) {s : Set ℝ} (hs : IsLowerSet s)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    ∫ v in Below A s, g v ∂(Measure.pi fun _ : ι => μ) =
      ∑ j ∈ A, ∫ t in s, ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
        ∂(Measure.pi fun _ : ι => μ) ∂μ := by
  have hm := hs.ordConnected.measurableSet
  rw [setIntegral_congr_set (below_ae_eq_iUnion_topAt μ hA hs),
    integral_biUnion_finset A (fun j _ => measurableSet_topAt A hm j)
      (pairwiseDisjoint_topAt A s) fun j hj => integrableOn_topAt_of_below hs hj hg]
  exact Finset.sum_congr rfl fun j hj =>
    setIntegral_topAt μ hm j (integrableOn_topAt_of_below hs hj hg)

/-! ### Order statistics of a set of bidders -/

omit [Fintype ι] [DecidableEq ι] in
/-- The `m`-th highest of the values of the bidders in `A`. -/
noncomputable def kth (A : Finset ι) (m : ℕ) (v : ι → ℝ) : ℝ :=
  orderStat m fun j : {j // j ∈ A} => v j

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kth (A : Finset ι) (m : ℕ) : Measurable (kth A m) :=
  (measurable_orderStat m).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

omit [Fintype ι] [DecidableEq ι] in
theorem kth_le_iff {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) (v : ι → ℝ) (y : ℝ) :
    kth A m v ≤ y ↔ (A.filter fun j => y < v j).card < m := by
  rw [kth, orderStat_le_iff h1 (by simpa using h2)]
  have : (Finset.univ.filter fun j : {j // j ∈ A} => y < v j).card =
      (A.filter fun j => y < v j).card := by
    refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h)
      fun j hj => ?_
    · exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨⟨j, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  rw [this]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_kth_eq {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) (v : ι → ℝ) :
    ∃ j ∈ A, kth A m v = v j := by
  obtain ⟨j, hj⟩ := exists_orderStat_eq h1 (by simpa using h2) fun j : {j // j ∈ A} => v j
  exact ⟨j, j.2, hj⟩

omit [Fintype ι] [DecidableEq ι] in
theorem kth_congr {A : Finset ι} (m : ℕ) {v v' : ι → ℝ} (h : ∀ j ∈ A, v j = v' j) :
    kth A m v = kth A m v' := by
  unfold kth
  congr 1
  funext j
  exact h j j.2

omit [Fintype ι] [DecidableEq ι] in
/-- For all bidders together, `kth` is the order statistic. -/
theorem kth_univ [Fintype ι] (m : ℕ) (v : ι → ℝ) : kth Finset.univ m v = orderStat m v :=
  orderStat_comp_equiv (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j) m v

omit [Fintype ι] [DecidableEq ι] in
theorem kth_one_of_forall_le {A : Finset ι} {v : ι → ℝ} {j : ι} (hj : j ∈ A)
    (h : ∀ l ∈ A, v l ≤ v j) : kth A 1 v = v j :=
  orderStat_one_eq_of_forall_le (x := fun j : {j // j ∈ A} => v j) (i := ⟨j, hj⟩) fun l => h l l.2

omit [Fintype ι] in
/-- When the highest is removed, the `m + 1`-st highest value is the `m`-th highest of the rest. -/
theorem kth_succ_of_forall_le {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 ≤ A.card)
    {v : ι → ℝ} {j : ι} (hj : j ∈ A) (h : ∀ l ∈ A, v l ≤ v j) :
    kth A (m + 1) v = kth (A.erase j) m v := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [kth_le_iff (by omega) h2, kth_le_iff h1 (by rw [Finset.card_erase_of_mem hj]; omega),
    Finset.filter_erase]
  by_cases hy : y < v j
  · have hm : j ∈ A.filter fun l => y < v l := Finset.mem_filter.2 ⟨hj, hy⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨j, hm⟩
    omega
  · have he : A.filter (fun l => y < v l) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun l hl h' => hy (h'.trans_le (h l hl))
    rw [he]
    simp only [Finset.card_empty, Finset.erase_empty]
    omega

omit [Fintype ι] in
theorem update_le_of_mem_below {A : Finset ι} {j : ι} {t : ℝ} {w : ι → ℝ}
    (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    ∀ l ∈ A, Function.update w j t l ≤ Function.update w j t j := by
  intro l hl
  rw [Function.update_self]
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]
  · rw [Function.update_of_ne hlj]
    exact (Set.mem_Iio.1 (hw l (Finset.mem_erase.2 ⟨hlj, hl⟩))).le

omit [Fintype ι] in
theorem kth_one_update {A : Finset ι} {j : ι} (hj : j ∈ A) {t : ℝ} {w : ι → ℝ}
    (hw : w ∈ Below (A.erase j) (Set.Iio t)) : kth A 1 (Function.update w j t) = t := by
  rw [kth_one_of_forall_le hj (update_le_of_mem_below hw), Function.update_self]

omit [Fintype ι] in
theorem kth_update {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A)
    {t : ℝ} {w : ι → ℝ} (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    kth A (m + 1) (Function.update w j t) = kth (A.erase j) m w := by
  rw [kth_succ_of_forall_le h1 h2 hj (update_le_of_mem_below hw)]
  exact kth_congr m fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _

omit [Fintype ι] in
/-- No value in `A` exceeds the highest. -/
theorem kth_update_le {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) {j : ι} {t : ℝ}
    {w : ι → ℝ} (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    kth A m (Function.update w j t) ≤ t := by
  obtain ⟨l, hl, h⟩ := exists_kth_eq h1 h2 (Function.update w j t)
  rw [h]
  simpa using update_le_of_mem_below hw l hl

omit [NullSingletonClass μ] [DecidableEq ι] in
/-- The values of the bidders in `A` are independent draws. -/
theorem measurePreserving_restrict (A : Finset ι) :
    MeasurePreserving (fun (v : ι → ℝ) (j : {j // j ∈ A}) => v j) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : {j // j ∈ A} => μ) := by
  classical
  have hp := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) fun j => j ∈ A)
  convert measurePreserving_fst.comp hp
  rfl

omit [NullSingletonClass μ] [DecidableEq ι] in
/-- Order statistics have finite expectations if the values have. -/
theorem integrable_kth (hμ : Integrable (fun x => x) μ) (A : Finset ι) (m : ℕ) :
    Integrable (kth A m) (Measure.pi fun _ : ι => μ) := by
  have h := integrable_orderStat (ι := {j // j ∈ A}) hμ m
  exact ((measurePreserving_restrict A).integrable_comp h.aestronglyMeasurable).2 h

end Krishna.SequentialSales
