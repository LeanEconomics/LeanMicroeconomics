/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Order statistics: definition and distribution functions

Krishna, *Auction Theory*, Appendix C, pp. 281-282.

* `orderStat k x` is the `k`-th highest of the numbers `x i`, `i ∈ ι`, for any finite index type
  `ι`; `k` counts from `1`, as in the book (`Y₁ ≥ Y₂ ≥ ⋯`). `exists_orderStat_rearrangement`
  shows that these numbers are a decreasing rearrangement of the `x i`.
* `orderStatLaw μ n k` is the law of `Y_k` for `n` independent draws from `μ`
  (`map_orderStat_pi`: the same for every index type with `n` elements), and
  `orderStatCDF μ n k` is its distribution function, the book's `F_k^{(n)}`.
* The distribution function of every order statistic (`orderStatCDF_eq_sum`), (C.1), (C.2), the
  relation between sample sizes `n` and `n - 1`, and monotonicity in first-order stochastic
  dominance, for every `k`.

The distribution functions are proved for an arbitrary probability measure `μ` on `ℝ`; densities
are in `OrderStatisticsLaws`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Definition -/

/-- Krishna, p. 281: the `k`-th highest value `Y_k` of a finite family, `k = 1, 2, …`: the least
number exceeded by fewer than `k` members of the family. It is `0` when `k = 0` or `k` is larger
than the size of the family. -/
noncomputable def orderStat (k : ℕ) (x : ι → ℝ) : ℝ :=
  sInf {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k}

/-- Krishna, p. 282: the vector `(Y₁, …, Y_n)`, indexed from `0`. -/
noncomputable def orderStats (n : ℕ) (x : ι → ℝ) : Fin n → ℝ :=
  fun k => orderStat (k + 1) x

/-- For a decreasing vector, at most `k` entries exceed `y` iff entry `k` (from `0`) does not. -/
theorem orderStat_card_lt_iff_of_antitone {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) (k : Fin n)
    (y : ℝ) : (Finset.univ.filter fun i => y < z i).card < k + 1 ↔ z k ≤ y := by
  constructor
  · intro h
    by_contra hy
    rw [not_le] at hy
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i => y < z i := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hy.trans_le (hz hi)⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    have hsub : (Finset.univ.filter fun i => y < z i) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra hki
      exact absurd ((hz (not_lt.1 hki)).trans h) (not_le.2 (Finset.mem_filter.1 hi).2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The number of members above `y` does not depend on how the family is indexed. -/
theorem orderStat_card_comp_equiv (e : κ ≃ ι) (x : ι → ℝ) (y : ℝ) :
    (Finset.univ.filter fun j => y < x (e j)).card = (Finset.univ.filter fun i => y < x i).card :=
  Finset.card_equiv e (by simp)

/-- Order statistics do not depend on how the family is indexed. -/
theorem orderStat_comp_equiv (e : κ ≃ ι) (k : ℕ) (x : ι → ℝ) :
    orderStat k (fun j => x (e j)) = orderStat k x := by
  unfold orderStat
  simp only [orderStat_card_comp_equiv e x]

/-- If `e` arranges the family in decreasing order, the order statistics are its entries. -/
theorem orderStat_eq_of_antitone {n : ℕ} (e : Fin n ≃ ι) {x : ι → ℝ}
    (h : Antitone fun j => x (e j)) (k : Fin n) : orderStat (k + 1) x = x (e k) := by
  rw [← orderStat_comp_equiv e]
  unfold orderStat
  simp only [orderStat_card_lt_iff_of_antitone h]
  exact csInf_Ici

/-- A decreasing vector is the vector of its own order statistics. -/
theorem orderStats_eq_self {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) : orderStats n z = z :=
  funext fun k => orderStat_eq_of_antitone (Equiv.refl _) hz k

/-- Every finite family can be arranged in decreasing order. -/
theorem exists_antitone_equiv {n : ℕ} (hn : Fintype.card ι = n) (x : ι → ℝ) :
    ∃ e : Fin n ≃ ι, Antitone fun j => x (e j) := by
  have e₀ : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨(Tuple.sort fun j => -x (e₀ j)).trans e₀, fun i j hij => ?_⟩
  have := Tuple.monotone_sort (fun j => -x (e₀ j)) hij
  simp only [Function.comp_apply] at this
  simp only [Equiv.trans_apply]
  linarith

/-- **Order statistics** (Krishna, p. 281). The order statistics of `n` numbers are a
rearrangement of them, and `Y₁ ≥ Y₂ ≥ ⋯ ≥ Y_n`. -/
theorem exists_orderStat_rearrangement {n : ℕ} (hn : Fintype.card ι = n) (x : ι → ℝ) :
    Antitone (orderStats n x) ∧ ∃ e : Fin n ≃ ι, ∀ k, orderStats n x k = x (e k) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv hn x
  have h : ∀ k, orderStats n x k = x (e k) := orderStat_eq_of_antitone e he
  exact ⟨fun i j hij => by rw [h, h]; exact he hij, e, h⟩

/-- The `k`-th highest value is at most `y` iff fewer than `k` members of the family exceed
`y`. -/
theorem orderStat_le_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (x : ι → ℝ) (y : ℝ) :
    orderStat k x ≤ y ↔ (Finset.univ.filter fun i => y < x i).card < k := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩, ← orderStat_card_comp_equiv e,
    ← orderStat_card_lt_iff_of_antitone he ⟨m, by omega⟩]

/-- Order statistics decrease in their rank. -/
theorem orderStat_anti {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Fintype.card ι)
    (x : ι → ℝ) : orderStat k x ≤ orderStat j x := by
  rw [orderStat_le_iff (hj.trans hjk) hkn]
  exact ((orderStat_le_iff hj (hjk.trans hkn) x _).1 le_rfl).trans_le hjk

/-- Every order statistic is one of the values. -/
theorem exists_orderStat_eq {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (x : ι → ℝ) :
    ∃ i, orderStat k x = x i := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨_, orderStat_eq_of_antitone e he ⟨m, by omega⟩⟩

/-- Order statistics increase with the values. -/
theorem orderStat_mono {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) {x x' : ι → ℝ}
    (h : ∀ i, x i ≤ x' i) : orderStat k x ≤ orderStat k x' := by
  rw [orderStat_le_iff hk hkn]
  refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_)
    ((orderStat_le_iff hk hkn x' _).1 le_rfl)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.trans_le (h i)⟩

/-- Krishna, p. 281: the event `Y₁ ≤ y` is the event that every value is at most `y`. -/
theorem orderStat_one_le_iff [Nonempty ι] (x : ι → ℝ) (y : ℝ) :
    orderStat 1 x ≤ y ↔ ∀ i, x i ≤ y := by
  rw [orderStat_le_iff le_rfl Fintype.card_pos, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp

/-- `Y₁ < y` iff every value is below `y`. -/
theorem orderStat_one_lt_iff [Nonempty ι] (x : ι → ℝ) (y : ℝ) :
    orderStat 1 x < y ↔ ∀ i, x i < y := by
  constructor
  · exact fun h i => ((orderStat_one_le_iff x _).1 le_rfl i).trans_lt h
  · intro h
    obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl Fintype.card_pos x
    exact hi ▸ h i

/-- Every value is at most the highest. -/
theorem le_orderStat_one (x : ι → ℝ) (i : ι) : x i ≤ orderStat 1 x := by
  have : Nonempty ι := ⟨i⟩
  exact (orderStat_one_le_iff x _).1 le_rfl i

/-- A largest value is the highest order statistic. -/
theorem orderStat_one_eq_of_forall_le {x : ι → ℝ} {i : ι} (h : ∀ j, x j ≤ x i) :
    orderStat 1 x = x i := by
  have : Nonempty ι := ⟨i⟩
  exact le_antisymm ((orderStat_one_le_iff x _).2 h) (le_orderStat_one x i)

/-- The highest order statistic is the maximum. -/
theorem orderStat_one_eq_sup' [Nonempty ι] (x : ι → ℝ) :
    orderStat 1 x = Finset.univ.sup' Finset.univ_nonempty x :=
  eq_of_forall_ge_iff fun y => by simp [orderStat_one_le_iff]

/-- For a single value, the highest order statistic is that value. -/
theorem orderStat_one_unique [Unique ι] (x : ι → ℝ) : orderStat 1 x = x default :=
  orderStat_one_eq_of_forall_le fun j => by rw [Unique.eq_default j]

/-- If `i` has a highest value, the second-highest value is the highest among the others. -/
theorem orderStat_two_eq_of_forall_le [DecidableEq ι] {x : ι → ℝ} {i : ι}
    (h : ∀ j, x j ≤ x i) (hn : 2 ≤ Fintype.card ι) :
    orderStat 2 x = orderStat 1 fun j : {j // j ≠ i} => x j := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hne : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
  refine eq_of_forall_ge_iff fun y => ?_
  rw [orderStat_le_iff (by norm_num) hn, orderStat_one_le_iff]
  constructor
  · intro hc j
    by_contra hj
    rw [not_le] at hj
    have hsub : ({i, j.1} : Finset ι) ⊆ Finset.univ.filter fun l => y < x l := by
      intro l hl
      rw [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans_le (h _)⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair j.2.symm] at this
    omega
  · intro hj
    have hsub : (Finset.univ.filter fun l => y < x l) ⊆ {i} := by
      intro l hl
      rw [Finset.mem_singleton]
      by_contra hli
      exact absurd (hj ⟨l, hli⟩) (not_le.2 (Finset.mem_filter.1 hl).2)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega

/-! ### Measurability -/

/-- Order statistics are measurable functions of the values. -/
theorem measurable_orderStat (k : ℕ) : Measurable (orderStat k : (ι → ℝ) → ℝ) := by
  by_cases h : 1 ≤ k ∧ k ≤ Fintype.card ι
  · refine measurable_of_Iic fun y => ?_
    have hset : (orderStat k : (ι → ℝ) → ℝ) ⁻¹' Set.Iic y =
        {x | (∑ i, if y < x i then 1 else 0) < k} := by
      ext x
      rw [Set.mem_preimage, Set.mem_Iic, orderStat_le_iff h.1 h.2, Finset.card_filter]
      rfl
    rw [hset]
    refine measurableSet_lt (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  · have : (orderStat k : (ι → ℝ) → ℝ) = fun _ => 0 := by
      funext x
      unfold orderStat
      rcases Nat.lt_or_ge k 1 with hk | hk
      · obtain rfl : k = 0 := by omega
        simp
      · have hk' : Fintype.card ι < k := not_le.1 fun h' => h ⟨hk, h'⟩
        have : {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k} = Set.univ :=
          Set.eq_univ_of_forall fun y => (Finset.card_le_univ _).trans_lt hk'
        rw [this, Real.sInf_univ]
    rw [this]
    exact measurable_const

/-- The vector of order statistics is a measurable function of the values. -/
theorem measurable_orderStats (n : ℕ) : Measurable (orderStats n : (ι → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.2 fun k => measurable_orderStat (k + 1)

/-! ### Laws -/

/-- Krishna, p. 281: the law of the `k`-th highest of `n` independent draws from `μ`. -/
noncomputable def orderStatLaw (μ : Measure ℝ) (n k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => μ).map (orderStat k)

/-- Krishna, p. 281: the distribution function `F_k^{(n)}` of the `k`-th highest of `n`
independent draws from `μ`. -/
noncomputable def orderStatCDF (μ : Measure ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  (orderStatLaw μ n k).real (Set.Iic y)

/-- Relabelling independent draws from one law preserves their joint law. -/
theorem orderStat_measurePreserving_equiv (μ : Measure ℝ) [SigmaFinite μ] (e : κ ≃ ι) :
    MeasurePreserving (fun (x : ι → ℝ) j => x (e j)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have hm : Measurable fun (x : ι → ℝ) j => x (e j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : ι → ℝ) j => x (e j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => s (e.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h j => by simpa using h (e j)⟩
  rw [this, Measure.pi_pi]
  exact e.symm.prod_comp fun j => μ (s j)

/-- The law of an order statistic of independent draws depends only on their number, not on the
index type. -/
theorem map_orderStat_pi (μ : Measure ℝ) [SigmaFinite μ] {n : ℕ} (hn : Fintype.card ι = n)
    (k : ℕ) : (Measure.pi fun _ : ι => μ).map (orderStat k) = orderStatLaw μ n k := by
  have e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hp := orderStat_measurePreserving_equiv μ e
  unfold orderStatLaw
  rw [← hp.map_eq, Measure.map_map (measurable_orderStat k) hp.measurable]
  congr 1
  funext x
  exact (orderStat_comp_equiv e k x).symm

/-- The law of an order statistic is a probability measure. -/
theorem isProbabilityMeasure_orderStatLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (n k : ℕ) :
    IsProbabilityMeasure (orderStatLaw μ n k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_orderStat k).aemeasurable).2 inferInstance

/-- `F_k^{(n)}(y)` is the probability of the event `Y_k ≤ y`. -/
theorem orderStatCDF_eq (μ : Measure ℝ) [SigmaFinite μ] {n : ℕ} (hn : Fintype.card ι = n)
    (k : ℕ) (y : ℝ) :
    orderStatCDF μ n k y = (Measure.pi fun _ : ι => μ).real {x | orderStat k x ≤ y} := by
  rw [orderStatCDF, ← map_orderStat_pi μ hn, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_orderStat k) measurableSet_Iic]
  rfl

/-! ### Distribution functions -/

omit [Fintype κ] in
/-- The probability that exactly the draws in `S` exceed `y`. -/
theorem orderStat_measure_filter_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    (S : Finset ι) :
    (Measure.pi fun _ : ι => μ).real {x | (Finset.univ.filter fun i => y < x i) = S} =
      μ.real (Set.Iic y) ^ (Fintype.card ι - S.card) * (1 - μ.real (Set.Iic y)) ^ S.card := by
  classical
  have hset : {x : ι → ℝ | (Finset.univ.filter fun i => y < x i) = S} =
      Set.univ.pi fun i => if i ∈ S then Set.Ioi y else Set.Iic y := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    split_ifs with hi <;> simp [hi]
  have hcompl : μ.real (Set.Ioi y) = 1 - μ.real (Set.Iic y) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have : ∀ i, (μ (if i ∈ S then Set.Ioi y else Set.Iic y)).toReal =
      if i ∈ S then 1 - μ.real (Set.Iic y) else μ.real (Set.Iic y) := by
    intro i
    split_ifs
    · exact hcompl
    · rfl
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, mul_comm]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- **Distribution of the `k`-th highest of `n` draws**: `Y_k ≤ y` iff fewer than `k` draws exceed
`y`, so `F_k(y) = ∑_{j < k} C(n, j) F(y)^{n-j} (1 - F(y))^j`. (The book gives `k = 1` and `2`.) -/
theorem orderStatCDF_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (y : ℝ) :
    orderStatCDF μ n k y = ∑ j ∈ Finset.range k,
      (n.choose j : ℝ) * (μ.real (Set.Iic y) ^ (n - j) * (1 - μ.real (Set.Iic y)) ^ j) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [orderStatCDF_eq μ hn]
  have hset : {x : Fin n → ℝ | orderStat k x ≤ y} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < k),
        {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} := by
    ext x
    simp [orderStat_le_iff hk (hn.symm ▸ hkn)]
  have hmeas : ∀ S : Finset (Fin n),
      MeasurableSet {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} := by
    intro S
    have : {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} =
        ⋂ i, {x : Fin n → ℝ | y < x i ↔ i ∈ S} := by
      ext x
      simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ S
    · simpa [hi] using measurableSet_lt measurable_const (measurable_pi_apply i)
    · simpa [hi] using measurableSet_le (measurable_pi_apply i) measurable_const
  rw [hset, measureReal_biUnion_finset
    (fun S _ T _ hST => Set.disjoint_left.2 fun x hx hx' => hST (hx.symm.trans hx'))
    fun S _ => hmeas S]
  simp only [orderStat_measure_filter_eq, Fintype.card_fin]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun S : Finset (Fin n) => S.card < k) (t := Finset.range k)
    (g := Finset.card) (fun S hS => Finset.mem_range.2 (Finset.mem_filter.1 hS).2)
    (fun S => μ.real (Set.Iic y) ^ (n - S.card) * (1 - μ.real (Set.Iic y)) ^ S.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range.1 hj
  have hfilter : (Finset.univ.filter fun S : Finset (Fin n) => S.card < k).filter
      (fun S => S.card = j) = Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [hfilter, Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **(C.1)** (Krishna, p. 281), for any probability measure: `F₁(y) = F(y)^n`. -/
theorem orderStatCDF_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    orderStatCDF μ n 1 y = μ.real (Set.Iic y) ^ n := by
  rw [orderStatCDF_eq_sum μ le_rfl hn]
  simp

/-- **(C.2)** (Krishna, p. 282), first line, for any probability measure:
`F₂(y) = F(y)^n + n F(y)^{n-1} (1 - F(y))`, the probability that all draws are at most `y` plus
the probability that exactly one exceeds `y`. -/
theorem orderStatCDF_two' (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF μ n 2 y = μ.real (Set.Iic y) ^ n +
      n * μ.real (Set.Iic y) ^ (n - 1) * (1 - μ.real (Set.Iic y)) := by
  rw [orderStatCDF_eq_sum μ (by norm_num) hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- **(C.2)** (Krishna, p. 282), for any probability measure:
`F₂(y) = n F(y)^{n-1} - (n-1) F(y)^n`. -/
theorem orderStatCDF_two (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF μ n 2 y =
      n * μ.real (Set.Iic y) ^ (n - 1) - (n - 1) * μ.real (Set.Iic y) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [orderStatCDF_two' μ hn, Nat.add_sub_cancel, pow_succ]
  ring

/-- Krishna, p. 282, for any probability measure:
`F₂^{(n)}(y) = n F₁^{(n-1)}(y) - (n-1) F₁^{(n)}(y)`. -/
theorem orderStatCDF_two_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (y : ℝ) : orderStatCDF μ n 2 y =
      n * orderStatCDF μ (n - 1) 1 y - (n - 1) * orderStatCDF μ n 1 y := by
  rw [orderStatCDF_two μ hn, orderStatCDF_one μ (by omega), orderStatCDF_one μ (by omega)]

/-! ### First-order stochastic dominance -/

/-- The polynomial `∑_{j < k} C(n, j) p^{n-j} (1-p)^j`: the chance of fewer than `k` failures in
`n` trials with success probability `p`. -/
noncomputable def orderStatPoly (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (p ^ (n - j) * (1 - p) ^ j)

/-- Conditioning on the last trial. -/
theorem orderStatPoly_succ (n k : ℕ) (p : ℝ) : orderStatPoly (n + 1) (k + 1) p =
    p * orderStatPoly n (k + 1) p + (1 - p) * orderStatPoly n k p := by
  induction k with
  | zero => simp [orderStatPoly, pow_succ, mul_comm]
  | succ k ih =>
    have h1 : orderStatPoly (n + 1) (k + 1 + 1) p = orderStatPoly (n + 1) (k + 1) p +
        ((n + 1).choose (k + 1) : ℝ) * (p ^ (n + 1 - (k + 1)) * (1 - p) ^ (k + 1)) :=
      Finset.sum_range_succ _ _
    have h2 : orderStatPoly n (k + 1 + 1) p = orderStatPoly n (k + 1) p +
        (n.choose (k + 1) : ℝ) * (p ^ (n - (k + 1)) * (1 - p) ^ (k + 1)) :=
      Finset.sum_range_succ _ _
    have h3 : orderStatPoly n (k + 1) p = orderStatPoly n k p +
        (n.choose k : ℝ) * (p ^ (n - k) * (1 - p) ^ k) := Finset.sum_range_succ _ _
    have h4 : p * ((n.choose (k + 1) : ℝ) * (p ^ (n - (k + 1)) * (1 - p) ^ (k + 1))) =
        (n.choose (k + 1) : ℝ) * (p ^ (n - k) * (1 - p) ^ (k + 1)) := by
      rcases Nat.lt_or_ge k n with hk | hk
      · have : n - k = n - (k + 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    rw [h1, ih, h2, mul_add p, h4, h3, Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ]
    push_cast
    ring

/-- Fewer than `k` failures become more likely when the success probability rises. -/
theorem orderStatPoly_mono (n k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    orderStatPoly n k p ≤ orderStatPoly n k q := by
  induction n generalizing k with
  | zero =>
    refine (Finset.sum_congr rfl fun j _ => ?_).le
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [Nat.choose_eq_zero_of_lt hj]
  | succ n ih =>
    rcases k with _ | k
    · simp [orderStatPoly]
    · rw [orderStatPoly_succ, orderStatPoly_succ]
      have hstep : orderStatPoly n k p ≤ orderStatPoly n (k + 1) p := by
        unfold orderStatPoly
        rw [Finset.sum_range_succ]
        have : 0 ≤ (n.choose k : ℝ) * (p ^ (n - k) * (1 - p) ^ k) :=
          mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _))
        linarith
      nlinarith [mul_le_mul_of_nonneg_left (ih (k + 1)) (hp.trans hpq),
        mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.2 hq),
        mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hstep)]

/-- Krishna, pp. 281-282, for all order statistics and all laws: if `μ` first-order stochastically
dominates `ν`, each order statistic of `n` draws from `μ` dominates that of `n` draws from `ν`.
The book states `k = 1` and `k = 2`. -/
theorem orderStatCDF_le_of_cdf_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ y, μ.real (Set.Iic y) ≤ ν.real (Set.Iic y)) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (y : ℝ) : orderStatCDF μ n k y ≤ orderStatCDF ν n k y := by
  rw [orderStatCDF_eq_sum μ hk hkn, orderStatCDF_eq_sum ν hk hkn]
  exact orderStatPoly_mono n k measureReal_nonneg (h y) measureReal_le_one

/-! ### The book's distributions -/

/-- `F(y)` is the probability of `X ≤ y`. -/
theorem orderStat_law_real_Iic (D : ValueDist) (y : ℝ) : D.law.real (Set.Iic y) = D.F y := by
  rw [measureReal_def, ValueDist.law, withDensity_apply _ measurableSet_Iic, ValueDist.F,
    ← ofReal_integral_eq_lintegral_ofReal D.f_int.integrableOn
      (Filter.Eventually.of_forall D.f_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun x => D.f_nonneg x)]

/-- **(C.1)** (Krishna, p. 281). The highest of `n ≥ 1` independent draws from `F` has
distribution function `F₁(y) = F(y)^n`. -/
theorem equation_C_1 (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 1 y = D.F y ^ n := by
  have := D.isProbabilityMeasure_law
  rw [orderStatCDF_one _ hn, orderStat_law_real_Iic]

/-- **(C.2)** (Krishna, p. 282). The second-highest of `n ≥ 2` independent draws from `F` has
distribution function `F₂(y) = F(y)^n + n F(y)^{n-1}(1 - F(y)) = n F(y)^{n-1} - (n-1) F(y)^n`. -/
theorem equation_C_2 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 2 y = D.F y ^ n + n * D.F y ^ (n - 1) * (1 - D.F y) ∧
      orderStatCDF D.law n 2 y = n * D.F y ^ (n - 1) - (n - 1) * D.F y ^ n := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic]
  exact ⟨orderStatCDF_two' _ hn y, orderStatCDF_two _ hn y⟩

/-- Krishna, p. 282: `F₂^{(n)}(y) = n F₁^{(n-1)}(y) - (n-1) F₁^{(n)}(y)`. -/
theorem claim_C_a (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 2 y =
      n * orderStatCDF D.law (n - 1) 1 y - (n - 1) * orderStatCDF D.law n 1 y := by
  have := D.isProbabilityMeasure_law
  exact orderStatCDF_two_eq_one _ hn y

/-- Krishna, pp. 281-282: if `F` stochastically dominates `G` (`F ≤ G`), then `F₁` dominates `G₁`
and `F₂` dominates `G₂`; in fact this holds for every order statistic. -/
theorem claim_C_b (D E : ValueDist) (h : ∀ y, D.F y ≤ E.F y) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (y : ℝ) : orderStatCDF D.law n k y ≤ orderStatCDF E.law n k y := by
  have := D.isProbabilityMeasure_law
  have := E.isProbabilityMeasure_law
  refine orderStatCDF_le_of_cdf_le _ _ (fun y => ?_) hk hkn y
  rw [orderStat_law_real_Iic, orderStat_law_real_Iic]
  exact h y

end Krishna.Foundations
