/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaFoundations.FourFunctions

/-!
# Why the exclusion principle fails: when a reserve price helps the seller

Krishna, *Auction Theory*, p. 124. A reserve price `r` raises the revenue in the event
`Y₂ < r < Y₁`: exactly one value lies above `r`. The text says that this event is rarer with
affiliated values than with independent values that have the same marginal distributions.

* `claim_8_4_rarer`: this is true with two bidders.
* `claim_8_4_rarer_printed_false`: it is not true in general with three bidders. There is a
  symmetric affiliated density on the unit cube for which the event has the probability `3/40`,
  while it has the probability `27/1000` with independent values and the same marginals.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations

/-- The event `Y₂ < r < Y₁`: exactly one value exceeds `r`, and the others are below `r`. -/
def singleAbove {n : ℕ} (r : ℝ) : Set (Fin n → ℝ) := {x | ∃ i, r < x i ∧ ∀ j, j ≠ i → x j < r}

/-- The sides of the box on which bidder `i` alone has a value above `r`. -/
def aboveSide {n : ℕ} (r : ℝ) (i j : Fin n) : Set ℝ := if j = i then Set.Ioi r else Set.Iio r

theorem measurableSet_aboveSide {n : ℕ} (r : ℝ) (i j : Fin n) :
    MeasurableSet (aboveSide r i j) := by
  unfold aboveSide
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

/-- The event is the disjoint union of the boxes, one for each bidder. -/
theorem measureReal_singleAbove {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (r : ℝ) :
    μ.real (singleAbove r) = ∑ i, μ.real (Set.univ.pi (aboveSide r i)) := by
  have hm : ∀ (x : Fin n → ℝ) (i : Fin n), x ∈ Set.univ.pi (aboveSide r i) ↔
      r < x i ∧ ∀ j, j ≠ i → x j < r := fun x i => by
    simp only [Set.mem_univ_pi, aboveSide]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      have := h j
      simp only [hj, ↓reduceIte] at this
      exact this
    · rintro ⟨h1, h2⟩ j
      split_ifs with hj
      · rw [hj]; exact h1
      · exact h2 j hj
  have e : singleAbove r = ⋃ i : Fin n, Set.univ.pi (aboveSide r i) := by
    ext x
    simp only [Set.mem_iUnion, hm]
    rfl
  rw [e, measureReal_iUnion_fintype]
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => ?_
    exact lt_asymm ((hm x i).1 hx).1 (((hm x j).1 hy).2 i hij)
  · exact fun i => MeasurableSet.univ_pi fun j => measurableSet_aboveSide r i j

/-- Independent values with the marginal distributions of `μ`. -/
noncomputable def independentLaw {n : ℕ} (μ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => μ.map fun x => x i

theorem isProbabilityMeasure_marginal {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (i : Fin n) : IsProbabilityMeasure (μ.map fun x => x i) := by
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

theorem independentLaw_box {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (r : ℝ)
    (i : Fin n) : (independentLaw μ).real (Set.univ.pi (aboveSide r i)) =
      ∏ j, μ.real {x | x j ∈ aboveSide r i j} := by
  have := isProbabilityMeasure_marginal μ
  rw [independentLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_aboveSide r i j)]
  rfl

/-- Affiliated values: a high value of one bidder makes a low value of the other less likely. -/
theorem affiliated_box_le {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (h : AffiliatedLaw μ) (r : ℝ) (i j : Fin 2) :
    μ.real ({x | r < x i} ∩ {x | x j < r}) ≤ μ.real {x | r < x i} * μ.real {x | x j < r} := by
  have m1 : MeasurableSet {x : Fin 2 → ℝ | r < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have m2 : MeasurableSet {x : Fin 2 → ℝ | x j < r} :=
    measurableSet_lt (measurable_pi_apply j) measurable_const
  have i1 : Integrable ({x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator m1
  have i2 : Integrable ({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator m2
  have e : ∀ x : Fin 2 → ℝ, {x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ) x *
      -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x) =
      -(({x | r < x i} ∩ {x | x j < r}).indicator (1 : (Fin 2 → ℝ) → ℝ) x) := fun x => by
    rw [Set.inter_indicator_one, Pi.mul_apply, mul_neg]
  have i3 : Integrable (fun x : Fin 2 → ℝ =>
      {x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ) x *
      -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x)) μ := by
    simp only [e]
    exact ((integrable_const (1 : ℝ)).indicator (m1.inter m2)).neg
  have key := h.integral_mul_integral_le (S := Set.univ)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ MeasurableSet.univ
    (.of_forall fun _ => trivial)
    (γ := {x : Fin 2 → ℝ | r < x i}.indicator 1)
    (δ := fun x => -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x))
    (fun x _ y _ hxy => ?_) (fun x _ y _ hxy => ?_) (measurable_one.indicator m1)
    (measurable_one.indicator m2).neg i1 i2.neg i3
  · simp only [e] at key
    rw [integral_neg, integral_neg, integral_indicator_one m1, integral_indicator_one m2,
      integral_indicator_one (m1.inter m2)] at key
    simp only [probReal_univ, mul_one] at key
    linarith
  · by_cases hx : r < x i
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | r < x i} from hx),
        Set.indicator_of_mem (show y ∈ {x : Fin 2 → ℝ | r < x i} from hx.trans_le (hxy i))]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ | r < x i} from hx)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · refine neg_le_neg ?_
    by_cases hy : y j < r
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | x j < r} from (hxy j).trans_lt hy),
        Set.indicator_of_mem (show y ∈ {x : Fin 2 → ℝ | x j < r} from hy)]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show y ∉ {x : Fin 2 → ℝ | x j < r} from hy)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **The event `Y₂ < r < Y₁` is rarer with affiliated values** (Krishna, p. 124), for two bidders:
its probability is at most the probability with independent values that have the same marginal
distributions. -/
theorem claim_8_4_rarer {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (h : AffiliatedLaw μ) (r : ℝ) :
    μ.real (singleAbove r) ≤ (independentLaw μ).real (singleAbove r) := by
  have := isProbabilityMeasure_marginal μ
  have hI : IsProbabilityMeasure (independentLaw μ) := by unfold independentLaw; infer_instance
  rw [measureReal_singleAbove, measureReal_singleAbove]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [independentLaw_box, Fin.prod_univ_two]
  have e : Set.univ.pi (aboveSide r i) = {x : Fin 2 → ℝ | r < x i} ∩ {x | x i.rev < r} := by
    ext x
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp only [Set.mem_univ_pi, Fin.forall_fin_two]
      exact Iff.rfl
    · simp only [Set.mem_univ_pi, Fin.forall_fin_two]
      exact and_comm
  rw [e]
  refine (affiliated_box_le h r i i.rev).trans (le_of_eq ?_)
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rfl
  · exact mul_comm _ _

/-! ### Three bidders -/

/-- The event that all three values exceed one half. -/
def allHigh : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioi (1 / 2)

theorem measurableSet_allHigh : MeasurableSet allHigh :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The density `1/5 + (32/5) 1{all values > 1/2}` on the unit cube: with probability `4/5` the
three values are independent and uniform on `[1/2, 1]`, and with probability `1/5` they are
independent and uniform on `[0, 1]`. -/
noncomputable def clusterDens (x : Fin 3 → ℝ) : ℝ := 1 / 5 + allHigh.indicator (fun _ => 32 / 5) x

theorem clusterDens_affiliated : Affiliated clusterDens := by
  intro x y
  have h0 : ∀ z, 1 / 5 ≤ clusterDens z := fun z =>
    le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) z)
  have hval : ∀ z, z ∉ allHigh → clusterDens z = 1 / 5 := fun z hz => by
    rw [clusterDens, Set.indicator_of_notMem hz, add_zero]
  have htop : ∀ z, z ∈ allHigh → clusterDens z = 33 / 5 := fun z hz => by
    rw [clusterDens, Set.indicator_of_mem hz]; norm_num
  have hup : ∀ z w : Fin 3 → ℝ, z ≤ w → z ∈ allHigh → w ∈ allHigh := fun z w hzw hz i hi =>
    lt_of_lt_of_le (hz i hi) (hzw i)
  by_cases hx : x ∈ allHigh
  · have h1 := htop _ (hup _ (x ⊔ y) le_sup_left hx)
    by_cases hy : y ∈ allHigh
    · have h2 : x ⊓ y ∈ allHigh := fun i hi =>
        lt_min (show 1 / 2 < x i from hx i hi) (show 1 / 2 < y i from hy i hi)
      rw [htop _ hx, htop _ hy, h1, htop _ h2]
    · rw [htop _ hx, hval _ hy, h1]
      linarith [h0 (x ⊓ y)]
  · by_cases hy : y ∈ allHigh
    · rw [hval _ hx, htop _ hy, htop _ (hup _ (x ⊔ y) le_sup_right hy)]
      linarith [h0 (x ⊓ y)]
    · rw [hval _ hx, hval _ hy]
      exact mul_le_mul (h0 _) (h0 _) (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans (h0 _))

theorem clusterDens_nonneg (x : Fin 3 → ℝ) : 0 ≤ clusterDens x :=
  add_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => by norm_num) x)

/-- The law of the three values. -/
noncomputable def clusterLaw : Measure (Fin 3 → ℝ) :=
  (cubeLaw 3).withDensity fun x => ENNReal.ofReal (clusterDens x)

theorem measurable_clusterDens : Measurable clusterDens :=
  measurable_const.add (measurable_const.indicator measurableSet_allHigh)

/-- The law is affiliated. -/
theorem clusterLaw_affiliated : AffiliatedLaw clusterLaw := by
  have := isProbabilityMeasure_unitLaw
  exact affiliatedLaw_withDensity (affiliatedLaw_pi fun _ => unitLaw) clusterDens_affiliated
    measurable_clusterDens clusterDens_nonneg

theorem clusterLaw_real {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B) : clusterLaw.real B =
    1 / 5 * (cubeLaw 3).real B + 32 / 5 * (cubeLaw 3).real (B ∩ allHigh) := by
  have := isProbabilityMeasure_cubeLaw 3
  have hi : Integrable (allHigh.indicator fun _ => (32 / 5 : ℝ)) ((cubeLaw 3).restrict B) :=
    (integrable_const _).indicator measurableSet_allHigh
  have hc : Integrable (fun _ : Fin 3 → ℝ => (1 / 5 : ℝ)) ((cubeLaw 3).restrict B) :=
    integrable_const _
  have ht : Integrable clusterDens ((cubeLaw 3).restrict B) := hc.add hi
  rw [measureReal_def, clusterLaw, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal ht (.of_forall clusterDens_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg clusterDens_nonneg)]
  simp only [clusterDens]
  rw [integral_add hc hi, integral_const, integral_indicator_const _
    measurableSet_allHigh, measureReal_restrict_apply_univ,
    measureReal_restrict_apply measurableSet_allHigh, smul_eq_mul, smul_eq_mul, Set.inter_comm]
  ring

theorem unitLaw_half : unitLaw.real (Set.Ioi (1 / 2)) = 1 / 2 ∧
    unitLaw.real (Set.Iio (1 / 2)) = 1 / 2 ∧ unitLaw.real Set.univ = 1 := by
  have := isProbabilityMeasure_unitLaw
  refine ⟨?_, ?_, probReal_univ⟩
  · rw [unitLaw, measureReal_restrict_apply measurableSet_Ioi,
      show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 from ?_, Real.volume_real_Ioc]
    · norm_num
    · ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (by linarith [h.1] : (0 : ℝ) ≤ x), h.2⟩⟩
  · rw [unitLaw, measureReal_restrict_apply measurableSet_Iio,
      show Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) from ?_, Real.volume_real_Ico]
    · norm_num
    · ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (by linarith [h.2] : x ≤ 1)⟩⟩

theorem cubeLaw_box (B : Fin 3 → Set ℝ) : (cubeLaw 3).real (Set.univ.pi B) =
    unitLaw.real (B 0) * unitLaw.real (B 1) * unitLaw.real (B 2) := by
  have := isProbabilityMeasure_unitLaw
  rw [cubeLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three]
  rfl

theorem isProbabilityMeasure_clusterLaw : IsProbabilityMeasure clusterLaw := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have h := clusterLaw_real MeasurableSet.univ
  have := isProbabilityMeasure_cubeLaw 3
  have hc : (cubeLaw 3).real Set.univ = 1 := probReal_univ
  rw [Set.univ_inter, hc, allHigh, cubeLaw_box, h1] at h
  refine ⟨?_⟩
  rw [measureReal_def] at h
  exact (ENNReal.toReal_eq_one_iff _).1 (h.trans (by norm_num))

/-- The probability that one value lies in a given set. -/
theorem clusterLaw_marginal (j : Fin 3) {S : Set ℝ} (hS : MeasurableSet S) :
    clusterLaw.real {x | x j ∈ S} =
      1 / 5 * unitLaw.real S + 8 / 5 * unitLaw.real (S ∩ Set.Ioi (1 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have e1 : {x : Fin 3 → ℝ | x j ∈ S} =
      Set.univ.pi (Function.update (fun _ => Set.univ) j S) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h => by simpa using h j⟩
    by_cases hi : i = j
    · subst hi; simpa using h
    · rw [Function.update_of_ne hi]; trivial
  have e2 : {x : Fin 3 → ℝ | x j ∈ S} ∩ allHigh =
      Set.univ.pi (Function.update (fun _ => Set.Ioi (1 / 2)) j (S ∩ Set.Ioi (1 / 2))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, allHigh, Set.mem_univ_pi]
    constructor
    · rintro ⟨h, hx⟩ i
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact ⟨h, hx i⟩
      · rw [Function.update_of_ne hi]; exact hx i
    · intro h
      have hj := h j
      rw [Function.update_self] at hj
      refine ⟨hj.1, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; exact hj.2
      · have := h i
        rwa [Function.update_of_ne hi] at this
  have hm : MeasurableSet {x : Fin 3 → ℝ | x j ∈ S} := measurable_pi_apply j hS
  rw [clusterLaw_real hm, e2, e1, cubeLaw_box, cubeLaw_box]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  all_goals
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte, h1, h3]
    ring

/-- **With three bidders the event `Y₂ < r < Y₁` need not be rarer** than with independent values,
in contrast to the text (p. 124). The values have a symmetric affiliated density on the unit cube,
and `r = 1/2`: the event has the probability `3/40`, and it has the probability `27/1000` if the
values are independent with the same marginal distributions. -/
theorem claim_8_4_rarer_printed_false :
    IsProbabilityMeasure clusterLaw ∧ AffiliatedLaw clusterLaw ∧
      (∀ (σ : Equiv.Perm (Fin 3)) x, clusterDens (x ∘ σ) = clusterDens x) ∧
      clusterLaw.real (singleAbove (1 / 2)) = 3 / 40 ∧
      (independentLaw clusterLaw).real (singleAbove (1 / 2)) = 27 / 1000 := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have hP := isProbabilityMeasure_clusterLaw
  have := isProbabilityMeasure_marginal clusterLaw
  have hI : IsProbabilityMeasure (independentLaw clusterLaw) := by
    unfold independentLaw; infer_instance
  refine ⟨hP, clusterLaw_affiliated, fun σ x => ?_, ?_, ?_⟩
  · have e : x ∘ σ ∈ allHigh ↔ x ∈ allHigh := by
      refine ⟨fun h i _ => ?_, fun h i _ => h (σ i) trivial⟩
      have := h (σ.symm i) trivial
      rwa [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [clusterDens, clusterDens]
    by_cases hx : x ∈ allHigh
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (e.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hc => hx (e.1 hc)]
  · have hbox : ∀ i : Fin 3, clusterLaw.real (Set.univ.pi (aboveSide (1 / 2) i)) = 1 / 40 :=
        fun i => by
      have e : Set.univ.pi (aboveSide (1 / 2) i) ∩ allHigh = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have hne : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
        have a1 := hx.1 (i + 1) trivial
        have a2 : 1 / 2 < x (i + 1) := hx.2 (i + 1) trivial
        simp only [aboveSide, hne, ↓reduceIte] at a1
        exact lt_asymm a2 a1
      rw [clusterLaw_real (MeasurableSet.univ_pi fun j => measurableSet_aboveSide _ i j), e,
        cubeLaw_box, measureReal_empty]
      have hs : ∀ j, unitLaw.real (aboveSide (1 / 2) i j) = 1 / 2 := fun j => by
        unfold aboveSide
        split_ifs
        · exact h1
        · exact h2
      rw [hs, hs, hs]
      norm_num
    rw [measureReal_singleAbove, Fin.sum_univ_three, hbox, hbox, hbox]
    norm_num
  · have hhigh : ∀ j, clusterLaw.real {x | x j ∈ Set.Ioi (1 / 2)} = 9 / 10 := fun j => by
      rw [clusterLaw_marginal j measurableSet_Ioi, Set.inter_self, h1]; norm_num
    have hlow : ∀ j, clusterLaw.real {x | x j ∈ Set.Iio (1 / 2)} = 1 / 10 := fun j => by
      have e : Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi (1 / 2) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx =>
          lt_asymm (show x < 1 / 2 from hx.1) hx.2
      rw [clusterLaw_marginal j measurableSet_Iio, e, h2, measureReal_empty]; norm_num
    have hs : ∀ i j, clusterLaw.real {x | x j ∈ aboveSide (1 / 2) i j} =
        if j = i then 9 / 10 else 1 / 10 := fun i j => by
      unfold aboveSide
      split_ifs
      · exact hhigh j
      · exact hlow j
    rw [measureReal_singleAbove]
    simp only [independentLaw_box, hs, Fin.sum_univ_three, Fin.prod_univ_three]
    norm_num

end Krishna.Asymmetries
