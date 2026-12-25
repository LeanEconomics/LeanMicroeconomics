/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UnitInterval

/-!
# Borel lotteries on a compact interval

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60) works with Borel probability
measures whose prizes lie in a compact interval. This module has what that section needs about them.

* `BorelLottery a b`: the Borel probability measures on `[a, b]`, with the topology of weak
  convergence.
* `borelMix t p q` is `t p + (1 - t) q`; `mixtureHull A` is the convex hull `co(A)` of a finite set
  `A` of lotteries, the set of all mixtures of its elements.
* `BorelFOSD p q` is first-order stochastic dominance `p ≥_FOSD q` as on p. 50, by increasing
  utilities; `borelFOSD_iff_cdf` is the characterization by distribution functions. It is a partial
  order, mixtures are strictly monotone in it, and strict dominance raises the mean.

Every monotone function on `[a, b]` is bounded and measurable, so all expected utilities exist.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- The **Borel lotteries** with prizes in the compact interval `[a, b]` (Strzalecki, p. 60). -/
abbrev BorelLottery (a b : ℝ) := ProbabilityMeasure (Set.Icc a b)

/-! ### Expected utility of monotone utilities -/

theorem borel_integrable_of_monotone {u : Set.Icc a b → ℝ} (hu : Monotone u)
    (p : BorelLottery a b) : Integrable u (p : Measure (Set.Icc a b)) := by
  obtain ⟨z⟩ := p.nonempty
  have hab : a ≤ b := z.2.1.trans z.2.2
  refine Integrable.of_bound hu.measurable.aestronglyMeasurable
    (max |u ⟨a, le_rfl, hab⟩| |u ⟨b, hab, le_rfl⟩|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hu x.2.1) (hu x.2.2)

/-- The utility that is one above `x` and zero up to `x`. -/
noncomputable def upperStep (x : Set.Icc a b) : Set.Icc a b → ℝ :=
  Set.indicator (Set.Ioi x) fun _ => 1

theorem upperStep_monotone (x : Set.Icc a b) : Monotone (upperStep x) := by
  intro y z hyz
  by_cases hy : y ∈ Set.Ioi x
  · have hz : z ∈ Set.Ioi x := lt_of_lt_of_le hy hyz
    simp [upperStep, hy, hz]
  · rw [upperStep, Set.indicator_of_notMem hy]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z

theorem integral_upperStep (x : Set.Icc a b) (p : BorelLottery a b) :
    ∫ z, upperStep x z ∂(p : Measure (Set.Icc a b)) =
      1 - (p : Measure (Set.Icc a b)).real (Set.Iic x) := by
  rw [upperStep, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
    ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-! ### First-order stochastic dominance -/

/-- **First-order stochastic dominance** `p ≥_FOSD q` for Borel lotteries (Strzalecki, p. 50): every
expected utility preference with an increasing (nondecreasing) Bernoulli utility likes `p` at least
as much as `q`. -/
def BorelFOSD (p q : BorelLottery a b) : Prop := ∀ u : Set.Icc a b → ℝ, Monotone u →
  ∫ z, u z ∂(q : Measure (Set.Icc a b)) ≤ ∫ z, u z ∂(p : Measure (Set.Icc a b))

/-- **Strict dominance** `p >_FOSD q` (Strzalecki, p. 60), the strict part of `≥_FOSD`:
`p ≥_FOSD q` and not `q ≥_FOSD p`. By `borelStrictFOSD_iff_ne` this is dominance and `p ≠ q`. -/
def BorelStrictFOSD (p q : BorelLottery a b) : Prop := CE.Foundations.StrictPart BorelFOSD p q

theorem borelFOSD_refl (p : BorelLottery a b) : BorelFOSD p p := fun _ _ => le_rfl

theorem BorelFOSD.trans {p q r : BorelLottery a b} (h : BorelFOSD p q) (h' : BorelFOSD q r) :
    BorelFOSD p r := fun u hu => (h' u hu).trans (h u hu)

theorem BorelFOSD.cdf_le {p q : BorelLottery a b} (h : BorelFOSD p q) (x : Set.Icc a b) :
    (p : Measure (Set.Icc a b)).real (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  have h1 := h _ (upperStep_monotone x)
  rw [integral_upperStep, integral_upperStep] at h1
  linarith

theorem borel_ext_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) =
      (q : Measure (Set.Icc a b)).real (Set.Iic x)) : p = q := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_Iic _ _ fun x => ?_)
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)

theorem BorelFOSD.antisymm {p q : BorelLottery a b} (h : BorelFOSD p q) (h' : BorelFOSD q p) :
    p = q := borel_ext_of_cdf fun x => le_antisymm (h.cdf_le x) (h'.cdf_le x)

/-- Two Borel lotteries that all increasing utilities evaluate equally are equal. -/
theorem borel_ext_of_integral {p q : BorelLottery a b} (h : ∀ u : Set.Icc a b → ℝ, Monotone u →
    ∫ z, u z ∂(p : Measure (Set.Icc a b)) = ∫ z, u z ∂(q : Measure (Set.Icc a b))) : p = q :=
  BorelFOSD.antisymm (fun u hu => (h u hu).ge) fun u hu => (h u hu).le

/-- `p >_FOSD q` iff `p ≥_FOSD q` and `p ≠ q`. -/
theorem borelStrictFOSD_iff_ne {p q : BorelLottery a b} :
    BorelStrictFOSD p q ↔ BorelFOSD p q ∧ p ≠ q := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact h' h
  · rintro ⟨h, h'⟩
    exact ⟨h, fun h2 => h' (h.antisymm h2)⟩

/-- `p >_FOSD q` iff all increasing utilities weakly prefer `p` and one of them prefers it
strictly. -/
theorem borelStrictFOSD_iff_lt {p q : BorelLottery a b} : BorelStrictFOSD p q ↔ BorelFOSD p q ∧
    ∃ u : Set.Icc a b → ℝ, Monotone u ∧
      ∫ z, u z ∂(q : Measure (Set.Icc a b)) < ∫ z, u z ∂(p : Measure (Set.Icc a b)) := by
  refine and_congr_right fun _ => ?_
  simp only [BorelFOSD, not_forall, not_le, exists_prop]

theorem BorelStrictFOSD.trans_right {p q r : BorelLottery a b} (h : BorelStrictFOSD p q)
    (h' : BorelFOSD q r) : BorelStrictFOSD p r :=
  ⟨h.1.trans h', fun h2 => h.2 (h'.trans h2)⟩

/-- The utility `upperStep x` prefers the dominating lottery strictly for some `x`. -/
theorem BorelStrictFOSD.exists_cdf_lt {p q : BorelLottery a b} (h : BorelStrictFOSD p q) :
    ∃ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) <
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  by_contra hne
  refine (borelStrictFOSD_iff_ne.1 h).2 (borel_ext_of_cdf fun x => ?_)
  exact le_antisymm (h.1.cdf_le x) (not_lt.1 fun h1 => hne ⟨x, h1⟩)

/-! ### Mixtures and the convex hull of a menu -/

/-- The measure `∑_{q ∈ A} w(q) q`. -/
noncomputable def weightedSum (w : BorelLottery a b → ℝ) (A : Finset (BorelLottery a b)) :
    Measure (Set.Icc a b) := ∑ q ∈ A, ENNReal.ofReal (w q) • (q : Measure (Set.Icc a b))

theorem weightedSum_isProbabilityMeasure {w : BorelLottery a b → ℝ}
    {A : Finset (BorelLottery a b)} (h0 : ∀ q ∈ A, 0 ≤ w q) (h1 : ∑ q ∈ A, w q = 1) :
    IsProbabilityMeasure (weightedSum w A) := by
  constructor
  rw [weightedSum, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]

theorem integral_weightedSum {w : BorelLottery a b → ℝ} {A : Finset (BorelLottery a b)}
    (h0 : ∀ q ∈ A, 0 ≤ w q) {u : Set.Icc a b → ℝ}
    (hu : ∀ q : BorelLottery a b, Integrable u (q : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(weightedSum w A) = ∑ q ∈ A, w q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  rw [weightedSum, integral_finsetSum_measure fun q _ =>
    (hu q).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h0 q hq), smul_eq_mul]

/-- The **convex hull** `co(A)` of the lotteries in the finite set `A` (Strzalecki, p. 59): all
mixtures `∑_{q ∈ A} w(q) q` with weights `w ≥ 0` of sum one. -/
def mixtureHull (A : Finset (BorelLottery a b)) : Set (BorelLottery a b) :=
  {r | ∃ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) ∧ ∑ q ∈ A, w q = 1 ∧
    (r : Measure (Set.Icc a b)) = weightedSum w A}

/-- The **mixture** `t p + (1 - t) q` of two Borel lotteries. -/
noncomputable def borelMix (t : unitInterval) (p q : BorelLottery a b) : BorelLottery a b :=
  ⟨ENNReal.ofReal t • (p : Measure (Set.Icc a b)) +
    ENNReal.ofReal (1 - t) • (q : Measure (Set.Icc a b)), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (sub_nonneg.2 t.2.2), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem integral_borelMix (t : unitInterval) (p q : BorelLottery a b) {u : Set.Icc a b → ℝ}
    (hu : ∀ r : BorelLottery a b, Integrable u (r : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(borelMix t p q : Measure (Set.Icc a b)) =
      t * ∫ z, u z ∂(p : Measure (Set.Icc a b)) +
        (1 - t) * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  change ∫ z, u z ∂(ENNReal.ofReal t • (p : Measure (Set.Icc a b)) +
    ENNReal.ofReal (1 - t) • (q : Measure (Set.Icc a b))) = _
  rw [integral_add_measure ((hu p).smul_measure ENNReal.ofReal_ne_top)
    ((hu q).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 t.2.2), smul_eq_mul,
    smul_eq_mul]

/-- `r ∈ co(A)` iff there are weights with which every increasing utility evaluates `r` as the
weighted average of the elements of `A`. -/
theorem mem_mixtureHull_iff {A : Finset (BorelLottery a b)} {r : BorelLottery a b} :
    r ∈ mixtureHull A ↔ ∃ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) ∧ ∑ q ∈ A, w q = 1 ∧
      ∀ u : Set.Icc a b → ℝ, Monotone u → ∫ z, u z ∂(r : Measure (Set.Icc a b)) =
        ∑ q ∈ A, w q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  constructor
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨w, h0, h1, fun u hu => ?_⟩
    rw [h, integral_weightedSum h0 (borel_integrable_of_monotone hu)]
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨w, h0, h1, ?_⟩
    have h2 : r = ⟨weightedSum w A, weightedSum_isProbabilityMeasure h0 h1⟩ := by
      refine borel_ext_of_integral fun u hu => ?_
      rw [h u hu]
      exact (integral_weightedSum h0 (borel_integrable_of_monotone hu)).symm
    exact congrArg Subtype.val h2

theorem subset_mixtureHull {A : Finset (BorelLottery a b)} {q : BorelLottery a b} (hq : q ∈ A) :
    q ∈ mixtureHull A := by
  classical
  refine mem_mixtureHull_iff.2 ⟨fun r => if r = q then 1 else 0, fun r _ => ?_, ?_, fun u _ => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [hq]
  · simp [ite_mul, hq]

theorem borelMix_mem_mixtureHull {A : Finset (BorelLottery a b)} {p q : BorelLottery a b}
    (hp : p ∈ mixtureHull A) (hq : q ∈ mixtureHull A) (t : unitInterval) :
    borelMix t p q ∈ mixtureHull A := by
  obtain ⟨w, h0, h1, h⟩ := mem_mixtureHull_iff.1 hp
  obtain ⟨w', h0', h1', h'⟩ := mem_mixtureHull_iff.1 hq
  refine mem_mixtureHull_iff.2 ⟨fun r => t * w r + (1 - t) * w' r, fun r hr => ?_, ?_,
    fun u hu => ?_⟩
  · exact add_nonneg (mul_nonneg t.2.1 (h0 r hr)) (mul_nonneg (sub_nonneg.2 t.2.2) (h0' r hr))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1']
    ring
  · rw [integral_borelMix t p q (borel_integrable_of_monotone hu), h u hu, h' u hu,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring

theorem borelMix_one (p q : BorelLottery a b) : borelMix 1 p q = p := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix 1 p q (borel_integrable_of_monotone hu)]
  simp

theorem borelMix_zero (p q : BorelLottery a b) : borelMix 0 p q = q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix 0 p q (borel_integrable_of_monotone hu)]
  simp

theorem borelMix_self (t : unitInterval) (p : BorelLottery a b) : borelMix t p p = p := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix t p p (borel_integrable_of_monotone hu)]
  ring

open Classical in
/-- The convex hull of two lotteries is the segment between them. -/
theorem mem_mixtureHull_pair {p q r : BorelLottery a b} :
    r ∈ mixtureHull {p, q} ↔ ∃ t : unitInterval, r = borelMix t p q := by
  constructor
  · intro hr
    obtain ⟨w, h0, h1, h⟩ := mem_mixtureHull_iff.1 hr
    by_cases hpq : p = q
    · subst hpq
      refine ⟨1, borel_ext_of_integral fun u hu => ?_⟩
      have h2 : w p = 1 := by simpa using h1
      rw [borelMix_one, h u hu]
      simp [h2]
    · rw [Finset.sum_pair hpq] at h1
      have hp := h0 p (by simp)
      have hq := h0 q (by simp)
      refine ⟨⟨w p, hp, by linarith⟩, borel_ext_of_integral fun u hu => ?_⟩
      rw [integral_borelMix _ p q (borel_integrable_of_monotone hu), h u hu,
        Finset.sum_pair hpq]
      change _ = w p * _ + (1 - w p) * _
      rw [show 1 - w p = w q by linarith]
  · rintro ⟨t, rfl⟩
    exact borelMix_mem_mixtureHull (subset_mixtureHull (by simp)) (subset_mixtureHull (by simp)) t

/-- Mixtures are strictly increasing in the first lottery if its weight is positive. -/
theorem borelMix_strict_left {t : unitInterval} (ht : 0 < (t : ℝ)) {p p' : BorelLottery a b}
    (h : BorelStrictFOSD p p') (q : BorelLottery a b) :
    BorelStrictFOSD (borelMix t p q) (borelMix t p' q) := by
  obtain ⟨h1, u, hu, h2⟩ := borelStrictFOSD_iff_lt.1 h
  refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hv),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hv)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h1 v hv) ht.le) _
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
    exact add_lt_add_left (mul_lt_mul_of_pos_left h2 ht) _

/-- Mixtures are strictly increasing in the second lottery if its weight is positive. -/
theorem borelMix_strict_right {t : unitInterval} (ht : (t : ℝ) < 1) {q q' : BorelLottery a b}
    (h : BorelStrictFOSD q q') (p : BorelLottery a b) :
    BorelStrictFOSD (borelMix t p q) (borelMix t p q') := by
  obtain ⟨h1, u, hu, h2⟩ := borelStrictFOSD_iff_lt.1 h
  refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hv),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hv)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h1 v hv) (sub_nonneg.2 ht.le)) _
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h2 (sub_pos.2 ht)) _

end Strzalecki.StochasticRisk
