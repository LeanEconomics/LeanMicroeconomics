/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.VectorMeasure.Operations
import StrzaleckiStochasticRisk.BorelLotteries

/-!
# Dominance and convex hulls for Borel lotteries

Strzalecki, *Stochastic Choice Theory*: facts from pp. 50 and 59 for Borel lotteries on a compact
interval.

* `borelFOSD_iff_cdf`: `p ≥_FOSD q` iff the distribution function of `p` is everywhere at most that
  of `q` (p. 50). The proof is by the layer-cake formula and the superlevel sets of a monotone
  function, which are rays.
* `BorelStrictFOSD.mean_lt`: strict dominance raises the mean strictly.
* `mem_mixtureHull_iff_convexHull`: `mixtureHull A` is the convex hull of `A` in the vector space of
  signed measures (p. 59).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-! ### Distribution functions -/

theorem borel_Iio_le_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x)) (z : Set.Icc a b) :
    (p : Measure (Set.Icc a b)) (Set.Iio z) ≤ (q : Measure (Set.Icc a b)) (Set.Iio z) := by
  rcases eq_or_lt_of_le z.2.1 with hz | hz
  · have h1 : Set.Iio z = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have h2 : (y : ℝ) < z := hy
      linarith [y.2.1]
    rw [h1, measure_empty, measure_empty]
  · have hx : ∀ n : ℕ, max a ((z : ℝ) - 1 / ((n : ℝ) + 1)) ∈ Set.Icc a b := fun n =>
      ⟨le_max_left _ _, max_le (z.2.1.trans z.2.2)
        ((sub_le_self _ Nat.one_div_pos_of_nat.le).trans z.2.2)⟩
    let x : ℕ → Set.Icc a b := fun n => ⟨_, hx n⟩
    have hmono : Monotone fun n => Set.Iic (x n) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.2 (Subtype.mk_le_mk.2 (max_le_max le_rfl ?_))
      exact sub_le_sub_left (Nat.one_div_le_one_div hmn) _
    have hU : Set.Iio z = ⋃ n, Set.Iic (x n) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        have h1 : (0 : ℝ) < z - y := sub_pos.2 hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
        exact ⟨n, Subtype.coe_le_coe.1 (le_max_of_le_right (by linarith))⟩
      · rintro ⟨n, hn⟩
        refine lt_of_le_of_lt hn (Subtype.coe_lt_coe.1 (max_lt hz ?_))
        exact sub_lt_self _ Nat.one_div_pos_of_nat
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_mono fun n => h (x n)

theorem borel_upperSet_le_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x)) {S : Set (Set.Icc a b)} (hS : IsUpperSet S) :
    (q : Measure (Set.Icc a b)) S ≤ (p : Measure (Set.Icc a b)) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · rw [measure_empty, measure_empty]
  have hbdd : BddBelow (Subtype.val '' S) := ⟨a, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩
  have hne : (Subtype.val '' S).Nonempty := ⟨_, s, hs, rfl⟩
  let z : Set.Icc a b := ⟨sInf (Subtype.val '' S),
    le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact y.2.1), (csInf_le hbdd ⟨s, hs, rfl⟩).trans s.2.2⟩
  have hge : ∀ y ∈ S, z ≤ y := fun y hy => csInf_le hbdd ⟨y, hy, rfl⟩
  have hgt : ∀ y, z < y → y ∈ S := by
    intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := exists_lt_of_csInf_lt hne hy
    exact hS (le_of_lt hxy) hx
  by_cases hz : z ∈ S
  · have h1 : S = (Set.Iio z)ᶜ := by
      ext y
      rw [Set.compl_Iio, Set.mem_Ici]
      exact ⟨hge y, fun hy => hS hy hz⟩
    rw [h1, prob_compl_eq_one_sub measurableSet_Iio, prob_compl_eq_one_sub measurableSet_Iio]
    exact tsub_le_tsub_left (borel_Iio_le_of_cdf h z) 1
  · have h1 : S = (Set.Iic z)ᶜ := by
      ext y
      rw [Set.compl_Iic, Set.mem_Ioi]
      exact ⟨fun hy => lt_of_le_of_ne (hge y hy) fun he => hz (he ▸ hy), hgt y⟩
    rw [h1, prob_compl_eq_one_sub measurableSet_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    exact tsub_le_tsub_left (h z) 1

/-- **First-order stochastic dominance by distribution functions** (Strzalecki, p. 50), for Borel
lotteries on a compact interval: `p ≥_FOSD q` iff `F_p(x) ≤ F_q(x)` for all prizes `x`. -/
theorem borelFOSD_iff_cdf {p q : BorelLottery a b} : BorelFOSD p q ↔
    ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  refine ⟨BorelFOSD.cdf_le, fun h u hu => ?_⟩
  have h' : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x) := fun x =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)
  obtain ⟨z⟩ := p.nonempty
  let c : ℝ := u ⟨a, le_rfl, z.2.1.trans z.2.2⟩
  have hv : Monotone fun x => u x - c := fun x y hxy => sub_le_sub_right (hu hxy) c
  have h0 : ∀ x, 0 ≤ u x - c := fun x => sub_nonneg.2 (hu x.2.1)
  have key : ∀ r : BorelLottery a b, ∫ x, u x ∂(r : Measure (Set.Icc a b)) =
      (∫⁻ t in Set.Ioi (0 : ℝ), (r : Measure (Set.Icc a b)) {x | t < u x - c}).toReal + c := by
    intro r
    rw [← lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hv.measurable.aemeasurable, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall h0) hv.measurable.aestronglyMeasurable,
      integral_sub (borel_integrable_of_monotone hu r) (integrable_const c)]
    simp
  have hfin : ∫⁻ t in Set.Ioi (0 : ℝ), (p : Measure (Set.Icc a b)) {x | t < u x - c} ≠ ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hv.measurable.aemeasurable]
    exact (borel_integrable_of_monotone hv p).lintegral_lt_top.ne
  rw [key p, key q]
  refine add_le_add_left (ENNReal.toReal_mono hfin (lintegral_mono fun t => ?_)) c
  exact borel_upperSet_le_of_cdf h' fun x y hxy hx => lt_of_lt_of_le hx (hv hxy)

/-! ### The mean -/

/-- **Strict dominance raises the mean strictly.** -/
theorem BorelStrictFOSD.mean_lt {p q : BorelLottery a b} (h : BorelStrictFOSD p q) :
    ∫ z : Set.Icc a b, (z : ℝ) ∂(q : Measure (Set.Icc a b)) <
      ∫ z : Set.Icc a b, (z : ℝ) ∂(p : Measure (Set.Icc a b)) := by
  obtain ⟨x, hx⟩ := h.exists_cdf_lt
  -- truncated ramps that increase to the step at `x`
  let f : ℕ → Set.Icc a b → ℝ := fun n z => min ((n : ℝ) * max ((z : ℝ) - x) 0) 1
  have hramp : Monotone fun z : Set.Icc a b => max ((z : ℝ) - x) 0 := fun y z hyz =>
    max_le_max (sub_le_sub_right (Subtype.coe_le_coe.2 hyz) _) le_rfl
  have hf : ∀ n, Monotone (f n) := fun n y z hyz =>
    min_le_min (mul_le_mul_of_nonneg_left (hramp hyz) n.cast_nonneg) le_rfl
  have hlim : ∀ r : BorelLottery a b,
      Filter.Tendsto (fun n => ∫ z, f n z ∂(r : Measure (Set.Icc a b))) Filter.atTop
        (nhds (∫ z, upperStep x z ∂(r : Measure (Set.Icc a b)))) := by
    intro r
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hf n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall fun z => ?_) (Filter.Eventually.of_forall fun z => ?_)
    · have h0 : 0 ≤ f n z :=
        le_min (mul_nonneg n.cast_nonneg (le_max_right _ _)) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_right _ _
    · by_cases hz : z ∈ Set.Ioi x
      · have hpos : 0 < (z : ℝ) - x := sub_pos.2 hz
        rw [upperStep, Set.indicator_of_mem hz]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((z : ℝ) - x))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have h1 : 1 ≤ (n : ℝ) * ((z : ℝ) - x) := by
          rw [div_lt_iff₀ hpos] at hN
          exact hN.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hpos.le)
        exact (min_eq_right (by rwa [max_eq_left hpos.le])).symm
      · have hle : (z : ℝ) - x ≤ 0 := sub_nonpos.2 (not_lt.1 hz)
        rw [upperStep, Set.indicator_of_notMem hz]
        refine tendsto_const_nhds.congr fun n => ?_
        simp [f, max_eq_right hle]
  have hlt : ∫ z, upperStep x z ∂(q : Measure (Set.Icc a b)) <
      ∫ z, upperStep x z ∂(p : Measure (Set.Icc a b)) := by
    rw [integral_upperStep, integral_upperStep]
    linarith
  obtain ⟨n, hn, hn0⟩ := (((hlim q).eventually_lt (hlim p) hlt).and
    (Filter.eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  -- the identity minus the ramp of slope one is still increasing
  have hg : Monotone fun z : Set.Icc a b => (z : ℝ) - (1 / n) * f n z := by
    intro y z hyz
    have hyz' : (y : ℝ) ≤ z := hyz
    have h1 : f n z - f n y ≤ n * ((z : ℝ) - y) := by
      have h2 : max ((z : ℝ) - x) 0 ≤ max ((y : ℝ) - x) 0 + (z - y) :=
        max_le (by linarith [le_max_left ((y : ℝ) - x) 0])
          (by linarith [le_max_right ((y : ℝ) - x) 0])
      have h3 : (n : ℝ) * max ((z : ℝ) - x) 0 ≤ n * max ((y : ℝ) - x) 0 + n * (z - y) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h2 hn'.le
      have h4 : 0 ≤ (n : ℝ) * (z - y) := mul_nonneg hn'.le (by linarith)
      have h5 : f n z ≤ f n y + n * (z - y) := by
        change _ ≤ min _ _ + _
        rw [← min_add_add_right]
        exact le_min ((min_le_left _ _).trans h3) ((min_le_right _ _).trans (by linarith))
      linarith
    have h6 : (1 / n : ℝ) * (f n z - f n y) ≤ z - y := by
      calc (1 / n : ℝ) * (f n z - f n y) ≤ 1 / n * (n * ((z : ℝ) - y)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = z - y := by field_simp
    dsimp only
    linarith
  have h1 := h.1 _ hg
  have hid : Monotone fun z : Set.Icc a b => (z : ℝ) := fun _ _ hxy => hxy
  have hsplit : ∀ r : BorelLottery a b,
      ∫ z : Set.Icc a b, ((z : ℝ) - (1 / n) * f n z) ∂(r : Measure (Set.Icc a b)) =
        ∫ z : Set.Icc a b, (z : ℝ) ∂(r : Measure (Set.Icc a b)) -
          (1 / n) * ∫ z, f n z ∂(r : Measure (Set.Icc a b)) := by
    intro r
    rw [integral_sub (borel_integrable_of_monotone hid r)
      ((borel_integrable_of_monotone (hf n) r).const_mul _), integral_const_mul]
  rw [hsplit, hsplit] at h1
  have h2 := mul_lt_mul_of_pos_left hn (show (0 : ℝ) < 1 / n by positivity)
  linarith

/-! ### The convex hull in the space of signed measures -/

/-- The signed measure of a Borel lottery. -/
noncomputable def borelSigned (p : BorelLottery a b) : SignedMeasure (Set.Icc a b) :=
  (p : Measure (Set.Icc a b)).toSignedMeasure

theorem borelSigned_injective : Function.Injective (borelSigned (a := a) (b := b)) :=
  fun _ _ h => ProbabilityMeasure.toMeasure_injective
    ((Measure.toSignedMeasure_eq_toSignedMeasure_iff).1 h)

theorem weightedSum_real {w : BorelLottery a b → ℝ} {A : Finset (BorelLottery a b)}
    (h0 : ∀ q ∈ A, 0 ≤ w q) (s : Set (Set.Icc a b)) :
    (weightedSum w A).real s = ∑ q ∈ A, w q * (q : Measure (Set.Icc a b)).real s := by
  rw [Measure.real, weightedSum, Measure.finsetSum_apply, ENNReal.toReal_sum fun q _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 q hq)]
  rfl

/-- **`mixtureHull A` is the convex hull `co(A)`** (Strzalecki, p. 59) of the elements of `A` as
points of the vector space of signed measures on `[a, b]`. -/
theorem mem_mixtureHull_iff_convexHull {A : Finset (BorelLottery a b)} {r : BorelLottery a b} :
    r ∈ mixtureHull A ↔ borelSigned r ∈ convexHull ℝ (borelSigned '' (A : Set (BorelLottery a b)))
    := by
  classical
  have hne : Nonempty (BorelLottery a b) := ⟨r⟩
  have hsum : ∀ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) →
      ((r : Measure (Set.Icc a b)) = weightedSum w A ↔
        ∑ q ∈ A, w q • borelSigned q = borelSigned r) := by
    intro w h0
    have happ : ∀ s, MeasurableSet s → (∑ q ∈ A, w q • borelSigned q) s =
        (weightedSum w A).real s := by
      intro s hs
      rw [weightedSum_real h0, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_apply, borelSigned, Measure.toSignedMeasure_apply_measurable hs,
        smul_eq_mul]
    constructor
    · intro h
      refine VectorMeasure.ext fun s hs => ?_
      rw [happ s hs, ← h, borelSigned, Measure.toSignedMeasure_apply_measurable hs]
    · intro h
      refine Measure.ext fun s hs => ?_
      have h1 := happ s hs
      rw [h, borelSigned, Measure.toSignedMeasure_apply_measurable hs] at h1
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).1 h1
      rw [weightedSum, Measure.finsetSum_apply]
      refine ENNReal.sum_ne_top.2 fun q _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [← Finset.coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨fun m => w (Function.invFun borelSigned m), ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using h0 q hq
    · rw [Finset.sum_image borelSigned_injective.injOn]
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using h1
    · rw [Finset.sum_image borelSigned_injective.injOn]
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using (hsum w h0).1 h
  · rintro ⟨w, h0, h1, h⟩
    rw [Finset.sum_image borelSigned_injective.injOn] at h1 h
    have h0' : ∀ q ∈ A, 0 ≤ w (borelSigned q) := fun q hq => h0 _ (Finset.mem_image_of_mem _ hq)
    exact ⟨fun q => w (borelSigned q), h0', h1, (hsum _ h0').2 h⟩

end Strzalecki.StochasticRisk
