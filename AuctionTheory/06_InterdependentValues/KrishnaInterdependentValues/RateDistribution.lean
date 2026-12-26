/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The distribution `L(y | x) = exp (-∫ r)` and its means

The calculus behind Krishna, *Auction Theory*, Proposition 6.3 (pp. 94-95), for a general rate `r`
on an interval `[0, ω]` or `[0, ω)` whose integral diverges at `0`. In the application `r(t) = g(t
| t) / G(t | t)`.

* `rateLaw r x` has the density `r(y) L(y | x)` on `(0, x]`; `rateLaw_cdf`: its distribution
  function is `L(· | x)`.
* `rateBid r W x` is the mean of `W` under this law, `∫₀ˣ W(y) dL(y | x)`.
* `rateBid_ae_hasDerivAt`: it satisfies `β' = r (W - β)` almost everywhere and is absolutely
  continuous. No continuity of `r` or `W` is used. With continuity the equation holds everywhere
  (`rateBid_hasDerivAt`).
* `rateBid` is (strictly) increasing and (strictly) below `W`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations

/-- The fundamental theorem of calculus for absolutely continuous functions, with a named
derivative. -/
theorem ac_integral_eq_sub {F F' : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (h : ∀ᵐ y, y ∈ Set.uIcc a b → HasDerivAt F (F' y) y) :
    IntervalIntegrable F' volume a b ∧ ∫ y in a..b, F' y = F b - F a := by
  have h' : ∀ᵐ y, y ∈ Set.uIoc a b → deriv F y = F' y :=
    h.mono fun y hy hyI => (hy (Set.uIoc_subset_uIcc hyI)).deriv
  refine ⟨hF.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_uIoc).2 h'
  · rw [← hF.integral_deriv_eq_sub]
    exact (intervalIntegral.integral_congr_ae h').symm

theorem ac_exp {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun y => Real.exp (F y)) a b := by
  obtain ⟨C, hC⟩ := hF.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (n := 1) (s := Set.Icc (-C)
      C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun y hy => abs_le.1 (hC y hy)) hF

/-- The points `t > 0` that lie strictly below some point of `C`. For `C = [0, ω]` this is
`(0, ω)`. -/
def innerPart (C : Set ℝ) : Set ℝ := {t | 0 < t ∧ ∃ x ∈ C, t < x}

theorem mem_innerPart {C : Set ℝ} {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ C) :
    t ∈ innerPart C := ⟨ht, x, hx, h⟩

theorem isOpen_innerPart (C : Set ℝ) : IsOpen (innerPart C) := by
  have : innerPart C = Set.Ioi 0 ∩ ⋃ x ∈ C, Set.Iio x := by
    ext t; simp [innerPart]
  rw [this]
  exact isOpen_Ioi.inter (isOpen_biUnion fun _ _ => isOpen_Iio)

/-- A rate `r` on an interval `C` with left endpoint `0`, such as `[0, ω]` or `[0, ω)`: it is
nonnegative, integrable away from `0`, and has an infinite integral at `0`. -/
structure IsRate (C : Set ℝ) (r : ℝ → ℝ) : Prop where
  mem_of_le : ∀ {t x : ℝ}, 0 ≤ t → t ≤ x → x ∈ C → t ∈ C
  mem_nonneg : ∀ x ∈ C, 0 ≤ x
  nonneg : ∀ t ∈ innerPart C, 0 ≤ r t
  int : ∀ a b, 0 < a → a ≤ b → b ∈ C → IntervalIntegrable r volume a b
  div : ∀ x ∈ C, 0 < x → ¬ IntegrableOn r (Set.Ioc 0 x)

/-- `exp (-∫_y^x r)`, equation (6.7) for `0 < y ≤ x`. -/
noncomputable def rateKernel (r : ℝ → ℝ) (y x : ℝ) : ℝ := Real.exp (-∫ t in y..x, r t)

/-- **`L(y | x)`** (Krishna, equation (6.7), p. 95) as a function of all real `y`: zero for `y ≤ 0`,
one for `y ≥ x`, and `exp (-∫_y^x r)` in between. -/
noncomputable def rateCdf (r : ℝ → ℝ) (y x : ℝ) : ℝ :=
  if y ≤ 0 then 0 else if x ≤ y then 1 else rateKernel r y x

/-- The law on `(0, x]` with density `r(y) L(y | x)`. -/
noncomputable def rateLaw (r : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 x)).withDensity fun y => ENNReal.ofReal (r y * rateKernel r y x)

/-- **`∫₀ˣ W(y) dL(y | x)`** (Krishna, Proposition 6.3, p. 94). -/
noncomputable def rateBid (r W : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, W y ∂(rateLaw r x)

theorem rateKernel_pos (r : ℝ → ℝ) (y x : ℝ) : 0 < rateKernel r y x := Real.exp_pos _

theorem rateKernel_self (r : ℝ → ℝ) (x : ℝ) : rateKernel r x x = 1 := by simp [rateKernel]

theorem mem_open_of_lt {ω : EReal} {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ closedSupport ω) :
    t ∈ openSupport ω := ⟨ht, lt_of_lt_of_le (by exact_mod_cast h) hx.2⟩

theorem mem_closed_of_le {ω : EReal} {t x : ℝ} (ht : 0 ≤ t) (h : t ≤ x) (hx : x ∈ closedSupport ω) :
    t ∈ closedSupport ω := ⟨ht, le_trans (by exact_mod_cast h) hx.2⟩

namespace IsRate

variable {C : Set ℝ} {r : ℝ → ℝ}

theorem innerPart_subset (hr : IsRate C r) : innerPart C ⊆ C := fun _ ht =>
  let ⟨h0, _, hx, h⟩ := ht
  hr.mem_of_le h0.le h.le hx

theorem int' (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ∈ C)
    (hbc : b ∈ C) : IntervalIntegrable r volume a b := by
  rcases le_total a b with h | h
  · exact hr.int a b ha h hbc
  · exact (hr.int b a hb h hac).symm

theorem kernel_mul (hr : IsRate C r) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hac : a ∈ C) (hbc : b ∈ C) (hcc : c ∈ C) :
    rateKernel r a b * rateKernel r b c = rateKernel r a c := by
  rw [rateKernel, rateKernel, rateKernel, ← Real.exp_add, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals (hr.int' ha hb hac hbc)
      (hr.int' hb hc hbc hcc)]

theorem integral_nonneg (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ∈ C) : 0 ≤ ∫ t in a..b, r t := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    hr.nonneg t (mem_innerPart (ha.trans ht.1) ht.2 hb)

theorem kernel_le_one (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ∈ C) : rateKernel r a b ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (hr.integral_nonneg ha hab hb))

theorem kernel_mono (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) : rateKernel r a x ≤ rateKernel r b x := by
  have hb := ha.trans_le hab
  have hbc := hr.mem_of_le hb.le hbx hx
  rw [← hr.kernel_mul ha hb (hb.trans_le hbx) (hr.mem_of_le ha.le hab hbc) hbc hx]
  exact mul_le_of_le_one_left (rateKernel_pos _ _ _).le (hr.kernel_le_one ha hab hbc)

/-- `y ↦ L(y | x)` is absolutely continuous, with derivative `r(y) L(y | x)`. -/
theorem kernel_ac (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    AbsolutelyContinuousOnInterval (fun y => rateKernel r y x) a b ∧
      ∀ᵐ y, y ∈ Set.uIcc a b → HasDerivAt (fun y => rateKernel r y x) (r y * rateKernel r y x) y
          := by
  have h := hr.int a x ha (hab.trans hbx) hx
  have hxI : x ∈ Set.uIcc a x := Set.right_mem_uIcc
  have hsub : Set.uIcc a b ⊆ Set.uIcc a x := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbx)]; exact Set.Icc_subset_Icc_right hbx
  have e : (fun y => rateKernel r y x) = fun y => Real.exp (∫ t in x..y, r t) := by
    funext y; rw [rateKernel, intervalIntegral.integral_symm, neg_neg]
  rw [e]
  refine ⟨ac_exp ((h.absolutelyContinuousOnInterval_intervalIntegral hxI).mono hsub), ?_⟩
  filter_upwards [h.ae_hasDerivAt_integral] with y hy hyI
  rw [show r y * rateKernel r y x = Real.exp (∫ t in x..y, r t) * r y by
    rw [mul_comm]; exact congrArg (· * r y) (congrFun e y)]
  exact (hy (hsub hyI) x hxI).exp

/-- The mass of `(a, b]` under `L(· | x)`. -/
theorem integral_kernel (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    IntervalIntegrable (fun y => r y * rateKernel r y x) volume a b ∧
      ∫ y in a..b, r y * rateKernel r y x = rateKernel r b x - rateKernel r a x :=
  ac_integral_eq_sub (hr.kernel_ac ha hab hbx hx).1 (hr.kernel_ac ha hab hbx hx).2

theorem density_nonneg (hr : IsRate C r) {x : ℝ} (hx : x ∈ C) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 x)), 0 ≤ r y * rateKernel r y x := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) x)] with y hy hyI
  exact mul_nonneg (hr.nonneg y (mem_innerPart hyI.1 (lt_of_le_of_ne hyI.2 hy) hx))
    (rateKernel_pos _ _ _).le

/-- **`L(0 | x) = 0`** (Krishna, p. 95), as a limit. -/
theorem tendsto_kernel (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    Tendsto (fun a => rateKernel r a x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨a₀, ha₀, hC⟩ : ∃ a₀ ∈ Set.Ioc 0 x, C ≤ ∫ t in a₀..x, r t := by
    by_contra hcon
    push Not at hcon
    refine hr.div x hx hx0 ?_
    have hs : ∀ n : ℕ, x / (n + 1) ∈ Set.Ioc 0 x := fun n =>
      ⟨by positivity, div_le_self hx0.le (by simp)⟩
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) (l := atTop)
      (a := fun n : ℕ => x / (n + 1)) (fun n => ?_) ?_ (.of_forall fun n => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs n).2).1
        (hr.int _ x (hs n).1 (hs n).2 hx)
    · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
    · refine le_of_eq_of_le ?_ (hcon _ (hs n)).le
      rw [intervalIntegral.integral_of_le (hs n).2, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      exact Real.norm_of_nonneg (hr.nonneg t (mem_innerPart ((hs n).1.trans ht.1) ht.2 hx))
  filter_upwards [Ioo_mem_nhdsGT ha₀.1] with a ha
  have h1 := hr.integral_nonneg ha.1 ha.2.le (hr.mem_of_le ha₀.1.le ha₀.2 hx)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hr.int a a₀ ha.1 ha.2.le (hr.mem_of_le ha₀.1.le ha₀.2 hx)) (hr.int a₀ x ha₀.1 ha₀.2 hx)
  linarith

theorem tendsto_div_nat {x : ℝ} (hx0 : 0 < x) :
    Tendsto (fun n : ℕ => x / (n + 1)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
  · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
  · exact Set.mem_Ioi.2 (by positivity)

/-- The density of `L(· | x)` is integrable. -/
theorem integrableOn_density (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IntegrableOn (fun y => r y * rateKernel r y x) (Set.Ioc 0 x) := by
  have hs : ∀ n : ℕ, x / (n + 1) ∈ Set.Ioc 0 x := fun n =>
    ⟨by positivity, div_le_self hx0.le (by simp)⟩
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 1) (l := atTop)
    (a := fun n : ℕ => x / (n + 1)) (fun n => ?_)
    (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_div_nat hx0)) (.of_forall fun n => ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs n).2).1
      (hr.integral_kernel (hs n).1 (hs n).2 le_rfl hx).1
  · have h := (hr.integral_kernel (hs n).1 (hs n).2 le_rfl hx).2
    rw [rateKernel_self, intervalIntegral.integral_of_le (hs n).2] at h
    refine le_of_eq_of_le ?_ (h.le.trans (sub_le_self _ (rateKernel_pos _ _ _).le))
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (hs n).1.le) le_rfl)
      (hr.density_nonneg hx)] with y hy using Real.norm_of_nonneg hy

/-- The mass of `(0, b]` under `L(· | x)` is `L(b | x)`. -/
theorem integral_density (hr : IsRate C r) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    ∫ y in Set.Ioc 0 b, r y * rateKernel r y x = rateKernel r b x := by
  have hx0 := hb.trans_le hbx
  have hi : IntervalIntegrable (fun y => r y * rateKernel r y x) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2
      ((hr.integrableOn_density hx0 hx).mono_set (Set.Ioc_subset_Ioc_right hbx))
  have h1 : Tendsto (fun a => ∫ y in a..b, r y * rateKernel r y x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in (0 : ℝ)..b, r y * rateKernel r y x)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := b)
      (f := fun y => r y * rateKernel r y x) (μ := volume) (by
        rw [Set.uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1 hi)
    have h0 := hc 0 Set.left_mem_uIcc
    rw [Set.uIcc_of_le hb.le] at h0
    exact h0.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hb)
      Set.Ioo_subset_Icc_self))
  have h2 : Tendsto (fun a => ∫ y in a..b, r y * rateKernel r y x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (rateKernel r b x - 0)) := by
    refine ((tendsto_const_nhds (x := rateKernel r b x)).sub (hr.tendsto_kernel hx0 hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact (hr.integral_kernel ha.1 ha.2.le hbx hx).2.symm
  rw [← intervalIntegral.integral_of_le hb.le, tendsto_nhds_unique h1 h2, sub_zero]

/-- Integrals under the law `L(· | x)` as integrals with its density. -/
theorem integral_rateLaw (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C)
    (W : ℝ → ℝ) :
    ∫ y, W y ∂(rateLaw r x) = ∫ y in Set.Ioc 0 x, W y * (r y * rateKernel r y x) := by
  rw [rateLaw, integral_withDensity_eq_integral_toReal_smul₀
    (hr.integrableOn_density hx0 hx).1.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((hr.density_nonneg hx).mono fun y hy => ?_)
  simp only [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]

/-- **`L(· | x)` is a distribution function on `[0, x]`** (Krishna, p. 95): the law with density
`r(y) L(y | x)` on `(0, x]` is a probability measure whose distribution function is `L(· | x)`. -/
theorem rateLaw_cdf (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IsProbabilityMeasure (rateLaw r x) ∧ (∀ᵐ y ∂(rateLaw r x), y ∈ Set.Ioc 0 x) ∧
      ∀ y, (rateLaw r x).real (Set.Iic y) = rateCdf r y x := by
  have hm : ∀ S : Set ℝ, MeasurableSet S → rateLaw r x S =
      ENNReal.ofReal (∫ y in S ∩ Set.Ioc 0 x, r y * rateKernel r y x) := fun S hS => by
    rw [rateLaw, withDensity_apply _ hS, Measure.restrict_restrict hS,
      ofReal_integral_eq_lintegral_ofReal ((hr.integrableOn_density hx0 hx).mono_set
        Set.inter_subset_right) (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl)
          (hr.density_nonneg hx))]
  have hsupp : ∀ᵐ y ∂(rateLaw r x), y ∈ Set.Ioc 0 x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  refine ⟨⟨?_⟩, hsupp, fun y => ?_⟩
  · rw [hm _ MeasurableSet.univ, Set.univ_inter, hr.integral_density hx0 le_rfl hx, rateKernel_self,
      ENNReal.ofReal_one]
  · rw [measureReal_def, hm _ measurableSet_Iic, rateCdf]
    rcases le_or_gt y 0 with hy | hy
    · have : Set.Iic y ∩ Set.Ioc 0 x = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => absurd (hs.2.1.trans_le hs.1) (not_lt.2 hy)
      simp only [this, hy, ↓reduceIte, Measure.restrict_empty, integral_zero_measure,
        ENNReal.ofReal_zero, ENNReal.toReal_zero]
    · simp only [not_le.2 hy, ↓reduceIte]
      rcases le_or_gt x y with hxy | hxy
      · have : Set.Iic y ∩ Set.Ioc 0 x = Set.Ioc 0 x :=
          Set.inter_eq_right.2 fun s hs => hs.2.trans hxy
        simp only [this, hxy, ↓reduceIte, hr.integral_density hx0 le_rfl hx, rateKernel_self,
          ENNReal.ofReal_one, ENNReal.toReal_one]
      · have : Set.Iic y ∩ Set.Ioc 0 x = Set.Ioc 0 y := by
          ext s; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hxy.le⟩⟩
        simp only [this, not_le.2 hxy, ↓reduceIte, hr.integral_density hy hxy.le hx,
          ENNReal.toReal_ofReal (rateKernel_pos _ _ _).le]

/-- **`L(· | x')` dominates `L(· | x)`** for `x ≤ x'` (Krishna, p. 95). -/
theorem rateCdf_antitone (hr : IsRate C r) {x x' : ℝ} (hx0 : 0 < x) (h : x ≤ x')
    (hx : x' ∈ C) (y : ℝ) : rateCdf r y x' ≤ rateCdf r y x := by
  unfold rateCdf
  have hxc := hr.mem_of_le hx0.le h hx
  split_ifs with h1 h2 h3 h3
  · exact le_rfl
  · exact le_rfl
  · exact absurd (h.trans h2) h3
  · exact hr.kernel_le_one (not_le.1 h1) (not_le.1 h2).le hx
  · have hy := not_le.1 h1
    have hyx := (not_le.1 h3).le
    rw [← hr.kernel_mul hy hx0 (hx0.trans_le h) (hr.mem_of_le hy.le hyx hxc) hxc hx]
    exact mul_le_of_le_one_right (rateKernel_pos _ _ _).le (hr.kernel_le_one hx0 h hx)

/-! ### The mean of `W` -/

variable {W : ℝ → ℝ}

theorem rateBid_zero (r W : ℝ → ℝ) : rateBid r W 0 = 0 := by
  simp [rateBid, rateLaw]

theorem integrableOn_bid (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IntegrableOn (fun y => W y * (r y * rateKernel r y x)) (Set.Ioc 0 x) := by
  have hsub : Set.Ioc 0 x ⊆ C := fun y hy => hr.mem_of_le hy.1.le hy.2 hx
  refine (hr.integrableOn_density hx0 hx).bdd_mul (c := W x)
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hW.mono hsub)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy => ?_)
  rw [Real.norm_of_nonneg (hW0 y (hsub hy))]
  exact hW (hsub hy) hx hy.2

theorem rateBid_nonneg (hr : IsRate C r) (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ}
    (hx : x ∈ C) : 0 ≤ rateBid r W x := by
  rcases (hr.mem_nonneg _ hx).eq_or_lt with h | hx0
  · rw [← h, rateBid_zero]
  · refine integral_nonneg_of_ae ?_
    exact (hr.rateLaw_cdf hx0 hx).2.1.mono fun y hy => hW0 y (hr.mem_of_le hy.1.le hy.2 hx)

/-- The mean is a mixture of values below `W(y)` and values below `W(x)`. -/
theorem rateBid_le_mix (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ C) :
    rateBid r W x ≤ W y * rateKernel r y x + W x * (1 - rateKernel r y x) := by
  have hx0 := hy.trans_le hyx
  have hi := hr.integrableOn_bid hW hW0 hx0 hx
  have hd := hr.integrableOn_density hx0 hx
  have hyc := hr.mem_of_le hy.le hyx hx
  have hsplit : Set.Ioc 0 x = Set.Ioc 0 y ∪ Set.Ioc y x := (Set.Ioc_union_Ioc_eq_Ioc hy.le hyx).symm
  have hdisj : Disjoint (Set.Ioc 0 y) (Set.Ioc y x) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have s1 : Set.Ioc 0 y ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_right hyx
  have s2 : Set.Ioc y x ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_left hy.le
  rw [rateBid, hr.integral_rateLaw hx0 hx]
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj measurableSet_Ioc (hi.mono_set s1) (hi.mono_set s2)]
  have hnn := hr.density_nonneg hx
  refine add_le_add ?_ ?_
  · rw [← hr.integral_density hy hyx hx, ← integral_const_mul]
    refine integral_mono_ae (hi.mono_set s1) ((hd.mono_set s1).const_mul _) ?_
    filter_upwards [ae_mono (Measure.restrict_mono s1 le_rfl) hnn,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact mul_le_mul_of_nonneg_right (hW (hr.mem_of_le hsI.1.le hsI.2 hyc) hyc hsI.2) hs
  · rw [← rateKernel_self r x, ← (hr.integral_kernel hy hyx le_rfl hx).2,
      intervalIntegral.integral_of_le hyx, ← integral_const_mul]
    refine integral_mono_ae (hi.mono_set s2) ((hd.mono_set s2).const_mul _) ?_
    filter_upwards [ae_mono (Measure.restrict_mono s2 le_rfl) hnn,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact mul_le_mul_of_nonneg_right
      (hW (hr.mem_of_le (hy.trans hsI.1).le hsI.2 hx) hx hsI.2) hs

/-- `∫₀ˣ W dL(· | x) ≤ W(x)` (Krishna, p. 94: `v(x, x) - β(x) ≥ 0`). -/
theorem rateBid_le (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx : x ∈ C) :
    rateBid r W x ≤ W x := by
  rcases (hr.mem_nonneg _ hx).eq_or_lt with h | hx0
  · rw [← h, rateBid_zero]; exact hW0 0 (h ▸ hx)
  · have := hr.rateBid_le_mix hW hW0 hx0 le_rfl hx
    rwa [rateKernel_self, sub_self, mul_zero, add_zero, mul_one] at this

/-- Strict bid shading if `W` is strictly increasing. -/
theorem rateBid_lt (hr : IsRate C r) (hW : StrictMonoOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    rateBid r W x < W x := by
  have h2 : x / 2 < x := by linarith
  have h := hr.rateBid_le_mix hW.monotoneOn hW0 (half_pos hx0) h2.le hx
  have h3 := hW (hr.mem_of_le (half_pos hx0).le h2.le hx) hx h2
  nlinarith [rateKernel_pos r (x / 2) x]

/-- How the mean changes with `x`. -/
theorem rateBid_eq (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hx : x ∈ C) :
    rateBid r W x = rateKernel r a x *
      (rateBid r W a + ∫ s in a..x, W s * r s * Real.exp (∫ t in a..s, r t)) := by
  have hx0 := ha.trans_le hax
  have hac := hr.mem_of_le ha.le hax hx
  have hi := hr.integrableOn_bid hW hW0 hx0 hx
  have s1 : Set.Ioc 0 a ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_right hax
  have s2 : Set.Ioc a x ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_left ha.le
  rw [rateBid, rateBid, hr.integral_rateLaw hx0 hx, hr.integral_rateLaw ha hac]
  conv_lhs => rw [(Set.Ioc_union_Ioc_eq_Ioc ha.le hax).symm]
  rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi.mono_set s1)
    (hi.mono_set s2), mul_add, intervalIntegral.integral_of_le hax, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← hr.kernel_mul hs.1 ha hx0 (hr.mem_of_le hs.1.le hs.2 hac) hac hx]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 := ha.trans hs.1
    have hsc := hr.mem_of_le hs0.le hs.2 hx
    rw [← hr.kernel_mul hs0 ha hx0 hsc hac hx, rateKernel, intervalIntegral.integral_symm, neg_neg]
    ring

/-- **The differential equation `β' = r (W - β)`** (Krishna, equation (6.6), p. 94): the mean
`β(x) = ∫₀ˣ W dL(· | x)` is absolutely continuous on every interval `[a, b]` with `0 < a`, and
satisfies the equation at almost every point. -/
theorem rateBid_ae_hasDerivAt (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ∈ C) :
    AbsolutelyContinuousOnInterval (rateBid r W) a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt (rateBid r W) (r x * (W x - rateBid r W x)) x := by
  have hac := hr.mem_of_le ha.le hab.le hb
  have hrI := hr.int a b ha hab.le hb
  have hP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := a) Set.left_mem_uIcc
  have hE := ac_exp hP
  have hsub : Set.uIoc a b ⊆ C := by
    rw [Set.uIoc_of_le hab.le]
    exact fun y hy => hr.mem_of_le (ha.trans hy.1).le hy.2 hb
  have hI : IntervalIntegrable (fun s => W s * r s * Real.exp (∫ t in a..s, r t)) volume a b := by
    refine IntervalIntegrable.mul_continuousOn ?_ hE.continuousOn
    rw [intervalIntegrable_iff] at hrI ⊢
    refine hrI.bdd_mul (c := W b)
      (aemeasurable_restrict_of_monotoneOn measurableSet_uIoc (hW.mono hsub)).aestronglyMeasurable
        ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (hW0 y (hsub hy))]
    rw [Set.uIoc_of_le hab.le] at hy hsub
    exact hW (hsub hy) hb hy.2
  have hN := hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) Set.left_mem_uIcc
  set F : ℝ → ℝ := fun x => Real.exp (-∫ t in a..x, r t) *
    (rateBid r W a + ∫ s in a..x, W s * r s * Real.exp (∫ t in a..s, r t))
  have hEq : Set.EqOn (rateBid r W) F (Set.uIcc a b) := fun x hx => by
    rw [Set.uIcc_of_le hab.le] at hx
    exact hr.rateBid_eq hW hW0 ha hx.1 (hr.mem_of_le (ha.le.trans hx.1) hx.2 hb)
  have hFac : AbsolutelyContinuousOnInterval F a b :=
    (ac_exp hP.neg).mul (((LipschitzWith.const (rateBid r W a)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval).add hN)
  refine ⟨hFac.congr hEq.symm, ?_⟩
  filter_upwards [hrI.ae_hasDerivAt_integral, hI.ae_hasDerivAt_integral,
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) a),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) b)] with x h1 h2 h3 h4 hx
  have d1 := h1 hx a Set.left_mem_uIcc
  have d2 := h2 hx a Set.left_mem_uIcc
  have hd : HasDerivAt F (r x * (W x - F x)) x := by
    have := (d1.neg.exp).mul (d2.const_add (rateBid r W a))
    refine this.congr_deriv ?_
    have he : Real.exp (-∫ t in a..x, r t) * Real.exp (∫ t in a..x, r t) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [F, Pi.neg_apply]
    linear_combination (W x * r x) * he
  rw [hEq hx]
  refine hd.congr_of_eventuallyEq ?_
  rw [Set.uIcc_of_le hab.le] at hx hEq
  have hnh : Set.Icc a b ∈ nhds x := Icc_mem_nhds (lt_of_le_of_ne hx.1 fun h => h3 h.symm)
    (lt_of_le_of_ne hx.2 h4)
  filter_upwards [hnh] with y hy using hEq hy

/-- The differential equation in integrated form. -/
theorem rateBid_sub (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ∈ C) :
    IntervalIntegrable (fun x => r x * (W x - rateBid r W x)) volume a b ∧
      ∫ x in a..b, r x * (W x - rateBid r W x) = rateBid r W b - rateBid r W a :=
  ac_integral_eq_sub (hr.rateBid_ae_hasDerivAt hW hW0 ha hab hb).1
    (hr.rateBid_ae_hasDerivAt hW hW0 ha hab hb).2

/-- **`β` is nondecreasing.** -/
theorem rateBid_monotoneOn (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) : MonotoneOn (rateBid r W) (C) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  rcases (hr.mem_nonneg _ ha).eq_or_lt with h | ha0
  · rw [← h, rateBid_zero]; exact hr.rateBid_nonneg hW0 hb
  · rw [← sub_nonneg, ← (hr.rateBid_sub hW hW0 ha0 hab hb).2, intervalIntegral.integral_of_le
      hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
    have hxo := mem_innerPart (ha0.trans hx.1) hx.2 hb
    exact mul_nonneg (hr.nonneg x hxo) (sub_nonneg.2
      (hr.rateBid_le hW hW0 (hr.innerPart_subset hxo)))

/-- **`β` is strictly increasing** if the rate is positive and `W` is strictly increasing. -/
theorem rateBid_strictMonoOn (hr : IsRate C r) (hpos : ∀ t ∈ innerPart C, 0 < r t)
    (hW : StrictMonoOn W (C)) (hW0 : ∀ y ∈ C, 0 ≤ W y) :
    StrictMonoOn (rateBid r W) (C) := by
  have key : ∀ a, 0 < a → ∀ b ∈ C, a < b → rateBid r W a < rateBid r W b := by
    intro a ha0 b hb hab
    obtain ⟨hi, he⟩ := hr.rateBid_sub hW.monotoneOn hW0 ha0 hab hb
    rw [← sub_pos, ← he]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun x hx => ?_) hab
    have hxo := mem_innerPart (ha0.trans hx.1) hx.2 hb
    exact mul_pos (hpos x hxo) (sub_pos.2
      (hr.rateBid_lt hW hW0 hxo.1 (hr.innerPart_subset hxo)))
  intro a ha b hb hab
  rcases (hr.mem_nonneg _ ha).eq_or_lt with h | ha0
  · subst h
    have h2 := half_pos hab
    exact (hr.rateBid_monotoneOn hW.monotoneOn hW0 ha
      (hr.mem_of_le h2.le (half_le_self hab.le) hb) h2.le).trans_lt
      (key (b / 2) h2 b hb (half_lt_self hab))
  · exact key a ha0 b hb hab

/-- **Equation (6.6) at every point** at which `r` and `W` are continuous. -/
theorem rateBid_hasDerivAt (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) (hrc : ContinuousOn r (innerPart C))
    (hWc : ContinuousOn W (innerPart C)) {x : ℝ} (hx : x ∈ innerPart C) :
    HasDerivAt (rateBid r W) (r x * (W x - rateBid r W x)) x := by
  have hopen := (isOpen_innerPart C).mem_nhds hx
  obtain ⟨a, b, hxab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hopen
  obtain ⟨a', ha1, ha2⟩ := exists_between hxab.1
  obtain ⟨b', hb1, hb2⟩ := exists_between hxab.2
  have ho : ∀ y ∈ Set.Icc a' b', y ∈ innerPart C := fun y hy =>
    hsub ⟨ha1.trans_le hy.1, hy.2.trans_lt hb2⟩
  have hab : a' < b' := ha2.trans hb1
  have ha0 : 0 < a' := (ho a' ⟨le_rfl, hab.le⟩).1
  have hbc := hr.innerPart_subset (ho b' ⟨hab.le, le_rfl⟩)
  have hAC := (hr.rateBid_ae_hasDerivAt hW hW0 ha0 hab hbc).1
  have hxI : Set.Icc a' b' ∈ nhds x := Icc_mem_nhds ha2 hb1
  have hcD : ContinuousOn (fun y => r y * (W y - rateBid r W y)) (Set.Icc a' b') := by
    have hc := hAC.continuousOn
    rw [Set.uIcc_of_le hab.le] at hc
    exact (hrc.mono ho).mul ((hWc.mono ho).sub hc)
  have hint : IntervalIntegrable (fun y => r y * (W y - rateBid r W y)) volume a' x :=
    ContinuousOn.intervalIntegrable (hcD.mono (by
      rw [Set.uIcc_of_le ha2.le]; exact Set.Icc_subset_Icc_right hb1.le))
  have hd : HasDerivAt (fun y => ∫ s in a'..y, r s * (W s - rateBid r W s))
      (r x * (W x - rateBid r W x)) x :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcD.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono (by
        rw [nhdsWithin_eq_nhds.2 hxI])) (hcD.continuousAt hxI)
  refine (hd.const_add (rateBid r W a')).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha2 hb1] with y hy
  rw [(hr.rateBid_sub hW hW0 ha0 hy.1 (hr.mem_of_le (ha0.trans hy.1).le hy.2.le hbc)).2]
  ring

end IsRate

end Krishna.InterdependentValues
