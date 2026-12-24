/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.AllPayAuction
import KrishnaLinkagePrinciple.IndependentEquivalence
import KrishnaInterdependentValues.TwoBidders

/-!
# Two bidders with a bilinear density of the signals

A family of examples for Chapter 7 of Krishna, *Auction Theory*: two bidders with signals
in `[0, 1]` and joint density `c₀ + c₁ (x + y) + c₂ x y`, with nonnegative coefficients,
`c₁² ≤ c₀ c₂` and `c₀ + c₁ + c₂ / 4 = 1`. The signals are affiliated, and
they are independent if `c₁² = c₀ c₂`.

* `bilinearModel h`: the symmetric model with private values `u(x, y) = x`.
* `bilinear_regular`: the conditions for the first-price auction; `bilinear_highestCdf`,
  `bilinear_highestDensity`: `G(z | x)` and `g(z | x)`.
* `bilinear_allPayRegular`: the condition for the all-pay auction, that `v(·, y) g(y | ·)` is
  nondecreasing (p. 111), holds for every member of the family.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The coefficients of a bilinear density on `[0, 1]²`. -/
structure IsBilinear (c₀ c₁ c₂ : ℝ) : Prop where
  nonneg₀ : 0 ≤ c₀
  nonneg₁ : 0 ≤ c₁
  nonneg₂ : 0 ≤ c₂
  det : c₁ ^ 2 ≤ c₀ * c₂
  total : c₀ + c₁ + c₂ / 4 = 1

/-- The bilinear density `c₀ + c₁ (x + y) + c₂ x y` on `[0, 1]²`. -/
noncomputable def bilinear (c₀ c₁ c₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ)).indicator
    (fun p => c₀ + c₁ * (p.1 + p.2) + c₂ * (p.1 * p.2)) p

/-- `∫₀ᶻ (c₀ + c₁ (t + s) + c₂ t s) ds`. -/
noncomputable def bilinearMass (c₀ c₁ c₂ t z : ℝ) : ℝ :=
  c₀ * z + c₁ * (t * z + z ^ 2 / 2) + c₂ * (t * (z ^ 2 / 2))

variable {c₀ c₁ c₂ : ℝ}

theorem bilinear_of_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    bilinear c₀ c₁ c₂ (a, b) = c₀ + c₁ * (a + b) + c₂ * (a * b) :=
  Set.indicator_of_mem (s := Set.Icc 0 1 ×ˢ Set.Icc 0 1) ⟨ha, hb⟩ _

theorem bilinear_of_notMem {a b : ℝ} (h : a ∉ Set.Icc (0 : ℝ) 1 ∨ b ∉ Set.Icc (0 : ℝ) 1) :
    bilinear c₀ c₁ c₂ (a, b) = 0 :=
  Set.indicator_of_notMem (fun h' => h.elim (fun h => h h'.1) fun h => h h'.2) _

theorem measurable_bilinear : Measurable (bilinear c₀ c₁ c₂) :=
  Measurable.indicator (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)

/-- Integrals of the density over `(-∞, z]`. -/
theorem setIntegral_bilinear {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ → ℝ} : ∫ s in Set.Iic z, h s * bilinear c₀ c₁ c₂ (t, s) =
      ∫ s in (0 : ℝ)..z, h s * (c₀ + c₁ * (t + s) + c₂ * (t * s)) := by
  rw [intervalIntegral.integral_of_le hz.1, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc 0 z
  · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Set.Iic z from hs.2),
      bilinear_of_mem ht (⟨hs.1, hs.2.trans hz.2⟩ : s ∈ Set.Icc (0 : ℝ) 1)]
  · rw [Set.indicator_of_notMem hs]
    by_cases h1 : s ∈ Set.Iic z
    · rw [Set.indicator_of_mem h1, bilinear_of_notMem (Or.inr fun h2 => hs ⟨h2.1, h1⟩), mul_zero]
    · rw [Set.indicator_of_notMem h1]

theorem integral_bilinear {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in Set.Iic z, bilinear c₀ c₁ c₂ (t, s) = bilinearMass c₀ c₁ c₂ t z := by
  have h := setIntegral_bilinear (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) ht hz (h := fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have hd : ∀ s ∈ Set.uIcc 0 z, HasDerivAt (fun z => bilinearMass c₀ c₁ c₂ t z)
      (c₀ + c₁ * (t + s) + c₂ * (t * s)) s := fun s _ => by
    unfold bilinearMass
    have h1 := hasDerivAt_id' s
    have h2 := (hasDerivAt_pow 2 s).div_const 2
    refine (((h1.const_mul c₀).add (((h1.const_mul t).add h2).const_mul c₁)).add
      ((h2.const_mul t).const_mul c₂)).congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [bilinearMass]

theorem integral_bilinear_total {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s, bilinear c₀ c₁ c₂ (t, s) = bilinearMass c₀ c₁ c₂ t 1 := by
  rw [← integral_bilinear ht ⟨zero_le_one, le_rfl⟩]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
  exact bilinear_of_notMem (Or.inr fun h => hs h.2)

namespace IsBilinear

theorem nonneg (h : IsBilinear c₀ c₁ c₂) (p : ℝ × ℝ) : 0 ≤ bilinear c₀ c₁ c₂ p := by
  refine Set.indicator_nonneg (fun p hp => ?_) p
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  have h4 : 0 ≤ p.1 := hp.1.1
  have h5 : 0 ≤ p.2 := hp.2.1
  positivity

theorem le_bound (h : IsBilinear c₀ c₁ c₂) (p : ℝ × ℝ) :
    bilinear c₀ c₁ c₂ p ≤ c₀ + c₁ * 2 + c₂ := by
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  by_cases hp : p ∈ (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ))
  · rw [bilinear, Set.indicator_of_mem hp]
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hp
    have h8 : p.1 * p.2 ≤ 1 := by nlinarith [mul_le_mul h5 h7 h6 zero_le_one]
    nlinarith [mul_le_mul_of_nonneg_left h8 h3, mul_le_mul_of_nonneg_left (add_le_add h5 h7) h2]
  · rw [bilinear, Set.indicator_of_notMem hp]; positivity

/-- The signals are affiliated. -/
theorem affiliated (h : IsBilinear c₀ c₁ c₂) : Affiliated (bilinear c₀ c₁ c₂) := by
  refine AffiliatedOn.indicator (fun p hp q hq => ?_) (isSublattice_prod_set
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩) fun p hp => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have hd := sub_nonneg.2 h.det
    rcases le_total a a' with h1 | h1 <;> rcases le_total b b' with h2 | h2
    · simp only [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]
      linarith
    · simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
    · simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
    · simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]
      linarith
  · have h1 := h.nonneg p
    rwa [bilinear, Set.indicator_of_mem hp] at h1

theorem integrable_slice (h : IsBilinear c₀ c₁ c₂) (t : ℝ) :
    Integrable fun s => bilinear c₀ c₁ c₂ (t, s) := by
  have h1 : IntegrableOn (fun s => bilinear c₀ c₁ c₂ (t, s)) (Set.Icc 0 1) :=
    Integrable.of_bound (measurable_bilinear.comp measurable_prodMk_left).aestronglyMeasurable
      (c₀ + c₁ * 2 + c₂) (.of_forall fun s => by
        rw [Real.norm_of_nonneg (h.nonneg _)]; exact h.le_bound _)
  refine (integrable_indicator_iff measurableSet_Icc).2 h1 |>.congr (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact Set.indicator_of_mem hs _
  · exact (Set.indicator_of_notMem hs _).trans (bilinear_of_notMem (Or.inr hs)).symm

theorem integral_eq_one (h : IsBilinear c₀ c₁ c₂) : ∫ p, bilinear c₀ c₁ c₂ p = 1 := by
  have hi : Integrable (bilinear c₀ c₁ c₂) (volume.prod volume) := by
    have h1 : IntegrableOn (bilinear c₀ c₁ c₂) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
        (volume.prod volume) := by
      refine IntegrableOn.of_bound ?_ measurable_bilinear.aestronglyMeasurable (c₀ + c₁ * 2 + c₂)
        (.of_forall fun s => by rw [Real.norm_of_nonneg (h.nonneg _)]; exact h.le_bound _)
      rw [Measure.prod_prod]; simp
    refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 h1 |>.congr
      (.of_forall fun p => ?_)
    by_cases hp : p ∈ (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ))
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, bilinear, Set.indicator_of_notMem hp]
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have e1 : ∀ t, ∫ s, bilinear c₀ c₁ c₂ (t, s) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t => bilinearMass c₀ c₁ c₂ t 1) t := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, integral_bilinear_total ht]
    · rw [Set.indicator_of_notMem ht]
      simp only [bilinear_of_notMem (Or.inl ht), integral_zero]
  simp only [e1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => c₀ * t + c₁ * (t ^ 2 / 2 + t / 2) + c₂ / 2 * (t ^ 2 / 2))
      (bilinearMass c₀ c₁ c₂ t 1) t := fun t _ => by
    have h1 := hasDerivAt_id' t
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    refine (((h1.const_mul c₀).add ((h2.add (h1.div_const 2)).const_mul c₁)).add
      (h2.const_mul (c₂ / 2))).congr_deriv ?_
    unfold bilinearMass
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold bilinearMass; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := h.total
  norm_num
  linarith

theorem pairData (h : IsBilinear c₀ c₁ c₂) :
    PairData 1 (bilinear c₀ c₁ c₂) fun p => p.1 where
  pos := one_pos
  meas := measurable_bilinear
  nonneg := h.nonneg
  one := h.integral_eq_one
  symm a b := by
    by_cases ha : a ∈ Set.Icc (0 : ℝ) 1
    · by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
      · rw [bilinear_of_mem ha hb, bilinear_of_mem hb ha]; ring
      · rw [bilinear_of_notMem (Or.inr hb), bilinear_of_notMem (Or.inl hb)]
    · rw [bilinear_of_notMem (Or.inl ha), bilinear_of_notMem (Or.inr ha)]
  aff := h.affiliated
  zero _ _ := bilinear_of_notMem
  q_meas := measurable_fst
  q_mono _ _ _ _ _ haa _ _ _ _ := haa
  q_zero := rfl

theorem mass_pos (h : IsBilinear c₀ c₁ c₂) {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hz : 0 < z)
    (hz1 : z ≤ 1) : 0 < bilinearMass c₀ c₁ c₂ t z := by
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  have h4 : t * z ^ 2 * (c₀ + c₁ + c₂ / 4) ≤ bilinearMass c₀ c₁ c₂ t z := by
    have h5 : t * z ^ 2 ≤ z := by nlinarith [mul_pos hz hz]
    have h6 : t * z ^ 2 ≤ t * z + z ^ 2 / 2 := by nlinarith [mul_pos ht hz, sq_nonneg z]
    have h7 : t * z ^ 2 / 4 ≤ t * (z ^ 2 / 2) := by nlinarith [mul_pos ht (pow_pos hz 2)]
    unfold bilinearMass
    nlinarith [mul_le_mul_of_nonneg_left h5 h1, mul_le_mul_of_nonneg_left h6 h2,
      mul_le_mul_of_nonneg_left h7 h3]
  rw [h.total, mul_one] at h4
  exact (mul_pos ht (pow_pos hz 2)).trans_le h4

end IsBilinear

/-! ### The model -/

/-- Two bidders with a bilinear density of the signals and private values. -/
noncomputable def bilinearModel (h : IsBilinear c₀ c₁ c₂) : SymmetricModel 0 := pairModel h.pairData

variable (h : IsBilinear c₀ c₁ c₂)

theorem bilinear_open {x : ℝ} : x ∈ openSupport (bilinearModel h).ω ↔ 0 < x ∧ x < 1 :=
  pairModel_open h.pairData

theorem bilinear_closed {x : ℝ} : x ∈ closedSupport (bilinearModel h).ω ↔ 0 ≤ x ∧ x ≤ 1 :=
  pairModel_closed h.pairData

theorem bilinear_value : (bilinearModel h).IsReducedValue fun x _ => x :=
  pairModel_value h.pairData

theorem bilinear_value_strict :
    StrictMonoOn (fun x : ℝ => x) (closedSupport (bilinearModel h).ω) := fun _ _ _ _ h => h

theorem bilinear_marg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (bilinearModel h).marg t = bilinearMass c₀ c₁ c₂ t 1 :=
  (pairModel_marg h.pairData t).trans (integral_bilinear_total ht)

/-- All types in `(0, 1]` occur. -/
theorem bilinear_types {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t ∈ (bilinearModel h).types := by
  change 0 < (bilinearModel h).marg t
  rw [bilinear_marg h ⟨ht.le, ht1⟩]
  exact h.mass_pos ht ht1 one_pos le_rfl

/-- `g(z | x) = (c₀ + c₁ (x + z) + c₂ x z) / f₁(x)`. -/
theorem bilinear_highestDensity {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : (bilinearModel h).highestDensity t z =
      (c₀ + c₁ * (t + z) + c₂ * (t * z)) / bilinearMass c₀ c₁ c₂ t 1 := by
  refine (pairModel_highestDensity h.pairData t z).trans ?_
  rw [integral_bilinear_total ht, bilinear_of_mem ht hz]

/-- `G(z | x)`. -/
theorem bilinear_highestCdf {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (bilinearModel h).highestCdf t z =
      bilinearMass c₀ c₁ c₂ t z / bilinearMass c₀ c₁ c₂ t 1 := by
  refine (pairModel_highestCdf h.pairData (bilinear_types h ht ht1) z).trans ?_
  rw [integral_bilinear ⟨ht.le, ht1⟩ hz, integral_bilinear_total ⟨ht.le, ht1⟩]

/-- `g(t | t) / G(t | t)`. -/
noncomputable def bilinearRate (c₀ c₁ c₂ t : ℝ) : ℝ :=
  (c₀ + c₁ * (t + t) + c₂ * (t * t)) / bilinearMass c₀ c₁ c₂ t t

include h in
theorem continuousOn_bilinearRate :
    ContinuousOn (bilinearRate c₀ c₁ c₂) (Set.Ioc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by unfold bilinearMass; fun_prop) fun t ht => ?_
  exact (h.mass_pos ht.1 ht.2 ht.1 ht.2).ne'

/-- **The regularity conditions for the first-price auction hold.** -/
theorem bilinear_regular : (bilinearModel h).FirstPriceRegular ∧
    ∀ t, 0 < t → t < 1 → (bilinearModel h).hazard t = bilinearRate c₀ c₁ c₂ t := by
  have hm : ∀ t, 0 < t → t < 1 → ∫ s in Set.Iic t, bilinear c₀ c₁ c₂ (t, s) =
      bilinearMass c₀ c₁ c₂ t t := fun t h0 h1 =>
    integral_bilinear ⟨h0.le, h1.le⟩ ⟨h0.le, h1.le⟩
  have key := pairModel_regular h.pairData (r := bilinearRate c₀ c₁ c₂) h.integrable_slice
    (fun t h0 h1 => by rw [hm t h0 h1]; exact h.mass_pos h0 h1.le h0 h1.le)
    (fun t h0 h1 => by
      rw [hm t h0 h1, bilinear_of_mem ⟨h0.le, h1.le⟩ ⟨h0.le, h1.le⟩, bilinearRate,
        div_mul_cancel₀ _ (h.mass_pos h0 h1.le h0 h1.le).ne'])
    (fun a b ha hab hb _ => by
      refine ((continuousOn_bilinearRate h).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩)
  exact ⟨key.1, fun t h0 h1 => (key.2 t h0 h1).2⟩

/-- **The condition of p. 111 for the all-pay auction holds**: `v(·, y) g(y | ·)` is nondecreasing,
also if the signals are not independent. -/
theorem bilinear_allPayRegular : AllPayRegular (bilinearModel h) fun x _ => x where
  types := (bilinear_regular h).1.types
  posDiag := (bilinear_regular h).1.hasPosDiag
  mono x hx x' hx' hxx y hy := by
    obtain ⟨hx0, hx1⟩ := (bilinear_closed h).1 ((bilinearModel h).types_subset hx)
    obtain ⟨hx0', hx1'⟩ := (bilinear_closed h).1 ((bilinearModel h).types_subset hx')
    obtain ⟨hy0, hy1⟩ := (bilinear_open h).1 hy
    have h1 : 0 < bilinearMass c₀ c₁ c₂ x 1 := by
      rw [← bilinear_marg h ⟨hx0, hx1⟩]; exact hx
    have h1' : 0 < bilinearMass c₀ c₁ c₂ x' 1 := by
      rw [← bilinear_marg h ⟨hx0', hx1'⟩]; exact hx'
    rw [bilinear_highestDensity h ⟨hx0, hx1⟩ ⟨hy0.le, hy1.le⟩,
      bilinear_highestDensity h ⟨hx0', hx1'⟩ ⟨hy0.le, hy1.le⟩, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ h1 h1']
    have n0 := h.nonneg₀
    have n1 := h.nonneg₁
    have n2 := h.nonneg₂
    -- `x f₁(x')  ≤ x' f₁(x)` and the density is nondecreasing in `x`
    have h2 : x * bilinearMass c₀ c₁ c₂ x' 1 ≤ x' * bilinearMass c₀ c₁ c₂ x 1 := by
      unfold bilinearMass
      nlinarith [mul_nonneg n0 (sub_nonneg.2 hxx), mul_nonneg n1 (sub_nonneg.2 hxx)]
    have h3 : c₀ + c₁ * (x + y) + c₂ * (x * y) ≤ c₀ + c₁ * (x' + y) + c₂ * (x' * y) := by
      nlinarith [mul_nonneg n1 (sub_nonneg.2 hxx),
        mul_nonneg n2 (mul_nonneg hy0.le (sub_nonneg.2 hxx))]
    have h4 : 0 ≤ c₀ + c₁ * (x + y) + c₂ * (x * y) := by positivity
    calc x * (c₀ + c₁ * (x + y) + c₂ * (x * y)) * bilinearMass c₀ c₁ c₂ x' 1
        = x * bilinearMass c₀ c₁ c₂ x' 1 * (c₀ + c₁ * (x + y) + c₂ * (x * y)) := by ring
      _ ≤ x' * bilinearMass c₀ c₁ c₂ x 1 * (c₀ + c₁ * (x' + y) + c₂ * (x' * y)) :=
          mul_le_mul h2 h3 h4 (mul_nonneg hx0' h1.le)
      _ = _ := by ring

end Krishna.LinkagePrinciple
