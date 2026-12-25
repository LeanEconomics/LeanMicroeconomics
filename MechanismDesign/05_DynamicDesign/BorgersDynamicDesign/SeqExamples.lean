/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqOptimal

/-!
# Sequential screening: two models and what Proposition 11.8 does not say

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 216-218).

* `linModel_virt`: `ψ(τ, θ) = θ (1 - a + a θ (1 + τ)) / (1 + a τ (2 θ - 1))` in the model
  `linModel a`; `linModel_isRegular`, `linModel_isStrictRegular`, `linModel_continuousOn_virt`: this
  model satisfies Assumption 11.1 and all hypotheses of the results on Proposition 11.8.
* `proposition_11_8_printed_false`: in it there is an optimal mechanism that is not of the form
  (11.10): the "only if" of Proposition 11.8 fails for single types.
* `tieModel`: a model that satisfies all assumptions of p. 205 and Assumption 11.1, but in which
  `ψ = 0` on a set of types with positive probability. `proposition_11_8_ties_printed_false`: there
  are two optimal mechanisms with different allocation rules on that set.
  `claim_11_2_psi_continuous_printed_false`: `ψ` is not continuous in this model, although the book
  says that its assumptions guarantee it.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- Every nondegenerate rectangle of types has positive probability. -/
theorem SeqModel.law_rectangle_ne_zero (M : SeqModel) {a b a' b' : ℝ} (h1 : M.ante.lo ≤ a)
    (h2 : a < b) (h3 : b ≤ M.ante.hi) (h1' : M.lo ≤ a') (h2' : a' < b') (h3' : b' ≤ M.hi) :
    M.law (Set.Ioo a b ×ˢ Set.Ioo a' b') ≠ 0 := by
  intro h
  have h4 : M.rect (Set.Ioo a b ×ˢ Set.Ioo a' b') = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (M.ae_law_iff.1 (measure_eq_zero_iff_ae_notMem.1 h))
  have e1 : Set.Ioo a b ∩ M.anteSet = Set.Ioo a b := Set.inter_eq_left.2 fun x hx =>
    ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩
  have e2 : Set.Ioo a' b' ∩ M.postSet = Set.Ioo a' b' := Set.inter_eq_left.2 fun x hx =>
    ⟨h1'.trans hx.1.le, hx.2.le.trans h3'⟩
  rw [SeqModel.rect, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo, e1, e2, Real.volume_Ioo, Real.volume_Ioo,
    mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h4
  rcases h4 with h4 | h4 <;> linarith

/-! ### The model `linModel` -/

theorem linModel_denom_pos {a τ θ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : a < 1 ∨ 0 < θ) : 0 < 1 + a * τ * (2 * θ - 1) := by
  have h1 : a * τ ≤ a := mul_le_of_le_one_right ha.1 hτ.2
  have h0 : 0 ≤ a * τ := mul_nonneg ha.1 hτ.1
  rcases h with h | h
  · nlinarith [mul_nonneg h0 hθ.1]
  · nlinarith [hθ.2, ha.2]

/-- The function `ψ` in the model `linModel a`. -/
theorem linModel_virt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).virt τ θ =
      θ * ((1 - a + a * θ * (1 + τ)) / (1 + a * τ * (2 * θ - 1))) := by
  rcases hθ.1.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (linModel a ha).virt_lo τ
  have hG : (linModel a ha).ante.cdf τ = τ := MWG.MechanismDesign.uniform01_cdf hτ
  have hg : (linModel a ha).ante.dens τ = 1 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) τ = 1
    rw [Set.indicator_of_mem hτ]
    norm_num
  have hp := (linModel_denom_pos ha hτ hθ (Or.inr h)).ne'
  rw [SeqModel.virt, hG, hg, linModel_dF ha hτ hθ, linModel_dens ha hτ hθ (Or.inr h)]
  rw [div_one, mul_div_assoc', mul_div_assoc', eq_div_iff hp, add_mul, div_mul_cancel₀ _ hp]
  ring

theorem linModel_ratio_nonneg {a τ θ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : 0 < θ) :
    0 < (1 - a + a * θ * (1 + τ)) / (1 + a * τ * (2 * θ - 1)) := by
  refine div_pos ?_ (linModel_denom_pos ha hτ hθ (Or.inr h))
  have h1 : 0 ≤ a * θ * τ := mul_nonneg (mul_nonneg ha.1 hθ.1) hτ.1
  rcases ha.2.eq_or_lt with h2 | h2
  · rw [h2] at h1 ⊢
    linarith
  · have := mul_nonneg ha.1 hθ.1
    linarith

/-- `ψ(τ, ·)` is strictly increasing in the model `linModel a`. -/
theorem linModel_isStrictRegular {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsStrictRegular := by
  intro τ hτ x hx y hy hxy
  change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
  change x ∈ Set.Icc (0 : ℝ) 1 at hx
  change y ∈ Set.Icc (0 : ℝ) 1 at hy
  rw [linModel_virt ha hτ hx, linModel_virt ha hτ hy]
  have hy0 : 0 < y := hx.1.trans_lt hxy
  have hry := linModel_ratio_nonneg ha hτ hy hy0
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_pos hy0 hry
  · have hle : (1 - a + a * x * (1 + τ)) / (1 + a * τ * (2 * x - 1)) ≤
        (1 - a + a * y * (1 + τ)) / (1 + a * τ * (2 * y - 1)) := by
      rw [div_le_div_iff₀ (linModel_denom_pos ha hτ hx (Or.inr h))
        (linModel_denom_pos ha hτ hy (Or.inr hy0)), ← sub_nonneg]
      have e : (1 - a + a * y * (1 + τ)) * (1 + a * τ * (2 * x - 1)) -
          (1 - a + a * x * (1 + τ)) * (1 + a * τ * (2 * y - 1)) =
          (y - x) * (a * ((1 - τ) * (1 + a * τ))) := by ring
      rw [e]
      exact mul_nonneg (sub_nonneg.2 hxy.le) (mul_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hτ.2)
        (add_nonneg zero_le_one (mul_nonneg ha.1 hτ.1))))
    exact (mul_le_mul_of_nonneg_left hle hx.1).trans_lt (mul_lt_mul_of_pos_right hxy hry)

/-- **Assumption 11.1 holds** in the model `linModel a`, for every `a ∈ [0, 1]`. -/
theorem linModel_isRegular {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : (linModel a ha).IsRegular := by
  refine ⟨fun τ hτ => (linModel_isStrictRegular ha τ hτ).monotoneOn, fun θ hθ s hs t ht hst => ?_⟩
  change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
  change s ∈ Set.Icc (0 : ℝ) 1 at hs
  change t ∈ Set.Icc (0 : ℝ) 1 at ht
  beta_reduce
  rw [linModel_virt ha hs hθ, linModel_virt ha ht hθ]
  rcases hθ.1.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hθ.1
    rw [div_le_div_iff₀ (linModel_denom_pos ha hs hθ (Or.inr h))
      (linModel_denom_pos ha ht hθ (Or.inr h)), ← sub_nonneg]
    have e : (1 - a + a * θ * (1 + t)) * (1 + a * s * (2 * θ - 1)) -
        (1 - a + a * θ * (1 + s)) * (1 + a * t * (2 * θ - 1)) =
        (t - s) * (a * ((1 - θ) * (1 - a + 2 * (a * θ)))) := by ring
    rw [e]
    exact mul_nonneg (sub_nonneg.2 hst) (mul_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hθ.2)
      (add_nonneg (sub_nonneg.2 ha.2) (mul_nonneg zero_le_two (mul_nonneg ha.1 hθ.1)))))

theorem linModel_virt_pos {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ θ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : 0 < θ) :
    0 < (linModel a ha).virt τ θ := by
  rw [linModel_virt ha hτ hθ]
  exact mul_pos h (linModel_ratio_nonneg ha hτ hθ h)

/-- `ψ(τ, ·)` is continuous in the model `linModel a`; for `a = τ = 1` too, where the density
vanishes at `θ = 0`. -/
theorem linModel_continuousOn_virt {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∀ τ ∈ (linModel a ha).anteSet,
      ContinuousOn ((linModel a ha).virt τ) (linModel a ha).postSet := by
  intro τ hτ
  change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (a < 1 ∨ 0 < θ) →
      ContinuousWithinAt ((linModel a ha).virt τ) (Set.Icc 0 1) θ := by
    intro θ hθ h
    have h1 : ContinuousAt (fun θ : ℝ => θ * ((1 - a + a * θ * (1 + τ)) /
        (1 + a * τ * (2 * θ - 1)))) θ :=
      continuousAt_id.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
        (linModel_denom_pos ha hτ hθ h).ne')
    exact h1.continuousWithinAt.congr (fun x hx => linModel_virt ha hτ hx)
      (linModel_virt ha hτ hθ)
  intro θ hθ
  change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
  change ContinuousWithinAt _ (Set.Icc (0 : ℝ) 1) θ
  by_cases h : a < 1 ∨ 0 < θ
  · exact key θ hθ h
  · -- at `θ = 0` use `0 ≤ ψ ≤ θ`
    rw [not_or, not_lt, not_lt] at h
    have h0 : θ = 0 := le_antisymm h.2 hθ.1
    have hv0 : (linModel a ha).virt τ 0 = 0 := (linModel a ha).virt_lo τ
    rw [h0, ContinuousWithinAt, hv0]
    have hid : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx.1.eq_or_lt with h' | h'
      · rw [← h', hv0]
      · exact (linModel_virt_pos ha hτ hx h').le
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (linModel_isSmooth ha).virt_le hτ hx

/-- The mechanism in which every buyer pays `1/2` before she learns `θ`; after that she gets the
good if `θ ≠ 0`, and the ex post type `0` gets it with probability `x`. -/
noncomputable def advanceSale (x : ℝ) : SeqMechanism where
  q _ θ := if θ = 0 then x else 1
  t _ _ := 1 / 2

/-- In the model `linModel a` selling in advance at the price `1/2`, the expected valuation of the
lowest ex ante type, is optimal, whatever is done with the ex post type `0`. The profit is `1/2`. -/
theorem linModel_advanceSale {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (advanceSale x).IsProfitMax (linModel a ha) 0 ∧
      (advanceSale x).profit (linModel a ha) 0 = 1 / 2 := by
  have hu : (advanceSale x).IsUnitAlloc (linModel a ha) := fun _ _ θ _ => by
    simp only [advanceSale]
    split_ifs
    · exact hx
    · exact ⟨zero_le_one, le_rfl⟩
  have hp : (advanceSale x).IsICPost (linModel a ha) := fun τ _ θ hθ θ' _ => by
    simp only [SeqMechanism.u, advanceSale]
    have h0 : (0 : ℝ) ≤ θ := hθ.1
    by_cases h : θ = 0
    · simp [h]
    · have : (if θ' = 0 then x else 1) ≤ (1 : ℝ) := by split_ifs <;> linarith [hx.2]
      simp only [h, ↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left this h0]
  have hm : (advanceSale x).IsMeasurable (linModel a ha) := by
    have : Measurable fun z : ℝ × ℝ => if z.2 = 0 then x else (1 : ℝ) :=
      Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
        measurable_const
    exact this.aestronglyMeasurable
  have hic : (advanceSale x).IsIC (linModel a ha) :=
    proposition_11_2.2 ⟨hp, fun τ _ τ' _ => le_rfl⟩
  have hth : (linModel a ha).IsThreshold ((advanceSale x).q 0) 0 := fun θ hθ =>
    ⟨fun h => absurd hθ.1 (not_le.2 h), fun h => by
      simp only [advanceSale, h.ne', ↓reduceIte]⟩
  have hU : (advanceSale x).U (linModel a ha) (linModel a ha).ante.lo = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (advanceSale x).U (linModel a ha) 0 = _ := hp.Uhat_eq hu h0 0
    change (advanceSale x).U (linModel a ha) 0 = 0
    rw [h1, linModel_surplus_threshold ha h0 h0 hth]
    change 0 * _ - 1 / 2 + _ = _
    ring
  have hF : (advanceSale x).IsFeasible (linModel a ha) :=
    ⟨hu, hm, hic, (proposition_11_7 (linModel_isSmooth ha) hu hic).2 hU.ge⟩
  refine ⟨(proposition_11_8_iff (linModel_isSmooth ha) (linModel_isRegular ha) 0).2
    ⟨hF, hU, (linModel a ha).ae_law_iff.2 ?_⟩, ?_⟩
  · filter_upwards [(linModel a ha).ae_rect_mem] with z hz
    have hv : (linModel a ha).virt z.1 0 = 0 := (linModel a ha).virt_lo _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : z.2 ≠ 0 := fun h' => by rw [h', hv] at h; exact lt_irrefl _ h
      simp only [advanceSale, this, ↓reduceIte]
    · exfalso
      rcases (show (0 : ℝ) ≤ z.2 from hz.2.1).eq_or_lt with h' | h'
      · rw [← h', hv] at h
        exact lt_irrefl _ h
      · exact absurd (linModel_virt_pos ha hz.1 hz.2 h') (not_lt.2 h.le)
  · have e : ∀ τ, ∫ θ in (linModel a ha).lo..(linModel a ha).hi,
        ((advanceSale x).t τ θ - 0 * (advanceSale x).q τ θ) * (linModel a ha).dens τ θ =
        1 / 2 := fun τ => by
      simp only [advanceSale, zero_mul, sub_zero]
      rw [intervalIntegral.integral_const_mul, (linModel a ha).integral_dens, mul_one]
    unfold SeqMechanism.profit
    simp only [e]
    rw [intervalIntegral.integral_const_mul, (linModel a ha).ante.integral_dens, mul_one]

/-- **Proposition 11.8, "only if", as printed is false** (Börgers, p. 217). In the model
`linModel a` Assumption 11.1 holds, even strictly in `θ`, and the cut-off is `p(τ) = 0` for all
`τ`. The mechanism `advanceSale 0` is optimal, but it does not serve the ex post type
`θ = 0 ≥ p(τ)`. -/
theorem proposition_11_8_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsRegular ∧ (linModel a ha).IsStrictRegular ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, (linModel a ha).cutoff 0 τ = 0) ∧
      (advanceSale 0).IsProfitMax (linModel a ha) 0 ∧ ∀ τ, (advanceSale 0).q τ 0 ≠ 1 := by
  refine ⟨linModel_isRegular ha, linModel_isStrictRegular ha, fun τ _ => ?_,
    (linModel_advanceSale ha ⟨le_rfl, zero_le_one⟩).1, fun τ => by simp [advanceSale]⟩
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨(linModel a ha).lo_mem, ?_⟩)
    ((linModel a ha).cutoff_mem zero_le_one τ).1
  exact ((linModel a ha).virt_lo τ).ge

/-! ### A model with ties -/

/-- The integral of a step function. -/
theorem tie_integral (A B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, (if y ≤ 1 / 2 then A else B) =
      if x ≤ 1 / 2 then A * x else A / 2 + B * (x - 1 / 2) := by
  have h1 : ∀ z ≤ (1 / 2 : ℝ), 0 ≤ z → ∀ y ∈ Set.uIcc 0 z, (if y ≤ 1 / 2 then A else B) = A := by
    intro z hz hz0 y hy
    rw [Set.uIcc_of_le hz0] at hy
    simp only [hy.2.trans hz, ↓reduceIte]
  split_ifs with h
  · rw [intervalIntegral.integral_congr (h1 x h hx), intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [not_le] at h
    have h2 : ∀ y ∈ Set.uIoc (1 / 2) x, (if y ≤ 1 / 2 then A else B) = B := by
      intro y hy
      rw [Set.uIoc_of_le h.le] at hy
      simp only [not_le.2 hy.1, ↓reduceIte]
    have i1 : IntervalIntegrable (fun y : ℝ => if y ≤ 1 / 2 then A else B) volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := A)).congr fun y hy =>
        (h1 _ le_rfl (by norm_num) y (Set.uIoc_subset_uIcc hy)).symm
    have i2 : IntervalIntegrable (fun y : ℝ => if y ≤ 1 / 2 then A else B) volume (1 / 2) x :=
      (intervalIntegrable_const (c := B)).congr fun y hy => (h2 y hy).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr (h1 _ le_rfl (by norm_num)),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h2),
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring

theorem tie_integral_indicator (A B : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..x, (Set.Icc (0 : ℝ) 1).indicator (fun y => if y ≤ 1 / 2 then A else B) y =
      if x ≤ 1 / 2 then A * x else A / 2 + B * (x - 1 / 2) := by
  rw [← tie_integral A B hx.1]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hx.1] at hy
  exact Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.trans hx.2⟩) _

/-- The distribution of the ex ante type in `tieModel`: density `1/2` on `[0, 1/2]` and `3/2` on
`(1/2, 1]`. -/
noncomputable def tieAnte : MWG.MechanismDesign.TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := (Set.Icc (0 : ℝ) 1).indicator fun τ => if τ ≤ 1 / 2 then 1 / 2 else 3 / 2
  measurable_dens := (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    rw [Set.indicator_of_mem hx]
    split_ifs <;> norm_num
  dens_eq_zero := fun x hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tie_integral_indicator _ _ ⟨zero_le_one, le_rfl⟩]
    norm_num

theorem tie_slope_mem (τ : ℝ) : max 0 (min τ 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The model with ties: given `τ ∈ [0, 1]` the ex post type has the density `1 - τ/2` on
`[0, 1/2]` and `1 + τ/2` on `(1/2, 1]`. -/
noncomputable def tieModel : SeqModel where
  ante := tieAnte
  lo := 0
  hi := 1
  lo_nonneg := le_rfl
  lo_lt_hi := zero_lt_one
  dens := fun τ => (Set.Icc (0 : ℝ) 1).indicator fun θ =>
    if θ ≤ 1 / 2 then 1 - max 0 (min τ 1) / 2 else 1 + max 0 (min τ 1) / 2
  measurable_dens := by
    have hS : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc (0 : ℝ) 1} :=
      measurable_snd measurableSet_Icc
    have h1 : Measurable fun z : ℝ × ℝ => 1 - max 0 (min z.1 1) / 2 := by fun_prop
    have h2 : Measurable fun z : ℝ × ℝ => 1 + max 0 (min z.1 1) / 2 := by fun_prop
    exact (Measurable.ite (measurable_snd measurableSet_Iic) h1 h2).indicator hS
  dens_pos := fun τ θ hθ => by
    obtain ⟨h0, h1⟩ := tie_slope_mem τ
    rw [Set.indicator_of_mem hθ]
    split_ifs <;> linarith
  dens_eq_zero := fun _ _ hθ => Set.indicator_of_notMem hθ _
  integral_dens := fun τ => by
    rw [tie_integral_indicator _ _ ⟨zero_le_one, le_rfl⟩]
    norm_num
    ring

theorem tieModel_dens {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.dens τ θ = if θ ≤ 1 / 2 then 1 - τ / 2 else 1 + τ / 2 := by
  change (Set.Icc (0 : ℝ) 1).indicator (fun θ =>
    if θ ≤ 1 / 2 then 1 - max 0 (min τ 1) / 2 else 1 + max 0 (min τ 1) / 2) θ = _
  rw [Set.indicator_of_mem hθ, min_eq_left hτ.2, max_eq_right hτ.1]

/-- `F(θ|τ) = θ - τ min(θ, 1 - θ) / 2`. -/
theorem tieModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.F τ θ = θ - τ * (min θ (1 - θ) / 2) := by
  have h := tie_integral_indicator (1 - max 0 (min τ 1) / 2) (1 + max 0 (min τ 1) / 2) hθ
  refine (show tieModel.F τ θ = _ from h).trans ?_
  rw [min_eq_left hτ.2, max_eq_right hτ.1]
  split_ifs with h1
  · rw [min_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith)]
    ring

theorem tieModel_hasDerivWithinAt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => tieModel.F s θ) (-(min θ (1 - θ) / 2)) (Set.Icc 0 1) τ := by
  have h1 : HasDerivAt (fun s : ℝ => θ - s * (min θ (1 - θ) / 2)) (-(min θ (1 - θ) / 2)) τ := by
    simpa using ((hasDerivAt_id' τ).mul_const (min θ (1 - θ) / 2)).const_sub θ
  exact h1.hasDerivWithinAt.congr (fun s hs => tieModel_F hs hθ) (tieModel_F hτ hθ)

theorem tieModel_dF {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.dF τ θ = -(min θ (1 - θ) / 2) :=
  (tieModel_hasDerivWithinAt hτ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)

/-- `tieModel` satisfies all assumptions of p. 205. -/
theorem tieModel_isPrinted : tieModel.IsPrinted 1 := by
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => tieModel.dens s θ) (if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2) (Set.Icc 0 1) τ := by
    intro τ hτ θ hθ
    have h2 : HasDerivAt (fun s : ℝ => if θ ≤ 1 / 2 then 1 - s / 2 else 1 + s / 2)
        (if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2) τ := by
      split_ifs
      · exact ((hasDerivAt_id' τ).div_const 2).const_sub 1
      · exact ((hasDerivAt_id' τ).div_const 2).const_add 1
    exact h2.hasDerivWithinAt.congr (fun s hs => tieModel_dens hs hθ) (tieModel_dens hτ hθ)
  have he : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun s => tieModel.dens s θ) (Set.Icc 0 1) τ =
        if θ ≤ 1 / 2 then -(1 / 2) else 1 / 2 := fun τ hτ θ hθ =>
    (hd τ hτ θ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hstrict : tieModel.IsStrictFOSD := fun τ hτ θ hθ => by
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
    rw [tieModel_dF hτ (Set.Ioo_subset_Icc_self hθ')]
    have : 0 < min θ (1 - θ) := lt_min hθ'.1 (sub_pos.2 hθ'.2)
    linarith
  refine ⟨⟨fun θ hθ τ hτ => (tieModel_hasDerivWithinAt hτ hθ).differentiableWithinAt,
    fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => (hstrict τ hτ θ hθ).le⟩, hstrict,
    fun θ hθ => continuousOn_const.congr fun τ hτ => tieModel_dF hτ hθ,
    fun θ hθ τ hτ => (hd τ hτ θ hθ).differentiableWithinAt,
    fun θ hθ => continuousOn_const.congr fun τ hτ => he τ hτ θ hθ, fun τ hτ θ hθ => ?_⟩
  · have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := hθ
    have h1 : 0 ≤ min θ (1 - θ) := le_min hθ'.1 (sub_nonneg.2 hθ'.2)
    have h2 : min θ (1 - θ) ≤ 1 := (min_le_left _ _).trans hθ'.2
    rw [tieModel_dF hτ hθ, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · have e := he τ hτ θ hθ
    change |derivWithin (fun s => tieModel.dens s θ) (Set.Icc 0 1) τ| ≤ 1
    rw [e]
    split_ifs
    · rw [abs_neg, abs_of_pos] <;> norm_num
    · rw [abs_of_pos] <;> norm_num

/-- The function `ψ` in `tieModel`. -/
theorem tieModel_virt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    tieModel.virt τ θ =
      if θ ≤ 1 / 2 then (if τ ≤ 1 / 2 then 0 else θ / (2 - τ))
      else (if τ ≤ 1 / 2 then θ - (2 - τ) * (1 - θ) / (2 + τ)
        else θ - (1 - τ) * (1 - θ) / (2 + τ)) := by
  have hG : tieModel.ante.cdf τ =
      if τ ≤ 1 / 2 then 1 / 2 * τ else 1 / 2 / 2 + 3 / 2 * (τ - 1 / 2) :=
    tie_integral_indicator _ _ hτ
  have hg : tieModel.ante.dens τ = if τ ≤ 1 / 2 then 1 / 2 else 3 / 2 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun τ => if τ ≤ 1 / 2 then 1 / 2 else 3 / 2) τ = _
    rw [Set.indicator_of_mem hτ]
  have h1 : (2 - τ) ≠ 0 := by linarith [hτ.2]
  have h2 : (2 + τ) ≠ 0 := by linarith [hτ.1]
  have h3 : 1 - τ / 2 = (2 - τ) / 2 := by ring
  have h4 : 1 + τ / 2 = (2 + τ) / 2 := by ring
  rw [SeqModel.virt, hG, hg, tieModel_dF hτ hθ, tieModel_dens hτ hθ, h3, h4]
  by_cases a : θ ≤ 1 / 2 <;> by_cases b : τ ≤ 1 / 2 <;> simp only [a, b, ↓reduceIte]
  · rw [min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_left (by linarith)]
    field_simp
    ring
  · rw [min_eq_right (by linarith)]
    field_simp
    ring
  · rw [min_eq_right (by linarith)]
    field_simp
    ring

/-- `tieModel` satisfies Assumption 11.1. -/
theorem tieModel_isRegular : tieModel.IsRegular := by
  constructor
  · intro τ hτ x hx y hy hxy
    change τ ∈ Set.Icc (0 : ℝ) 1 at hτ
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    change y ∈ Set.Icc (0 : ℝ) 1 at hy
    have h1 : 0 < 2 - τ := by linarith [hτ.2]
    have h2 : 0 < 2 + τ := by linarith [hτ.1]
    rw [tieModel_virt hτ hx, tieModel_virt hτ hy]
    by_cases a : x ≤ 1 / 2 <;> by_cases b : y ≤ 1 / 2 <;> by_cases d : τ ≤ 1 / 2 <;>
      simp only [a, b, d, ↓reduceIte]
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hxy h1.le
    · rw [sub_nonneg, div_le_iff₀ h2]
      nlinarith [hτ.1, hτ.2]
    · have e1 : x / (2 - τ) ≤ 1 / 2 / (2 - τ) := div_le_div_of_nonneg_right a h1.le
      have e2 : 1 / 2 / (2 - τ) ≤ 1 / 2 - (1 - τ) * (1 / 2) / (2 + τ) := by
        have e : 1 / 2 - (1 - τ) * (1 / 2) / (2 + τ) = (1 + 2 * τ) / (2 * (2 + τ)) := by
          field_simp
          ring
        rw [e, div_le_div_iff₀ h1 (by linarith)]
        nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 (sub_nonneg.2 hτ.2)]
      have e3 : (1 - τ) * (1 - y) / (2 + τ) ≤ (1 - τ) * (1 / 2) / (2 + τ) := by
        refine div_le_div_of_nonneg_right ?_ h2.le
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hτ.2])
      linarith
    · exact absurd (hxy.trans b) a
    · exact absurd (hxy.trans b) a
    · have : (2 - τ) * (1 - y) / (2 + τ) ≤ (2 - τ) * (1 - x) / (2 + τ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h1.le) h2.le
      linarith
    · have : (1 - τ) * (1 - y) / (2 + τ) ≤ (1 - τ) * (1 - x) / (2 + τ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
          (by linarith [hτ.2])) h2.le
      linarith
  · intro θ hθ s hs t ht hst
    change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
    change s ∈ Set.Icc (0 : ℝ) 1 at hs
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have h1 : 0 < 2 - s := by linarith [hs.2]
    have h2 : 0 < 2 + s := by linarith [hs.1]
    have h3 : 0 < 2 - t := by linarith [ht.2]
    have h4 : 0 < 2 + t := by linarith [ht.1]
    have h5 := sub_nonneg.2 hθ.2
    beta_reduce
    rw [tieModel_virt hs hθ, tieModel_virt ht hθ]
    by_cases a : θ ≤ 1 / 2 <;> by_cases b : s ≤ 1 / 2 <;> by_cases d : t ≤ 1 / 2 <;>
      simp only [a, b, d, ↓reduceIte]
    · exact le_rfl
    · exact div_nonneg hθ.1 h3.le
    · exact absurd (hst.trans d) b
    · exact div_le_div_of_nonneg_left hθ.1 h3 (by linarith)
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst)]
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst), mul_nonneg h5 h2.le, mul_nonneg h5 h4.le]
    · exact absurd (hst.trans d) b
    · refine sub_le_sub_left ?_ _
      rw [div_le_div_iff₀ h4 h2]
      nlinarith [mul_nonneg h5 (sub_nonneg.2 hst)]

/-- **Proposition 11.8, "only if": ties can have positive probability** (Börgers, p. 217). The model
`tieModel` satisfies all assumptions of p. 205 and Assumption 11.1, but it has two optimal direct
mechanisms whose allocation rules differ, `1` against `0`, on a set of types with positive
probability. So optimality does not determine the allocation rule even up to probability zero. -/
theorem proposition_11_8_ties_printed_false : tieModel.IsPrinted 1 ∧ tieModel.IsRegular ∧
    ∃ K K' : SeqMechanism, K.IsProfitMax tieModel 0 ∧ K'.IsProfitMax tieModel 0 ∧
      tieModel.law {z | K.q z.1 z.2 = 1 ∧ K'.q z.1 z.2 = 0} ≠ 0 := by
  obtain ⟨h1, h2⟩ := claim_11_2_equation_11_9 tieModel_isPrinted.smooth tieModel_isRegular 0
  refine ⟨tieModel_isPrinted, tieModel_isRegular, _, _, h1, h2, fun h => ?_⟩
  refine tieModel.law_rectangle_ne_zero (a := 0) (b := 1 / 2) (a' := 0) (b' := 1 / 2) le_rfl
    (by norm_num) (by change (1 / 2 : ℝ) ≤ 1; norm_num) le_rfl (by norm_num)
    (by change (1 / 2 : ℝ) ≤ 1; norm_num) (measure_mono_null (fun z hz => ?_) h)
  have hv : tieModel.virt z.1 z.2 = 0 := by
    rw [tieModel_virt ⟨hz.1.1.le, by linarith [hz.1.2]⟩ ⟨hz.2.1.le, by linarith [hz.2.2]⟩]
    simp only [hz.1.2.le, hz.2.2.le, ↓reduceIte]
  constructor
  · change (if 0 ≤ tieModel.virt z.1 z.2 then (1 : ℝ) else 0) = 1
    simp only [hv, le_refl, ↓reduceIte]
  · change (if 0 < tieModel.virt z.1 z.2 then (1 : ℝ) else 0) = 0
    simp only [hv, lt_irrefl, ↓reduceIte]

/-- **"Our assumptions guarantee that `ψ` is continuous" is false** (Börgers, p. 217). The model
`tieModel` satisfies all assumptions of p. 205, but `g` is not continuous, and `ψ(·, 1/4)` jumps
at `τ = 1/2`. See `claim_11_2_psi_continuous` for sufficient conditions. -/
theorem claim_11_2_psi_continuous_printed_false : tieModel.IsPrinted 1 ∧
    ¬ContinuousOn (fun z : ℝ × ℝ => tieModel.virt z.1 z.2)
      (tieModel.anteSet ×ˢ tieModel.postSet) := by
  refine ⟨tieModel_isPrinted, fun h => ?_⟩
  have hq : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : ContinuousOn (fun τ => tieModel.virt τ (1 / 4)) (Set.Icc 0 1) :=
    h.comp (f := fun τ : ℝ => (τ, (1 / 4 : ℝ))) (by fun_prop) fun τ hτ => ⟨hτ, hq⟩
  have h2 : Filter.Tendsto (fun τ => tieModel.virt τ (1 / 4))
      (nhdsWithin (1 / 2) (Set.Ioc (1 / 2) 1)) (nhds (tieModel.virt (1 / 2) (1 / 4))) :=
    (h1 _ hh).mono fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩
  have hne : (nhdsWithin (1 / 2 : ℝ) (Set.Ioc (1 / 2) 1)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num)]
    infer_instance
  have h3 : (1 / 8 : ℝ) ≤ tieModel.virt (1 / 2) (1 / 4) := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [tieModel_virt ⟨by linarith [hτ.1], hτ.2⟩ hq]
    have a : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [a, not_le.2 hτ.1, ↓reduceIte]
    rw [le_div_iff₀ (by linarith [hτ.2])]
    linarith [hτ.1]
  rw [tieModel_virt hh hq] at h3
  norm_num at h3

end Borgers.DynamicDesign
