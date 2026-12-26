/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.UniformPriceEquilibrium

/-!
# The discriminatory auction for three units and two bidders

Krishna, *Auction Theory*, §14.2 (pp. 209-210). Each bidder submits two bids.

* `discriminatoryBid D`: `β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`, the function of (14.13), with
  its properties: it is continuous and strictly increasing, and
  `0 ≤ β(z) ≤ z F_2(z) / (1 + F_2(z))`.
* `claim_14_flat_demand`: it is never optimal to bid `b_1 > b_2`.
* `claim_14_discriminatory_equilibrium`: bidding `(β(x_2), β(x_2))` is an equilibrium, for all types
  and against all bid vectors.
* `equation_14_12`, `equation_14_11`: the expected payment, directly and by revenue equivalence.
* `equation_14_13`: in every symmetric equilibrium with strictly increasing second bids `g(x_2)`,
  all types bid `(β(x_2), β(x_2))`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### The bid function -/

/-- **Equation (14.13)** (Krishna, p. 210): the bid for each unit in the discriminatory auction,
`β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`. -/
noncomputable def discriminatoryBid (D : ValueDist) (z : ℝ) : ℝ := 1 / (1 + D.F z) * lowMean D z

variable {D : ValueDist} {ω : ℝ}

theorem one_add_F_pos (D : ValueDist) (z : ℝ) : 0 < 1 + D.F z := by linarith [D.F_nonneg z]

/-- `(1 + F_2(z)) β(z) = ∫₀ᶻ y f_2(y) dy`. -/
theorem discriminatoryBid_mul (D : ValueDist) (z : ℝ) :
    (1 + D.F z) * discriminatoryBid D z = lowMean D z := by
  rw [discriminatoryBid, ← mul_assoc, mul_one_div_cancel (one_add_F_pos D z).ne', one_mul]

theorem discriminatoryBid_zero (D : ValueDist) : discriminatoryBid D 0 = 0 := by
  rw [discriminatoryBid, lowMean, intervalIntegral.integral_same, mul_zero]

theorem lowMean_continuous (D : ValueDist) : Continuous (lowMean D) :=
  intervalIntegral.continuous_primitive (fun _ _ => D.intervalIntegrable_id_mul_f _ _) 0

theorem discriminatoryBid_continuous (D : ValueDist) : Continuous (discriminatoryBid D) :=
  (continuous_const.div (continuous_const.add D.F_continuous) fun z => (one_add_F_pos D z).ne').mul
    (lowMean_continuous D)

/-- `0 ≤ β(z) ≤ z`; more precisely `β(z) ≤ z F_2(z) / (1 + F_2(z)) ≤ z / 2`. -/
theorem discriminatoryBid_mem (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ discriminatoryBid D z ∧ discriminatoryBid D z ≤ z * D.F z / (1 + D.F z) ∧
      discriminatoryBid D z ≤ z / 2 := by
  have h1 := one_add_F_pos D z
  have h2 := lowMean_le D hz
  have h3 : discriminatoryBid D z = lowMean D z / (1 + D.F z) := by
    rw [discriminatoryBid]; ring
  have h4 := D.F_le_one z
  have h5 := D.F_nonneg z
  refine ⟨?_, ?_, ?_⟩
  · rw [h3]
    exact div_nonneg (lowMean_nonneg D hz) h1.le
  · rw [h3]
    exact div_le_div_of_nonneg_right h2 h1.le
  · rw [h3, div_le_div_iff₀ h1 two_pos]
    nlinarith

/-- **p. 210** (Krishna): "the function `β` is increasing"; it is strictly increasing on
`[0, ω]`. -/
theorem discriminatoryBid_strictMonoOn (hω : D.ω = (ω : EReal)) :
    StrictMonoOn (discriminatoryBid D) (Set.Icc 0 ω) := by
  have hF : ∀ {z w : ℝ}, 0 ≤ z → z < w → w ≤ ω → D.F z < D.F w := fun hz hzw hw =>
    D.F_strictMonoOn (by rw [hω, closedSupport_coe]; exact ⟨hz, hzw.le.trans hw⟩)
      (by rw [hω, closedSupport_coe]; exact ⟨hz.trans hzw.le, hw⟩) hzw
  intro z hz w hw hzw
  have h1 := one_add_F_pos D z
  have h2 := one_add_F_pos D w
  have h3 := lowMean_sub_ge D hzw.le
  have h4 := lowMean_le D hz.1
  have h5 := hF hz.1 hzw hw.2
  rw [discriminatoryBid, discriminatoryBid, one_div_mul_eq_div, one_div_mul_eq_div,
    div_lt_div_iff₀ h1 h2]
  rcases hz.1.eq_or_lt with h | h
  · -- from the value `0`
    rw [← h] at hzw ⊢
    have h6 := lowMean_sub_ge D (z := w / 2) (w := w) (by linarith)
    have h7 := hF (half_pos hzw).le (half_lt_self hzw) hw.2
    have h8 := lowMean_nonneg D (half_pos hzw).le
    have h9 : lowMean D 0 = 0 := intervalIntegral.integral_same
    rw [h9, zero_mul, D.F_zero, add_zero, mul_one]
    nlinarith [mul_pos (half_pos hzw) (sub_pos.2 h7)]
  · nlinarith [mul_pos h (sub_pos.2 h5), mul_nonneg (sub_nonneg.2 h3) h1.le,
      mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 h5).le]

/-! ### Equilibrium -/

/-- The strategy `(β(x_2), β(x_2))` in the discriminatory auction, with
`β = discriminatoryBid D`. -/
noncomputable def discriminatoryStrategy (D : ValueDist) (t : valueSet ω 2) : BidVec 2 :=
  ⟨fun _ => discriminatoryBid D (t.1 1), fun _ _ _ => le_rfl, fun _ =>
    (discriminatoryBid_mem D (t.2.2 1).1).1⟩

theorem measurable_discriminatoryStrategy (D : ValueDist) :
    Measurable (discriminatoryStrategy (ω := ω) D) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ =>
    (discriminatoryBid_continuous D).measurable.comp measurable_secondValue)

variable {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]

/-- The payoff in the discriminatory auction from any bids `a` that win a second unit exactly
against the rivals with `y_2 < z`: `x_1 - a_1 + F_2(z) (x_2 - a_2)`. -/
theorem discriminatory_interim (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2}
    (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2) {z : ℝ}
    (hz : z ∈ Set.Icc 0 ω)
    (he : ∀ᵐ y ∂μ, extraUnit (a.1 1) ((β y).1 1) = if y.1 1 < z then 1 else 0) :
    ∫ y, discriminatoryPay a ((β y).1 1) ∂μ = a.1 0 + D.F z * a.1 1 ∧
      (twoBidGame discriminatoryPay μ).interim (fun _ => β) i t a =
        t.1 0 - a.1 0 + D.F z * (t.1 1 - a.1 1) := by
  obtain ⟨h1, h2⟩ := twoBid_interim_at h isPricing_discriminatory hβ i t a hz
    (q := fun _ => a.1 0 + a.1 1) (c := a.1 0) aestronglyMeasurable_const
    (C := |a.1 0 + a.1 1|) (fun _ _ => le_rfl) he (by
      filter_upwards [he] with y hy
      rw [discriminatoryPay, hy]
      split_ifs <;> ring)
  rw [intervalIntegral.integral_const_mul, ← D.F_eq_integral] at h1 h2
  constructor
  · rw [h1]
    ring
  · rw [h2]
    ring

omit [IsProbabilityMeasure μ] in
/-- **p. 209** (Krishna): "it cannot be optimal to bid in a way that `b_1 > b_2`". Whatever the bids
of the rival, lowering the first bid `b_1 > b_2` to any number in `[b_2, b_1)` raises the payoff by
the difference; in particular to `b_1 - ε`, and flat demand `(b_2, b_2)` is best. -/
theorem claim_14_flat_demand (b : Fin 2 → BidVec 2) (i : Fin 2) (t : valueSet ω 2) {a a' : BidVec 2}
    (h : a'.1 1 = a.1 1) :
    (twoBidForm discriminatoryPay).payoff (Function.update b i a') i (threeValue t).1 =
      (twoBidForm discriminatoryPay).payoff (Function.update b i a) i (threeValue t).1 +
        (a.1 0 - a'.1 0) := by
  have hi : i + 1 ≠ i := by revert i; decide
  rw [twoBid_payoff, twoBid_payoff]
  simp only [Function.update_self, Function.update_of_ne hi, discriminatoryPay, h]
  ring

/-- **p. 209** (Krishna): "in any equilibrium of the discriminatory auction bidders always submit
flat demand functions"; this holds for every equilibrium, symmetric or not, and every type. -/
theorem claim_14_flat_equilibrium {β : Fin 2 → valueSet ω 2 → BidVec 2}
    (hβ : ∀ i, Measurable (β i)) (heq : (twoBidGame discriminatoryPay μ).IsBNE β) (i : Fin 2)
    (t : valueSet ω 2) : (β i t).1 0 = (β i t).1 1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  set a : BidVec 2 := β i t with ha
  set a' : BidVec 2 := ⟨fun _ => a.1 1, fun _ _ _ => le_rfl, fun _ => a.2.2 1⟩ with ha'
  refine le_antisymm ?_ (a.2.1 (by decide))
  have h1 := heq i t a'
  have hpm : ∀ a : BidVec 2, (twoBidGame discriminatoryPay μ).interim β i t a =
      ∫ x, (t.1 0 + extraUnit (a.1 1) ((β (i + 1) (x (i + 1))).1 1) * t.1 1 -
        discriminatoryPay a ((β (i + 1) (x (i + 1))).1 1)) ∂(Measure.pi fun _ : Fin 2 => μ) ∧
      Integrable (fun x : Fin 2 → valueSet ω 2 =>
        t.1 0 + extraUnit (a.1 1) ((β (i + 1) (x (i + 1))).1 1) * t.1 1 -
        discriminatoryPay a ((β (i + 1) (x (i + 1))).1 1)) (Measure.pi fun _ : Fin 2 => μ) :=
    fun a => by
      have hc : Measurable fun x : Fin 2 → valueSet ω 2 => (β (i + 1) (x (i + 1))).1 1 :=
        (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
          ((hβ (i + 1)).comp (measurable_pi_apply (i + 1))))
      have hm : Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm discriminatoryPay).payoff
          (Function.update (playAt β x) i a) i (threeValue (x i)).1 := by
        simp only [twoBid_payoff, Function.update_self, Function.update_of_ne hi]
        exact ((measurable_firstValue.comp (measurable_pi_apply i)).add
          (((measurable_extraUnit _).comp hc).mul
            (measurable_secondValue.comp (measurable_pi_apply i)))).sub
              ((isPricing_discriminatory.meas a).comp hc)
      constructor
      · refine (IncompleteGame.interim_indep (fun _ : Fin 2 => μ)
          (fun i b x => (twoBidForm discriminatoryPay).payoff b i (threeValue (x i)).1) β i t a
            hm).trans ?_
        simp only [twoBid_payoff, Function.update_self, Function.update_of_ne hi]
        rfl
      · refine Integrable.of_bound ((((measurable_extraUnit _).comp hc).mul_const _).const_add _
          |>.sub ((isPricing_discriminatory.meas a).comp hc)).aestronglyMeasurable
            (t.1 0 + t.1 1 + 2 * a.1 0) (Filter.Eventually.of_forall fun x => ?_)
        have h2 := extraUnit_mem (a.1 1) ((β (i + 1) (x (i + 1))).1 1)
        have h3 := isPricing_discriminatory.bound a _ ((β (i + 1) (x (i + 1))).2.2 1)
        have h4 := (t.2.2 0).1
        have h5 := (t.2.2 1).1
        have h6 := mul_nonneg h2.1 h5
        have h7 := mul_le_of_le_one_left h5 h2.2
        exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [(hpm a').1, (hpm a).1] at h1
  have h2 : ∀ c, t.1 0 + extraUnit (a'.1 1) c * t.1 1 - discriminatoryPay a' c =
      (t.1 0 + extraUnit (a.1 1) c * t.1 1 - discriminatoryPay a c) + (a.1 0 - a.1 1) := fun c => by
    simp only [discriminatoryPay, ha']
    ring
  simp only [h2] at h1
  rw [integral_add (hpm a).2 (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  linarith

/-- **p. 210** (Krishna): "the argument that this constitutes an equilibrium is straightforward."
Bidding `(β(x_2), β(x_2))` is a symmetric equilibrium of the discriminatory auction. Every type may
deviate to every bid vector. -/
theorem claim_14_discriminatory_equilibrium (h : IsSecondUnitLaw μ D) :
    (twoBidGame discriminatoryPay μ).IsBNE fun _ => discriminatoryStrategy D := by
  have hω := h.top
  have hm := measurable_discriminatoryStrategy (ω := ω) D
  refine twoBid_isBNE (D := D) (fun i t a => ?_) fun i t => ?_
  · obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h (discriminatoryBid_strictMonoOn hω)
      (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
    refine ⟨z, ?_⟩
    rw [(discriminatory_interim h hm i t a hz (by
      filter_upwards [hae] with y hy
      change extraUnit (a.1 1) (discriminatoryBid D (y.1 1)) = _
      rw [extraUnit_of_ne hy.2]
      simp only [hy.1])).2, ← discriminatoryBid_mul]
    have h1 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    have h2 := mul_le_mul_of_nonneg_left hza (D.F_nonneg z)
    linarith
  · rw [(discriminatory_interim h hm i t _ (t.2.2 1) (twoBid_efficient h
      (discriminatoryBid_strictMonoOn hω) (fun _ => rfl) t).1).2, ← discriminatoryBid_mul]
    change t.1 0 - discriminatoryBid D (t.1 1) + D.F (t.1 1) *
      (t.1 1 - discriminatoryBid D (t.1 1)) = _
    ring

/-! ### Payments and uniqueness -/

/-- **Equation (14.12)** (Krishna, p. 210): if all types bid `(g(x_2), g(x_2))`, with a strictly
increasing function `g`, the expected payment of a bidder with the values `(x_1, x_2)` in the
discriminatory auction is `g(x_2) + F_2(x_2) g(x_2)`. -/
theorem equation_14_12 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hβg : ∀ t, (β t).1 0 = g (t.1 1) ∧ (β t).1 1 = g (t.1 1)) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      g (t.1 1) + D.F (t.1 1) * g (t.1 1) := by
  rw [twoBid_expPay isPricing_discriminatory hβ, (discriminatory_interim h hβ i t (β t) (t.2.2 1)
    (twoBid_efficient h hg (fun t => (hβg t).2) t).1).1, (hβg t).1, (hβg t).2]

/-- **Equation (14.11)** (Krishna, p. 210): in every symmetric equilibrium of the discriminatory
auction in which the second bids are given by a strictly increasing function of `x_2`, the expected
payment is that in the Vickrey auction, by revenue equivalence. -/
theorem equation_14_11 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame discriminatoryPay μ).IsBNE fun _ => β) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      lowMean D (t.1 1) := by
  have hω := h.pos
  have h1 := twoBid_equivalence h isPricing_vickrey isPricing_discriminatory measurable_valueBid hβ
    (g := fun y => y) (fun _ _ _ _ h => h) hg (fun _ => rfl) hβg claim_14_vickrey_equilibrium heq
    (t₀ := zeroType hω.le) rfl t
  rw [← twoBid_expPay isPricing_discriminatory hβ i, ← twoBid_expPay isPricing_discriminatory hβ i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i, equation_14_6 h, equation_14_6 h] at h1
  -- the type `(0, 0)` pays nothing
  have h2 : (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i
      (β (zeroType hω.le)) = 0 := by
    refine le_antisymm ?_ ?_
    · have h3 := heq i (zeroType hω.le) zeroBid
      rw [twoBid_interim isPricing_discriminatory hβ,
        twoBid_interim isPricing_discriminatory hβ] at h3
      have h4 : ∀ y, (zeroType hω.le).1 0 + extraUnit (zeroBid.1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - discriminatoryPay zeroBid ((β y).1 1) = 0 := fun y => by
        simp [zeroType, discriminatoryPay, zeroBid]
      simp only [h4, integral_zero] at h3
      have h5 : ∀ y, (zeroType hω.le).1 0 + extraUnit ((β (zeroType hω.le)).1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - discriminatoryPay (β (zeroType hω.le)) ((β y).1 1) =
            -discriminatoryPay (β (zeroType hω.le)) ((β y).1 1) := fun y => by simp [zeroType]
      simp only [h5, integral_neg] at h3
      rw [twoBid_expPay isPricing_discriminatory hβ]
      linarith
    · rw [twoBid_expPay isPricing_discriminatory hβ]
      exact integral_nonneg fun y => (isPricing_discriminatory.bound _ _ ((β y).2.2 1)).1
  have h3 : lowMean D ((zeroType hω.le).1 1) = 0 := intervalIntegral.integral_same
  rw [h2, h3] at h1
  linarith

/-- **Equation (14.13)** (Krishna, p. 210): in every symmetric equilibrium of the discriminatory
auction in which the second bids are given by a strictly increasing function `g` of `x_2`, all types
bid `(β(x_2), β(x_2))` with `β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`. No regularity of `g` is
assumed. -/
theorem equation_14_13 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame discriminatoryPay μ).IsBNE fun _ => β) :
    (∀ z ∈ Set.Icc 0 ω, g z = 1 / (1 + D.F z) * ∫ y in (0 : ℝ)..z, y * D.f y) ∧
      β = discriminatoryStrategy D := by
  have h0 : ∀ t, (β t).1 0 = g (t.1 1) := fun t =>
    (claim_14_flat_equilibrium (fun _ => hβ) heq 0 t).trans (hβg t)
  have h1 : ∀ z ∈ Set.Icc 0 ω, g z = discriminatoryBid D z := fun z hz => by
    set t : valueSet ω 2 := ⟨fun _ => z, fun _ _ _ => le_rfl, fun _ => hz⟩
    have h2 := equation_14_11 h hβ hg hβg heq 0 t
    rw [equation_14_12 h hβ hg (fun t => ⟨h0 t, hβg t⟩) 0 t, ← discriminatoryBid_mul] at h2
    have h3 : (1 + D.F z) * g z = (1 + D.F z) * discriminatoryBid D z := by
      linarith [show g z + D.F z * g z = _ from h2]
    exact mul_left_cancel₀ (one_add_F_pos D z).ne' h3
  refine ⟨h1, funext fun t => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
  · rw [h0, h1 _ (t.2.2 1)]
    rfl
  · rw [hβg, h1 _ (t.2.2 1)]
    rfl

end Krishna.MultiunitRevenue
