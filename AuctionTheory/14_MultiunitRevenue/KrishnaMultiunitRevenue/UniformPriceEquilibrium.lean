/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.TwoBidAuctions
import KrishnaMultiunitRevenue.UniformBidFunction

/-!
# The Vickrey and the uniform-price auction for three units and two bidders

Krishna, *Auction Theory*, §14.2 (pp. 207-209). Each bidder submits two bids.

* `claim_14_vickrey_dominant`, `claim_14_vickrey_equilibrium`: truthful bidding.
* `equation_14_6`: the expected payment in the Vickrey auction, `∫₀^{x_2} y f_2(y) dy`.
* `claim_14_uniform_equilibrium`: bidding `(x_1, β(x_2))` is an equilibrium of the uniform-price
  auction, for all types and against all bid vectors.
* `equation_14_8`: the expected payment in the uniform-price auction if the second bids are `g(x_2)`
  with any strictly increasing `g`; `equation_14_7`: in equilibrium it is that of the Vickrey
  auction, by revenue equivalence.
* `claim_14_uniform_unique`: hence `g = β` in every symmetric equilibrium with strictly increasing
  second bids `g(x_2)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ] {D : ValueDist}

/-! ### The Vickrey auction -/

omit [IsProbabilityMeasure μ] in
/-- **p. 207** (Krishna): in the Vickrey auction truthful bidding is optimal whatever the rival
does. -/
theorem claim_14_vickrey_dominant (b : Fin 2 → BidVec 2) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 2) : (twoBidForm vickreyPay).payoff (Function.update b i a) i (threeValue t).1 ≤
      (twoBidForm vickreyPay).payoff (Function.update b i (valueBid t)) i (threeValue t).1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  rw [twoBid_payoff, twoBid_payoff]
  simp only [Function.update_self, Function.update_of_ne hi, vickreyPay]
  set c := (b (i + 1)).1 1
  change _ ≤ t.1 0 + extraUnit (t.1 1) c * t.1 1 - extraUnit (t.1 1) c * c
  have h1 := extraUnit_mem (a.1 1) c
  have h2 : extraUnit (t.1 1) c * (t.1 1 - c) = max (t.1 1 - c) 0 := by
    rcases lt_trichotomy c (t.1 1) with h | h | h
    · rw [extraUnit_of_ne h.ne, ite_eq_left h, one_mul, max_eq_left (by linarith)]
    · rw [h, sub_self, mul_zero, max_self]
    · rw [extraUnit_of_ne h.ne', ite_eq_right (not_lt.2 h.le), zero_mul,
        max_eq_right (by linarith)]
  have h3 : extraUnit (a.1 1) c * (t.1 1 - c) ≤ max (t.1 1 - c) 0 := by
    rcases le_total 0 (t.1 1 - c) with h | h
    · rw [max_eq_left h]
      exact mul_le_of_le_one_left h h1.2
    · rw [max_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos h1.1 h
  linarith

theorem claim_14_vickrey_equilibrium : (twoBidGame vickreyPay μ).IsBNE fun _ => valueBid := by
  intro i t a
  rw [twoBid_interim isPricing_vickrey measurable_valueBid,
    twoBid_interim isPricing_vickrey measurable_valueBid]
  have h1 := fun a : BidVec 2 => twoBid_integrable (μ := μ) isPricing_vickrey
    (measurable_valueBid (ω := ω) (K := 2)) a
  refine integral_mono
    (((integrable_const _).add ((h1 a).1.mul_const _)).sub (h1 a).2)
    (((integrable_const _).add ((h1 (valueBid t)).1.mul_const _)).sub (h1 (valueBid t)).2)
    fun y => ?_
  have hi : i + 1 ≠ i := by revert i; decide
  have h2 := claim_14_vickrey_dominant (fun _ => valueBid y) i t a
  rw [twoBid_payoff, twoBid_payoff] at h2
  simpa only [Function.update_self, Function.update_of_ne hi] using h2

/-- **Equation (14.6)** (Krishna, p. 207): the expected payment of a bidder with the values
`(x_1, x_2)` in the Vickrey auction is `∫₀^{x_2} y f_2(y) dy`. It is equal to
`Prob[X_2 < x_2] E[X_2 | X_2 < x_2]` by `lowMean_eq`, and does not depend on `x_1`. -/
theorem equation_14_6 (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm vickreyPay).expPay (fun _ => μ) (fun _ => valueBid) i (valueBid t) =
      lowMean D (t.1 1) := by
  rw [twoBid_expPay isPricing_vickrey measurable_valueBid]
  have h1 := (twoBid_interim_at h isPricing_vickrey measurable_valueBid i t (valueBid t)
    (t.2.2 1) (q := fun y => y) (c := 0) aestronglyMeasurable_id
    (C := ω) (fun y hy => abs_le.2 ⟨by linarith [hy.1, hy.2], hy.2⟩)
    (twoBid_efficient h (g := fun y => y) (fun _ _ _ _ h => h) (fun _ => rfl) t).1 (by
      filter_upwards [(twoBid_efficient h (g := fun y => y) (β := valueBid)
        (fun _ _ _ _ h => h) (fun _ => rfl) t).1] with y hy
      rw [vickreyPay, hy]
      change _ * y.1 1 = _
      split_ifs <;> simp)).1
  rw [h1, mul_zero, add_zero, lowMean]

/-! ### The uniform-price auction -/

/-- The strategy `(x_1, β(x_2))` in the uniform-price auction, with `β = uniformBid D`. -/
noncomputable def uniformStrategy (hω : D.ω = (ω : EReal)) (t : valueSet ω 2) : BidVec 2 :=
  ⟨![t.1 0, uniformBid D (t.1 1)], by
    have h0 := t.2.2 0
    have h1 := uniformBid_mem hω (t.2.2 1)
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    exact ⟨Fin.antitone_iff_succ_le.2 fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact h1.2.trans h2, Fin.forall_fin_two.2 ⟨h0.1, h1.1.1⟩⟩⟩

theorem measurable_uniformStrategy (hω : D.ω = (ω : EReal)) :
    Measurable (uniformStrategy (ω := ω) hω) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [measurable_firstValue, (uniformBid_measurable hω).comp measurable_secondValue]

/-- The payment in the uniform-price auction without a tie. -/
theorem uniformPay_of_ne (a : BidVec 2) {c : ℝ} (h : c ≠ a.1 1) :
    uniformPay a c = if c < a.1 1 then 2 * c else a.1 1 := by
  rw [uniformPay, extraUnit_of_ne h]
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp only [h1, ↓reduceIte, min_eq_right h1.le]
    ring
  · simp only [not_lt.2 h1.le, ↓reduceIte, min_eq_left h1.le]
    ring

/-- **p. 209** (Krishna): "the argument that this constitutes an equilibrium is straightforward."
Bidding `(x_1, β(x_2))` is a symmetric equilibrium of the uniform-price auction. Every type may
deviate to every bid vector. -/
theorem claim_14_uniform_equilibrium (h : IsSecondUnitLaw μ D) :
    (twoBidGame uniformPay μ).IsBNE fun _ => uniformStrategy h.top := by
  have hω := h.top
  have hm := aestronglyMeasurable_of_monotoneOn hω
    (g := fun y => 2 * uniformBid D y) fun x hx y hy hxy =>
      mul_le_mul_of_nonneg_left (uniformBid_monotone hω hxy) (by norm_num)
  have hC : ∀ y ∈ Set.Icc 0 ω, |2 * uniformBid D y| ≤ 2 * ω := fun y hy => by
    have h1 := (uniformBid_mem hω hy).1
    exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.2]⟩
  -- the payoff from any bids
  have key : ∀ (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2), ∀ z ∈ Set.Icc 0 ω,
      (uniformBid D z = a.1 1 ∨ z = ω) →
      (∀ᵐ y : valueSet ω 2 ∂μ, (uniformBid D (y.1 1) < a.1 1 ↔ y.1 1 < z) ∧
        uniformBid D (y.1 1) ≠ a.1 1) →
      (twoBidGame uniformPay μ).interim (fun _ => uniformStrategy hω) i t a =
        t.1 0 + (D.F z * t.1 1 - lowMean D z) := fun i t a z hz hza hae => by
    have h1 := (twoBid_interim_at h isPricing_uniform (measurable_uniformStrategy hω) i t a hz
      (c := a.1 1) hm hC (by
        filter_upwards [hae] with y hy
        change extraUnit (a.1 1) (uniformBid D (y.1 1)) = _
        rw [extraUnit_of_ne hy.2]
        simp only [hy.1]) (by
        filter_upwards [hae] with y hy
        change uniformPay a (uniformBid D (y.1 1)) = _
        rw [uniformPay_of_ne a hy.2]
        simp only [hy.1])).2
    have h2 : (1 - D.F z) * a.1 1 = (1 - D.F z) * uniformBid D z := by
      rcases hza with h3 | h3
      · rw [h3]
      · rw [h3, tail_zero hω le_rfl, zero_mul, zero_mul]
    rw [h1, h2, ← uniformBid_equation hω hz, lowMean]
  refine twoBid_isBNE (D := D) (fun i t a => ?_) fun i t => ?_
  · obtain ⟨z, hz, hza, -, hae⟩ := exists_cutoff h (uniformBid_strictMonoOn hω)
      (uniformBid_continuousOn hω) uniformBid_zero (a.2.2 1)
    exact ⟨z, (key i t a z hz hza hae).le⟩
  · refine key i t _ (t.1 1) (t.2.2 1) (Or.inl rfl) ?_
    filter_upwards [h.ae_mem (t.1 1)] with y hy
    exact ⟨(uniformBid_strictMonoOn hω).lt_iff_lt (y.2.2 1) (t.2.2 1),
      fun he => hy.2 ((uniformBid_strictMonoOn hω).injOn (y.2.2 1) (t.2.2 1) he)⟩

/-- **Equation (14.8)** (Krishna, p. 208): if the second bids are `g(x_2)`, with a strictly
increasing function `g`, the expected payment of a bidder with the values `(x_1, x_2)` in the
uniform-price auction is `∫₀^{x_2} 2 g(y) f_2(y) dy + (1 - F_2(x_2)) g(x_2)`. The first bids do not
matter. -/
theorem equation_14_8 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (i : Fin 2)
    (t : valueSet ω 2) : (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      (∫ y in (0 : ℝ)..t.1 1, 2 * g y * D.f y) + (1 - D.F (t.1 1)) * g (t.1 1) := by
  have hω := h.pos
  have hg0 : ∀ y ∈ Set.Icc 0 ω, 0 ≤ g y := fun y hy => by
    have h1 := (β ⟨fun _ => y, fun _ _ _ => le_rfl, fun _ => hy⟩).2.2 1
    rwa [hβg] at h1
  rw [twoBid_expPay isPricing_uniform hβ]
  refine (twoBid_interim_at h isPricing_uniform hβ i t (β t) (t.2.2 1) (c := g (t.1 1))
    (aestronglyMeasurable_of_monotoneOn h.top (g := fun y => 2 * g y) fun x hx y hy hxy =>
      mul_le_mul_of_nonneg_left (hg.monotoneOn hx hy hxy) (by norm_num)) (C := 2 * g ω)
    (fun y hy => ?_) (twoBid_efficient h hg hβg t).1 ?_).1
  · have h1 := hg0 y hy
    have h2 := hg.monotoneOn hy ⟨hω.le, le_rfl⟩ hy.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [h.ae_mem (t.1 1)] with y hy
    have h1 : g (y.1 1) ≠ g (t.1 1) := fun he => hy.2 (hg.injOn (y.2.2 1) (t.2.2 1) he)
    rw [uniformPay_of_ne _ (by rw [hβg, hβg]; exact h1), hβg, hβg]
    simp only [hg.lt_iff_lt (y.2.2 1) (t.2.2 1)]

/-- The bids `(0, 0)`. -/
def zeroBid : BidVec 2 := ⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The type with the value vector `(0, 0)`. -/
def zeroType (hω : 0 ≤ ω) : valueSet ω 2 := ⟨0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hω⟩⟩

/-- **Equation (14.7)** (Krishna, p. 208): in every symmetric equilibrium of the uniform-price
auction in which the second bids are given by a strictly increasing function of `x_2`, the expected
payment is that in the Vickrey auction, by revenue equivalence. -/
theorem equation_14_7 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame uniformPay μ).IsBNE fun _ => β) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β t) = lowMean D (t.1 1) := by
  have hω := h.pos
  have h1 := twoBid_equivalence h isPricing_vickrey isPricing_uniform measurable_valueBid hβ
    (g := fun y => y) (fun _ _ _ _ h => h) hg (fun _ => rfl) hβg claim_14_vickrey_equilibrium heq
    (t₀ := zeroType hω.le) rfl t
  rw [← twoBid_expPay isPricing_uniform hβ i, ← twoBid_expPay isPricing_uniform hβ i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i, equation_14_6 h, equation_14_6 h] at h1
  -- the type `(0, 0)` pays nothing
  have h2 : (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β (zeroType hω.le)) =
      0 := by
    refine le_antisymm ?_ ?_
    · have h3 := heq i (zeroType hω.le) zeroBid
      rw [twoBid_interim isPricing_uniform hβ, twoBid_interim isPricing_uniform hβ] at h3
      have h4 : ∀ y, (zeroType hω.le).1 0 + extraUnit (zeroBid.1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - uniformPay zeroBid
            ((β y).1 1) = 0 := fun y => by
        have h5 : min (zeroBid.1 1) ((β y).1 1) = 0 := min_eq_left ((β y).2.2 1)
        simp only [uniformPay, h5]
        simp [zeroType]
      simp only [h4, integral_zero] at h3
      have h5 : ∀ y, (zeroType hω.le).1 0 + extraUnit ((β (zeroType hω.le)).1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - uniformPay (β (zeroType hω.le)) ((β y).1 1) =
            -uniformPay (β (zeroType hω.le)) ((β y).1 1) := fun y => by simp [zeroType]
      simp only [h5, integral_neg] at h3
      rw [twoBid_expPay isPricing_uniform hβ]
      linarith
    · rw [twoBid_expPay isPricing_uniform hβ]
      exact integral_nonneg fun y => (isPricing_uniform.bound _ _ ((β y).2.2 1)).1
  have h3 : lowMean D ((zeroType hω.le).1 1) = 0 := intervalIntegral.integral_same
  rw [h2, h3] at h1
  linarith

/-- **p. 208** (Krishna): "if `β` is the equilibrium bidding strategy for the second unit, then it
must satisfy" the integral equation; hence it is the solution of (14.9). In every symmetric
equilibrium of the uniform-price auction in which the second bids are given by a strictly increasing
function `g` of `x_2`, we have `g = β` on `[0, ω)`. (The bid of the type `x_2 = ω`, which has
probability zero, is not determined.) No differentiability or continuity of `g` is assumed. -/
theorem claim_14_uniform_unique (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2}
    (hβ : Measurable β) {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (heq : (twoBidGame uniformPay μ).IsBNE fun _ => β) :
    (∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
        (∫ y in (0 : ℝ)..z, 2 * g y * D.f y) + (1 - D.F z) * g z) ∧
      ∀ z ∈ Set.Ico 0 ω, g z = uniformBid D z := by
  have h1 : ∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * g y * D.f y) + (1 - D.F z) * g z := fun z hz => by
    set t : valueSet ω 2 := ⟨fun _ => z, fun _ _ _ => le_rfl, fun _ => hz⟩
    exact (equation_14_7 h hβ hg hβg heq 0 t).symm.trans (equation_14_8 h hβ hg hβg 0 t)
  have hω := h.pos
  refine ⟨h1, fun z hz => equation_integral_unique h.top (fun x hx => ?_)
    (fun x hx => h1 x ⟨hx.1, hx.2.le⟩) hz⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  have hsub : Set.Ioc 0 x ⊆ Set.Icc 0 ω := fun y hy => ⟨hy.1.le, hy.2.trans hx.2.le⟩
  refine Integrable.bdd_mul D.f_int.integrableOn (c := |g 0| + |g ω|)
    ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg.monotoneOn).mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : y ∈ Set.Icc 0 ω := ⟨hy.1.le, hy.2.trans hx.2.le⟩
  have h2 := hg.monotoneOn ⟨le_rfl, hω.le⟩ hy' hy'.1
  have h3 := hg.monotoneOn hy' ⟨hω.le, le_rfl⟩ hy'.2
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [neg_abs_le (g 0), abs_nonneg (g ω)],
    by linarith [le_abs_self (g ω), abs_nonneg (g 0)]⟩

end Krishna.MultiunitRevenue
