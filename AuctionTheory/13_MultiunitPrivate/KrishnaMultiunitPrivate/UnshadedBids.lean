/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.ZeroPriceExample

/-!
# An undominated equilibrium without demand reduction for the second unit

Krishna, *Auction Theory*, Proposition 13.4 (p. 194), last clause.

The proposition says that in every undominated equilibrium of the uniform-price auction the bids for
*all* units other than the first are lower than the marginal values. `proposition_13_4` proves this
for the units `k ≥ K - N + 2`. The restriction is needed: `unshaded_isUndominatedEq`: with four
units, two bidders, and values that are the order statistics of four uniform draws, bidding
`(x_1, x_2, 0, 0)` is a symmetric equilibrium in undominated strategies. A bidder wins two units
whatever he bids for the second one, so that this bid never determines the price, and nothing is
gained by shading it. `proposition_13_4_printed_false` states the conclusion.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- The strategy `(x_1, x_2, 0, 0)`. -/
noncomputable def firstTwo (t : valueSet 1 4) : BidVec 4 :=
  ⟨fun k => if (k : ℕ) < 2 then t.1 k else 0, by
    refine ⟨fun k l hkl => ?_, fun k => ?_⟩
    · have h1 : (k : ℕ) ≤ l := hkl
      dsimp only
      split_ifs with h2 h3 h3
      · exact t.2.1 hkl
      · omega
      · exact (t.2.2 k).1
      · exact le_rfl
    · dsimp only
      split_ifs
      exacts [(t.2.2 k).1, le_rfl]⟩

theorem firstTwo_apply (t : valueSet 1 4) : (firstTwo t).1 0 = t.1 0 ∧ (firstTwo t).1 1 = t.1 1 ∧
    (firstTwo t).1 2 = 0 ∧ (firstTwo t).1 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem measurable_firstTwo : Measurable firstTwo := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  by_cases h : (k : ℕ) < 2
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply k).comp measurable_subtype_coe
  · simp only [h, ↓reduceIte]
    exact measurable_const

/-- The integral of a distribution function that is a polynomial on `[0, 1]`. -/
theorem integral_cdf_eq {F p P : ℝ → ℝ} (hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, F y = p y)
    (hP : ∀ y, HasDerivAt P (p y) y) (hp : Continuous p) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..b, F z = P b - P 0 := by
  rw [intervalIntegral.integral_congr (g := p) fun z hz => ?_]
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y)
      (hp.intervalIntegrable _ _)
  · rw [Set.uIcc_of_le hb.1] at hz
    exact hF z ⟨hz.1, hz.2.trans hb.2⟩

theorem fourDraws_cdf {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (uniformValues 4).real {t | t.1 0 ≤ y} = y ^ 4 ∧
      (uniformValues 4).real {t | t.1 1 ≤ y} = 4 * y ^ 3 - 3 * y ^ 4 := by
  rw [uniformValues_cdf 0 hy, uniformValues_cdf 1 hy]
  constructor
  · simp
  · have : (((1 : Fin 4) : ℕ) + 1) = 2 := rfl
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring

/-- A bid of `0` contributes nothing to the payoff. -/
theorem unitSurplus_zero {m : ℕ} {x c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    unitSurplus m x 0 c c' = 0 := by
  rw [unitSurplus, ite_eq_right (not_lt.2 hc), max_eq_right (by linarith)]
  simp

/-- With four units, two bidders, and values that are the order statistics of four uniform draws,
bidding `(x_1, x_2, 0, 0)` is a symmetric equilibrium of the uniform-price auction in undominated
strategies. -/
theorem unshaded_isUndominatedEq :
    ((uniformPrice (Fin 2) 4).privateGame (symmetricSignals (Fin 2) (uniformValues 4)
      (uniformValues_isValueLaw 4).2) fun _ => valueBid).IsUndominatedEq fun _ => firstTwo := by
  have := (uniformValues_isValueLaw 4).2
  have hne : Nonempty (valueSet 1 4) := nonempty_of_isProbabilityMeasure (uniformValues 4)
  have hle : ∀ t k, (firstTwo t).1 k ≤ (valueBid t).1 k := fun t k => by
    change (if (k : ℕ) < 2 then t.1 k else 0) ≤ t.1 k
    split_ifs
    exacts [le_rfl, (t.2.2 k).1]
  have h1le : ∀ t k, (firstTwo t).1 k ≤ 1 := fun t k => (hle t k).trans (t.2.2 k).2
  have hmp := fun l => measurable_prevRival measurable_firstTwo l
  have hmr : ∀ l : Fin 4, Measurable fun y => (firstTwo y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_firstTwo)
  have hD : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 4 - 3 / 5 * y ^ 5) (4 * y ^ 3 - 3 * y ^ 4) y :=
    fun y => ((hasDerivAt_pow 4 y).sub ((hasDerivAt_pow 5 y).const_mul (3 / 5))).congr_deriv (by
      norm_num; ring)
  have hD' : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 5 / 5) (y ^ 4) y :=
    fun y => ((hasDerivAt_pow 5 y).div_const 5).congr_deriv (by norm_num)
  have e1 : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, (uniformValues 4).real {t | t.1 0 ≤ z} =
      b ^ 5 / 5 := fun b hb => by
    rw [integral_cdf_eq (fun y hy => (fourDraws_cdf hy).1) hD' (by fun_prop) hb]
    norm_num
  have e2 : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, (uniformValues 4).real {t | t.1 1 ≤ z} =
      b ^ 4 - 3 / 5 * b ^ 5 := fun b hb => by
    rw [integral_cdf_eq (fun y hy => (fourDraws_cdf hy).2) hD (by fun_prop) hb]
    norm_num
  have e3 : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b,
      (uniformValues 4).real {_t | (0 : ℝ) ≤ z} = b := fun b hb => by
    rw [integral_cdf_eq (p := fun _ => 1) (P := fun y => y) (fun y hy => ?_)
      (fun y => hasDerivAt_id y) continuous_const hb, sub_zero]
    simp [hy.1]
  have hz : ∀ t (l : Fin 4), 2 ≤ (l : ℕ) → ∫ y, unitSurplus (l : ℕ) ((valueBid t).1 l)
      ((firstTwo t).1 l) ((firstTwo y).1 (Fin.rev l)) (prevRival firstTwo l y)
        ∂(uniformValues 4) = 0 := fun t l hl => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have h2 : (firstTwo t).1 l = 0 := ite_eq_right (not_lt.2 hl)
    simp only [h2]
    exact unitSurplus_zero ((firstTwo y).2.2 _) (prevRival_nonneg _ _ _)
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn (uniformValues 4)
    measurable_valueBid measurable_firstTwo h1le Set.univ (fun t _ => hle t)
      fun t _ l b hb => ?_), fun i => ?_⟩
  · -- it is enough to consider bids up to `1` for the last two units
    have key : ∀ l : Fin 4, 2 ≤ (l : ℕ) → (∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue (uniformValues 4)
        (fun y => (firstTwo y).1 (Fin.rev l)) (prevRival firstTwo l) l ((valueBid t).1 l) b ≤ 0) →
        ∀ b, 0 ≤ b → unitValue (uniformValues 4)
          (fun y => (firstTwo y).1 (Fin.rev l)) (prevRival firstTwo l) l ((valueBid t).1 l) b ≤
        ∫ y, unitSurplus l ((valueBid t).1 l) ((firstTwo t).1 l) ((firstTwo y).1 (Fin.rev l))
          (prevRival firstTwo l y) ∂(uniformValues 4) := fun l hl h b hb => by
      rw [hz t l hl]
      rcases le_or_gt b 1 with h' | h'
      · exact h b ⟨hb, h'⟩
      · refine (unitValue_le_one (hmr l) (hmp l) (fun y => h1le y _) (fun y => ?_) _
          (t.2.2 l).2 h').trans (h 1 ⟨zero_le_one, le_rfl⟩)
        unfold prevRival
        split_ifs
        exacts [zero_le_one, h1le y _]
    fin_cases l
    · have h1 := unitValue_zero (P := uniformValues 4) (c := fun y => (firstTwo y).1 (Fin.rev 0))
        (c' := prevRival firstTwo 0) (fun _ => rfl) (fun _ => rfl) 0 (t.2.2 0).1 hb
      exact h1.1.trans h1.2.ge
    · have h1 := unitValue_zero (P := uniformValues 4) (c := fun y => (firstTwo y).1 (Fin.rev 1))
        (c' := prevRival firstTwo 1) (fun _ => rfl) (fun _ => rfl) 1 (t.2.2 1).1 hb
      exact h1.1.trans h1.2.ge
    · refine key 2 le_rfl (fun b hb => ?_) b hb
      have hx := (t.2.2 2).2
      change (uniformValues 4).real {y | y.1 1 < b} * (t.1 2 - b) +
        (uniformValues 4).real {y | y.1 1 = b} * max (t.1 2 - b) 0 +
          (((2 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, (uniformValues 4).real {y | y.1 1 ≤ z}) -
            ((2 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, (uniformValues 4).real {_y | (0 : ℝ) ≤ z}) ≤ 0
      rw [(uniformValues_atom 1 b).1, (uniformValues_atom 1 b).2, (fourDraws_cdf hb).2, e2 b hb,
        e3 b hb]
      push_cast
      have h2 : 0 ≤ 4 * b ^ 3 - 3 * b ^ 4 := by
        have := mul_nonneg (pow_nonneg hb.1 3) (by linarith [hb.2] : (0 : ℝ) ≤ 4 - 3 * b)
        nlinarith
      have h3 := mul_nonneg h2 (sub_nonneg.2 hx)
      have h4 : 0 ≤ b * (2 - 4 * b ^ 2 + 4 * b ^ 3 - 6 / 5 * b ^ 4) := by
        refine mul_nonneg hb.1 ?_
        have h5 : b ^ 4 ≤ b ^ 2 := pow_le_pow_of_le_one hb.1 hb.2 (by norm_num)
        nlinarith [sq_nonneg (b - 2 / 3), mul_nonneg hb.1 (sq_nonneg (b - 2 / 3)), hb.1, hb.2,
          mul_nonneg hb.1 (sub_nonneg.2 hb.2)]
      nlinarith
    · refine key 3 (by decide) (fun b hb => ?_) b hb
      have hx := (t.2.2 3).2
      change (uniformValues 4).real {y | y.1 0 < b} * (t.1 3 - b) +
        (uniformValues 4).real {y | y.1 0 = b} * max (t.1 3 - b) 0 +
          (((3 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, (uniformValues 4).real {y | y.1 0 ≤ z}) -
            ((3 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, (uniformValues 4).real {y | y.1 1 ≤ z}) ≤ 0
      rw [(uniformValues_atom 0 b).1, (uniformValues_atom 0 b).2, (fourDraws_cdf hb).1, e1 b hb,
        e2 b hb]
      push_cast
      have h2 := mul_nonneg (pow_nonneg hb.1 4) (sub_nonneg.2 hx)
      have h3 := mul_nonneg (pow_nonneg hb.1 4) (sub_nonneg.2 hb.2)
      have h4 := pow_nonneg hb.1 4
      nlinarith
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact claim_13_undominated_of_le i (valueBid t) (firstTwo t) (fun k hk => by
      obtain rfl : k = 0 := Fin.ext hk
      rfl) (hle t)

/-- **Proposition 13.4** (Krishna, p. 194), as printed, is false for more than two units: there is a
symmetric model with independent private values and full support, and an undominated symmetric
equilibrium of the uniform-price auction in which every type bids his marginal value for the
second unit. This value is positive almost surely. (There are four units and two bidders.) -/
theorem proposition_13_4_printed_false : ∃ (μ : Measure (valueSet 1 4))
    (hμ : IsProbabilityMeasure μ) (β : valueSet 1 4 → BidVec 4), IsValueLaw 1 4 (μ.map (↑)) ∧
      Measurable β ∧ ((uniformPrice (Fin 2) 4).privateGame (symmetricSignals (Fin 2) μ hμ)
        fun _ => valueBid).IsUndominatedEq (fun _ => β) ∧ (∀ t, (β t).1 1 = t.1 1) ∧
          ∀ᵐ t ∂μ, 0 < t.1 1 :=
  ⟨uniformValues 4, (uniformValues_isValueLaw 4).2, firstTwo, (uniformValues_isValueLaw 4).1,
    measurable_firstTwo, unshaded_isUndominatedEq, fun t => (firstTwo_apply t).2.1,
      (ae_of_ae_map measurable_subtype_coe.aemeasurable
        (uniformValues_isValueLaw 4).1.ae_mem_Ioo).mono fun _ h => (h.2 1).1⟩

end Krishna.MultiunitPrivate
