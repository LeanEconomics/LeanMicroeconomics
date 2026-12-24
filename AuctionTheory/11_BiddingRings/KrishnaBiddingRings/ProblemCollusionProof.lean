/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.ProblemPartnership

/-!
# Problem 11.4: a collusion-proof mechanism

Krishna, *Auction Theory*, p. 169. Two bidders have values uniform on `[0, 1]`. The higher bidder
`i` gets the object and pays his bid `b_i` to the loser `j`, who pays `1/3` to the seller.

* `problem_11_4_a`: `β(x) = x/3 + 1/6` is a symmetric equilibrium, against all real bids. The
  expected payoff of a bidder with value `x` is `x²/2 ≥ 0`, as in a second-price auction.
* `problem_11_4_b`: the seller receives `1/3` whatever the bids are. The bidders' total profit is
  the value of the winner less `1/3`, and in the equilibrium the winner is the bidder with the
  higher value. So no cartel that chooses the bids and side payments as functions of the values can
  raise the bidders' total profit at any pair of values.
* `problem_11_4_b_refusal`: this uses that both have to take part. A cartel that could withdraw both
  bidders after learning the values would gain `1/81` in expectation.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

/-- **Problem 11.4** (Krishna, p. 169): the mechanism. The bidder who does not get the object pays
`1/3` to the seller and receives the winner's bid. A tie is broken with equal chances. -/
noncomputable def collusionProof : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := pick b i
  pay b i := pick b i * b i + (1 - pick b i) * (1 / 3 - b i.rev)

/-- The strategy `β(x) = x/3 + 1/6`. -/
noncomputable def collusionProofBid : Fin 2 → ℝ → ℝ := fun _ x => 1 / 3 * x + 1 / 6

theorem pick_shift (y : Fin 2 → ℝ) (i : Fin 2) (b c : ℝ) :
    pick (Function.update (fun j => 1 / 3 * y j + c) i b) i =
      pick (Function.update (fun j => 1 / 3 * y j) i (b - c)) i := by
  simp only [pick, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
  have h1 : (1 / 3 * y i.rev + c < b) ↔ (1 / 3 * y i.rev < b - c) := by
    constructor <;> intro h <;> linarith
  have h2 : (b < 1 / 3 * y i.rev + c) ↔ (b - c < 1 / 3 * y i.rev) := by
    constructor <;> intro h <;> linarith
  simp only [h1, h2]

/-- The expected payoff from the bid `b` at the value `x`; `w` is `3 (b - 1/6)` moved to
`[0, 1]`. -/
theorem collusionProof_interim (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < (b - 1 / 6) / (1 / 3) ↔ t < w) :
    collusionProof.interimPayoff uniformPair collusionProofBid i x b =
      (x - b) * w + (1 - w ^ 2) / 6 - (1 - w) / 6 := by
  have h := (integral_pick i hw hzw (x - b) 0 (-1 / 6) (1 / 3)).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  have h2 := pick_shift y i b (1 / 6)
  have h3 := pick_bid (by norm_num : (0 : ℝ) < 1 / 3) y i (b - 1 / 6)
  simp only [collusionProof, collusionProofBid, h2, h3, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 11.4 (a)** (Krishna, p. 169): `β(x) = x/3 + 1/6` is a symmetric equilibrium. At every
value the bid is optimal among all real bids, and the expected payoff is `x²/2`. -/
theorem problem_11_4_a : collusionProof.IsEquilibrium uniformPair collusionProofBid ∧
    ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      collusionProof.interimPayoff uniformPair collusionProofBid i x (collusionProofBid i x) =
        x ^ 2 / 2 := by
  have heq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      collusionProof.interimPayoff uniformPair collusionProofBid i x (collusionProofBid i x) =
        x ^ 2 / 2 := fun i x hx => by
    rw [collusionProof_interim i x _ hx fun t _ => by
      rw [show (collusionProofBid i x - 1 / 6) / (1 / 3) = x by
        simp only [collusionProofBid]; ring],
      collusionProofBid]
    ring
  refine ⟨fun i x hx b => ?_, heq⟩
  have hx := uniformPair_mem.1 hx
  obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp ((b - 1 / 6) / (1 / 3))
  rw [heq i x hx, collusionProof_interim i x b hw hzw]
  have h3 : (w / 3 + 1 / 6) * w ≤ b * w := by
    rcases lt_or_ge ((b - 1 / 6) / (1 / 3)) 0 with h | h
    · rw [h2 h]; simp
    · refine mul_le_mul_of_nonneg_right ?_ hw.1
      have := h1 h
      linarith
  nlinarith [sq_nonneg (x - w)]

/-- The bidders' total profit at the values `x` and the bids `b`. -/
noncomputable def jointProfit (x b : Fin 2 → ℝ) : ℝ :=
  ∑ i, (collusionProof.alloc b i * x i - collusionProof.pay b i)

/-- **Problem 11.4 (b)** (Krishna, p. 169): the bidders cannot gain by colluding against the seller.
The seller's revenue is `1/3` for all bids. The bidders' total profit is at most
`max {x_1, x_2} - 1/3`, and they achieve this in the equilibrium. So if a cartel chooses the bids
`B(x)` and side payments `s(x)`, which bring in no money from outside, as functions of the values,
the total profit is not higher than in the equilibrium at any `x`. -/
theorem problem_11_4_b :
    (∀ b, ∑ i, collusionProof.pay b i = 1 / 3) ∧
      (∀ x b, jointProfit x b ≤ max (x 0) (x 1) - 1 / 3) ∧
      (∀ x, jointProfit x (fun j => collusionProofBid j (x j)) = max (x 0) (x 1) - 1 / 3) ∧
      ∀ (B s : (Fin 2 → ℝ) → Fin 2 → ℝ), (∀ x, ∑ i, s x i ≤ 0) → ∀ x,
        ∑ i, (collusionProof.alloc (B x) i * x i - collusionProof.pay (B x) i + s x i) ≤
          jointProfit x fun j => collusionProofBid j (x j) := by
  have h1 : ∀ b, ∑ i, collusionProof.pay b i = 1 / 3 := fun b => by
    rw [sum_two 0]
    simp only [collusionProof, pick_rev, Fin.rev_rev]
    ring
  have h2 : ∀ x b, jointProfit x b = pick b 0 * x 0 + (1 - pick b 0) * x 1 - 1 / 3 := fun x b => by
    have hr : (Fin.rev 0 : Fin 2) = 1 := rfl
    have hp : pick b 1 = 1 - pick b 0 := by rw [← hr]; exact pick_rev b 0
    rw [jointProfit, Finset.sum_sub_distrib, h1, sum_two 0]
    simp only [collusionProof, hr, hp]
  have h3 : ∀ x b, jointProfit x b ≤ max (x 0) (x 1) - 1 / 3 := fun x b => by
    rw [h2]
    have hp := pick_mem b 0
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x 0) (x 1)) hp.1,
      mul_le_mul_of_nonneg_left (le_max_right (x 0) (x 1)) (sub_nonneg.2 hp.2)]
  have h4 : ∀ x, jointProfit x (fun j => collusionProofBid j (x j)) =
      max (x 0) (x 1) - 1 / 3 := fun x => by
    have hr : (Fin.rev 0 : Fin 2) = 1 := rfl
    rw [h2]
    simp only [pick, collusionProofBid, hr]
    rcases lt_trichotomy (x 0) (x 1) with h | h | h
    · have h5 : ¬ (1 / 3 * x 1 + 1 / 6 < 1 / 3 * x 0 + 1 / 6) := by linarith
      have h6 : 1 / 3 * x 0 + 1 / 6 < 1 / 3 * x 1 + 1 / 6 := by linarith
      simp only [h5, h6, ↓reduceIte, max_eq_right h.le]; ring
    · simp only [h, lt_irrefl, ↓reduceIte, max_self]; ring
    · have h5 : 1 / 3 * x 1 + 1 / 6 < 1 / 3 * x 0 + 1 / 6 := by linarith
      simp only [h5, ↓reduceIte, max_eq_left h.le]; ring
  refine ⟨h1, h3, h4, fun B s hs x => ?_⟩
  rw [Finset.sum_add_distrib, h4]
  have := h3 x (B x)
  rw [jointProfit] at this
  linarith [hs x]

/-- The answer to Problem 11.4 (b) presumes that the bidders must take part. At some values, those
with `max {x_1, x_2} < 1/3`, their total equilibrium profit is negative. If a cartel could withdraw
both bidders after they have learned their values, it would gain `E[max {1/3 - max {X_1, X_2}, 0}] =
1/81`. -/
theorem problem_11_4_b_refusal :
    (∀ x : Fin 2 → ℝ, max (x 0) (x 1) < 1 / 3 →
      jointProfit x (fun j => collusionProofBid j (x j)) < 0) ∧
      ∫ x, max 0 (jointProfit x fun j => collusionProofBid j (x j)) ∂uniformPair.prior -
        ∫ x, jointProfit x (fun j => collusionProofBid j (x j)) ∂uniformPair.prior = 1 / 81 := by
  refine ⟨fun x hx => by rw [problem_11_4_b.2.2.1]; linarith, ?_⟩
  have := unif.isProbabilityMeasure_law
  have h0 : ∀ x : Fin 2 → ℝ, max (x 0) (x 1) = orderStat 1 x := fun x =>
    eq_of_forall_ge_iff fun t => by
      rw [orderStat_one_le_iff, max_le_iff]
      exact ⟨fun h i => by fin_cases i <;> simp [h.1, h.2], fun h => ⟨h 0, h 1⟩⟩
  have hmp : MeasurePreserving (orderStat 1 : (Fin 2 → ℝ) → ℝ) uniformPair.prior
      (highestDist unif 2 (by norm_num)).law :=
    ⟨measurable_orderStat 1, by
      rw [highestDist_law]; exact map_orderStat_pi (ι := Fin 2) unif.law (Fintype.card_fin 2) 1⟩
  have hint : Integrable (fun t : ℝ => t - 1 / 3) (highestDist unif 2 (by norm_num)).law :=
    ((highestDist unif 2 (by norm_num)).integrable_id_of_finite (EReal.coe_lt_top 1)).sub
      (by have := (highestDist unif 2 (by norm_num)).isProbabilityMeasure_law
          exact integrable_const _)
  have hint2 : Integrable (fun t : ℝ => max 0 (t - 1 / 3))
      (highestDist unif 2 (by norm_num)).law :=
    hint.pos_part.congr (Filter.Eventually.of_forall fun t => max_comm _ _)
  have e1 : ∀ x : Fin 2 → ℝ, jointProfit x (fun j => collusionProofBid j (x j)) =
      orderStat 1 x - 1 / 3 := fun x => by rw [problem_11_4_b.2.2.1, h0]
  simp only [e1]
  refine (integral_sub (hmp.integrable_comp_of_integrable hint2)
    (hmp.integrable_comp_of_integrable hint)).symm.trans ?_
  have h1 := integral_map (μ := uniformPair.prior) hmp.measurable.aemeasurable
    (f := fun t : ℝ => max 0 (t - 1 / 3) - (t - 1 / 3))
    (by rw [hmp.map_eq]; exact (hint2.sub hint).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  refine h1.symm.trans ?_
  rw [ValueDist.integral_law_openSupport]
  change ∫ t in openSupport ((1 : ℝ) : EReal), _ = _
  rw [openSupport_coe, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 3)]
  · have h2 : ∫ t in (0 : ℝ)..(1 / 3), (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t =
        ∫ t in (0 : ℝ)..(1 / 3), (2 / 3 * t - 2 * t ^ 2) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      simp only [highestPDF, ValueDist.uniformDist_f one_pos ht',
        ValueDist.uniformDist_F one_pos (Set.Ioo_subset_Icc_self ht'),
        max_eq_left (by linarith [ht.2] : t - 1 / 3 ≤ 0)]
      norm_num
      ring
    have h3 : ∫ t in (1 / 3 : ℝ)..1, (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t =
        0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at ht
      change (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t = 0
      rw [max_eq_right (by linarith [ht.1]), sub_self, zero_mul]
    change (∫ t in (0 : ℝ)..(1 / 3), (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t) +
      (∫ t in (1 / 3 : ℝ)..1, (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t) = _
    have i1 : IntervalIntegrable (fun t : ℝ => 2 / 3 * t) volume 0 (1 / 3) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 (1 / 3) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [h2, h3, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  all_goals
    exact ((highestPDF_integrable unif (by norm_num)).1.intervalIntegrable).continuousOn_mul
      ((continuous_const.max (continuous_id.sub continuous_const)).sub
        (continuous_id.sub continuous_const)).continuousOn

end Krishna.BiddingRings
