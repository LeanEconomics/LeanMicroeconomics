/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.Knockout
import KrishnaBiddingRings.KnockoutEquilibrium
import KrishnaMechanismDesign.ProblemPartnership

/-!
# Problem 11.3: the preauction knockout with two uniform bidders

Krishna, *Auction Theory*, p. 168. The object is sold by a second-price auction to two bidders with
values uniform on `[0, 1]`, who form a cartel. The problem does not say which of the two knockouts
of the chapter is meant.

* `problem_11_3`: in the PAKT of §11.1.1, which is a second-price knockout, both report their values
  to the centre. This is weakly dominant, and no other report is. The member with the higher report
  pays the other report to the centre, which gives `1/6` to each of them in advance.
* `problem_11_3_first_price`: in the first-price knockout, where the winner pays his bid to the
  other member, the equilibrium strategy is `β(x) = x/3`.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

/-- **Problem 11.3** (Krishna, p. 168), with the PAKT of §11.1.1 and no reserve price. Truthful
reports (followed by a truthful bid at the auction) are optimal whatever the other member does, and
every other report is worse than the truth in some circumstances. The member who gets the object
pays the other's report to the centre. With transfers of `1/6` to each member the centre's budget is
balanced in expectation. -/
theorem problem_11_3 (i : Fin 2) :
    (∀ (t z b : Fin 2 → ℝ) (v z' b' : ℝ),
      paktPayoff Finset.univ 0 t (Function.update z i z') (Function.update b i b') i v ≤
        paktPayoff Finset.univ 0 t (Function.update z i v) (Function.update b i v) i v) ∧
      (∀ (t : Fin 2 → ℝ) (v z' : ℝ), 0 < v → z' ≠ v → ∃ z b : Fin 2 → ℝ,
        paktPayoff Finset.univ 0 t (Function.update z i z') (Function.update b i z') i v <
          paktPayoff Finset.univ 0 t (Function.update z i v) (Function.update b i v) i v) ∧
      (∀ z b : Fin 2 → ℝ, 0 ≤ z i.rev → paktFee Finset.univ 0 z b i = z i.rev) ∧
      ∫ x, centreBudget Finset.univ 0 (fun _ => 1 / 6) x ∂uniformPair.prior = 0 := by
  have hrev : i.rev ≠ i := fin_two_rev_ne i
  refine ⟨fun t z b v z' b' => claim_11_n (Finset.mem_univ i) 0 t z b v z' b',
    fun t v z' hv hne => claim_11_n_strict (Finset.mem_univ i) (Finset.mem_univ i.rev) hrev t hne
      (hv.trans_le (le_max_right _ _)), fun z b hz => ?_, ?_⟩
  · have h1 : topOr 0 (Finset.univ.erase i) (reported Finset.univ z b) = z i.rev := by
      refine le_antisymm (topOr_le_iff.2 ⟨hz, fun k hk => ?_⟩) ?_
      · rw [erase_two, Finset.mem_singleton] at hk
        rw [hk]; simp [reported]
      · have := le_topOr_of_mem (r := 0) (x := reported Finset.univ z b)
          (Finset.mem_erase.2 ⟨hrev, Finset.mem_univ i.rev⟩)
        simpa [reported] using this
    rw [paktFee, h1, Finset.sdiff_self, topOr_empty, sub_zero]
  · have h := (claim_11_p_fairShare (C := (Finset.univ : Finset (Fin 2))) (r := 0)
      Finset.univ_nonempty le_rfl (D := fun _ => ValueDist.uniformDist 1 one_pos) fun _ =>
        ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)).2.1
    rwa [funext claim_11_q_example.1] at h

/-- With two bidders and uniform values the strategy of Proposition 11.3 is `β(x) = x/3`. -/
theorem knockoutBid_uniform {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    knockoutBid (ValueDist.uniformDist 1 one_pos) 2 0 x = 1 / 3 * x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, knockoutBid_of_nonpos _ (by norm_num) 0 le_rfl, mul_zero]
  have h1 := knockoutBid_mul (ValueDist.uniformDist 1 one_pos) (N := 2) (by norm_num) 0 hx.1
  have h2 : ∫ y in (0 : ℝ)..x, max (y - 0) 0 * highestPDF (ValueDist.uniformDist 1 one_pos) 2 y =
      ∫ y in (0 : ℝ)..x, 2 * y ^ 2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le hx.1 fun y hy => ?_
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
    simp only [highestPDF, ValueDist.uniformDist_f one_pos hy',
      ValueDist.uniformDist_F one_pos (Set.Ioo_subset_Icc_self hy'), sub_zero, max_eq_left hy.1.le]
    norm_num
    ring
  rw [h2, intervalIntegral.integral_const_mul, integral_pow,
    ValueDist.uniformDist_F one_pos hx] at h1
  have hx2 : 0 < x ^ 2 := by positivity
  refine mul_left_cancel₀ hx2.ne' ?_
  norm_num at h1
  linarith

/-- **Problem 11.3** (Krishna, p. 168), with the first-price knockout of §11.2: bidding a third of
the value is a symmetric equilibrium, against all real bids. -/
theorem problem_11_3_first_price :
    (firstPricePakt (Fin 2)).IsSymmetricEq (ValueDist.uniformDist 1 one_pos)
      fun x => 1 / 3 * x := by
  have hD : Integrable (fun x => x) (ValueDist.uniformDist 1 one_pos).law :=
    ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)
  have h := proposition_11_3 (ι := Fin 2) hD
  have h1 : (fun x => 1 / (Fintype.card (Fin 2) : ℝ) * ∫ y, y ∂(ProbabilityTheory.cond
      (orderStatLaw (ValueDist.uniformDist 1 one_pos).law (Fintype.card (Fin 2)) 1)
        (Set.Iio x))) = knockoutBid (ValueDist.uniformDist 1 one_pos) 2 0 :=
    funext fun x => (knockoutBid_zero _ (by norm_num) x).symm
  rw [h1] at h
  refine h.congr firstPricePakt_isMeasurable
    (aemeasurable_of_monotoneOn (knockoutBid_monotoneOn _ (by norm_num) le_rfl)) fun x hx => ?_
  exact knockoutBid_uniform (uniformPair_mem (i := 0).1 hx)

end Krishna.BiddingRings
