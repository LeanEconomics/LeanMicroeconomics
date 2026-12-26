/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.TwoBidders

/-!
# The Vickrey auction with three bidders

Krishna, *Auction Theory*, Chapter 18, Chapter Notes, p. 265: the efficiency of the Vickrey auction
with two bidders (Proposition 18.2) "does not hold once there are three or more bidders with
multiunit demand". The book gives no example. Here there are two units and three bidders, and all
marginal values are positive multiples of the signals:

* bidder 1: `x_1 + x_2 / 4` for the first unit and half of it for the second one;
* bidders 2 and 3: `x_2` and `x_3` for the first unit and half of it for the second one.

The multiunit single crossing condition holds, with strict inequalities at all signals and for all
units. `claim_18_vickrey_three_bidders`: no strategies, whether in equilibrium or not, make the
allocation of the Vickrey auction efficient at all signals. In fact two signal profiles are enough.
The signal of bidder 2 determines which of the bidders 1 and 3 should get a unit, but neither of
their bids can depend on it.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-- The factor of unit `k`: `1` for the first unit and `1/2` for the second one. -/
noncomputable def unitFactor (k : Fin 2) : ℝ := if k = 0 then 1 else 1 / 2

/-- The weight of the signal of `j` in the value of bidder `i`. -/
noncomputable def threeWeight (i j : Fin 3) : ℝ :=
  if j = i then 1 else if i = 0 ∧ j = 1 then 1 / 4 else 0

theorem unitFactor_pos (k : Fin 2) : 1 / 2 ≤ unitFactor k := by
  unfold unitFactor; split_ifs <;> norm_num

theorem threeWeight_nonneg (i j : Fin 3) : 0 ≤ threeWeight i j := by
  unfold threeWeight; split_ifs <;> norm_num

/-- The marginal values of the three bidders: `x_1 + x_2 / 4`, `x_2` and `x_3` for the first unit,
and half of these values for the second unit. Signals lie in `[0, 1]`. -/
noncomputable def threeBidderValues : MultiunitValuations (Fin 3) 2 where
  ω _ := 1
  ω_pos _ := one_pos
  v i k x := ∑ j, unitFactor k * threeWeight i j * x j
  dv i k j _ := unitFactor k * threeWeight i j
  hasFDeriv i k x _ := by
    have h : HasFDerivAt (fun x : Fin 3 → ℝ => ∑ j, unitFactor k * threeWeight i j * x j)
        (∑ j, (unitFactor k * threeWeight i j) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 => ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul _
    exact h.hasFDerivWithinAt
  dv_cont _ _ _ := continuousOn_const
  v_zero_nonneg i k := by simp
  decreasing i x hx k l hkl := Finset.sum_le_sum fun j _ => by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (threeWeight_nonneg i j))
      (hx.1 j)
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rw [show unitFactor 0 = 1 from rfl]
      unfold unitFactor
      split_ifs <;> norm_num
    · rw [show l = 1 by omega]
  dv_nonneg i k j x _ :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (unitFactor_pos k)) (threeWeight_nonneg i j)
  dv_own_pos i k x _ := by
    have := unitFactor_pos k
    simp only [threeWeight, ↓reduceIte, mul_one]
    linarith

/-- The multiunit single crossing condition holds: the effect of a signal on any marginal value of
the bidder himself is at least `1/2`, and on those of the others at most `1/4`. The marginal values
vanish at the zero signals. -/
theorem threeBidderValues_singleCrossing :
    threeBidderValues.SingleCrossing ∧ ∀ i k, threeBidderValues.v i k 0 = 0 := by
  constructor
  · intro j i hij k l x _ _ _
    change unitFactor l * threeWeight i j < unitFactor k * threeWeight j j
    have h1 := unitFactor_pos k
    have h2 : unitFactor l ≤ 1 := by unfold unitFactor; split_ifs <;> norm_num
    have h3 : threeWeight i j ≤ 1 / 4 := by
      simp only [threeWeight, hij.symm, ↓reduceIte]
      split_ifs <;> norm_num
    have h4 : threeWeight j j = 1 := by simp [threeWeight]
    have h5 := mul_le_mul h2 h3 (threeWeight_nonneg i j) zero_le_one
    rw [h4]
    linarith
  · intro i k
    simp [threeBidderValues]

/-- The total values of the three bidders for an allocation of at most two units each. -/
theorem threeBidderValues_total (x : Fin 3 → ℝ) (i : Fin 3) (n : ℕ) :
    totalValue (threeBidderValues.marginals x i) n = (if 0 < n then 1 else 0) *
      (∑ j, threeWeight i j * x j) + (if 1 < n then 1 / 2 else 0) *
        ∑ j, threeWeight i j * x j := by
  have h : ∀ k, threeBidderValues.marginals x i k =
      unitFactor k * ∑ j, threeWeight i j * x j := fun k => by
    simp only [Finset.mul_sum, ← mul_assoc]
    rfl
  simp only [totalValue, h, Fin.sum_univ_two, unitFactor, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, ite_mul, zero_mul]

/-- In a set of winning bids, a winning bid can be replaced by a losing bid that is at least as
high. -/
theorem isWinning_swap {ι : Type*} [DecidableEq ι] {K : ℕ} {b : ι → Fin K → ℝ}
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {c d : ι × Fin K} (hc : c ∈ S) (hd : d ∉ S)
    (h : b c.1 c.2 ≤ b d.1 d.2) : IsWinning b (insert d (S.erase c)) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · rw [Finset.card_insert_of_notMem fun h => hd (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hc, hS.card]
  · rw [Finset.mem_insert, not_or, Finset.mem_erase, not_and'] at ht
    have ht' : b t.1 t.2 ≤ b c.1 c.2 := by
      by_cases htS : t ∈ S
      · rw [not_not.1 (ht.2 htS)]
      · exact hS.le c hc t htS
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ht'.trans h
    · by_cases htS : t ∈ S
      · rw [not_not.1 (ht.2 htS)]
        exact h.trans (hS.le s (Finset.mem_of_mem_erase hs) d hd)
      · exact hS.le s (Finset.mem_of_mem_erase hs) t htS

/-- At the signals `(1/2, 1, 7/10)` bidders 1 and 2 get one unit each in every efficient allocation,
and at the signals `(1/2, 3/4, 7/10)` bidders 2 and 3. -/
theorem threeBidder_efficient {t : ℝ} {q : Fin 3 → ℕ}
    (h : IsEfficientAlloc (threeBidderValues.marginals ![1 / 2, t, 7 / 10]) q) :
    (t = 1 → q 0 = 1 ∧ q 2 = 0) ∧ (t = 3 / 4 → q 0 = 0 ∧ q 2 = 1) := by
  have hW : ∀ r : Fin 3 → ℕ, allocWelfare (threeBidderValues.marginals ![1 / 2, t, 7 / 10]) r =
      ((if 0 < r 0 then 1 else 0) + if 1 < r 0 then 1 / 2 else 0) * (1 / 2 + t / 4) +
        ((if 0 < r 1 then 1 else 0) + if 1 < r 1 then 1 / 2 else 0) * t +
          ((if 0 < r 2 then 1 else 0) + if 1 < r 2 then 1 / 2 else 0) * (7 / 10) := by
    intro r
    simp only [allocWelfare, threeBidderValues_total, Fin.sum_univ_three, threeWeight]
    simp only [Fin.isValue, ↓reduceIte, true_and, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, false_and, Fin.reduceEq, and_false, zero_mul, one_mul,
      add_zero, zero_add]
    ring
  have hsum := h.sum_eq
  rw [Fin.sum_univ_three] at hsum
  have h1 := h.opt ![1, 1, 0] (by simp [Fin.sum_univ_three])
  have h2 := h.opt ![0, 1, 1] (by simp [Fin.sum_univ_three])
  rw [hW, hW] at h1 h2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_lt_one,
    lt_self_iff_false, ↓reduceIte, not_lt_zero, add_zero, one_mul, zero_mul, zero_add] at h1 h2
  have h0 : q 0 ≤ 2 := by omega
  have h0' : q 1 ≤ 2 := by omega
  have h0'' : q 2 = 2 - q 0 - q 1 := by omega
  rw [h0''] at h1 h2 hsum ⊢
  generalize q 0 = a at *
  generalize q 1 = b at *
  constructor
  · rintro rfl
    interval_cases a <;> interval_cases b <;>
      first | omega | (exfalso; norm_num at h1)
  · rintro rfl
    interval_cases a <;> interval_cases b <;>
      first | omega | (exfalso; norm_num at h1; done) | (exfalso; norm_num at h2)

/-- **Chapter Notes, p. 265** (Krishna): the result of Proposition 18.2 "does not hold once there
are three or more bidders with multiunit demand". With the values `threeBidderValues`, which satisfy
the multiunit single crossing condition, there are no strategies `β`, functions of the own signals,
such that the Vickrey auction always allocates efficiently: with any bids, at one of two signal
profiles there is a set of winning bids for which the allocation is not efficient. So there is no
efficient ex post equilibrium, and the same holds for every other auction in which the highest bids
win. -/
theorem claim_18_vickrey_three_bidders (β : Fin 3 → ℝ → Fin 2 → ℝ) :
    ∃ x ∈ threeBidderValues.box, ∃ S, IsWinning (fun j => β j (x j)) S ∧
      ¬ IsEfficientAlloc (threeBidderValues.marginals x) (units S) := by
  by_contra hcon
  push Not at hcon
  have hbox : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ![1 / 2, t, 7 / 10] ∈ threeBidderValues.box := by
    intro t h0 h1
    constructor <;> intro j <;> fin_cases j
    · change (0 : ℝ) ≤ 1 / 2; norm_num
    · exact h0
    · change (0 : ℝ) ≤ 7 / 10; norm_num
    · change (1 / 2 : ℝ) ≤ 1; norm_num
    · exact h1
    · change (7 / 10 : ℝ) ≤ 1; norm_num
  have hpos : ∀ (S : Finset (Fin 3 × Fin 2)) i, units S i = 1 → ∃ k, (i, k) ∈ S := by
    intro S i h
    obtain ⟨⟨j, k⟩, hc⟩ := Finset.card_pos.1 (h.symm ▸ one_pos : 0 < units S i)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    simp only at h2
    exact ⟨k, h2 ▸ h1⟩
  have hzero : ∀ (S : Finset (Fin 3 × Fin 2)) i, units S i = 0 → ∀ k, (i, k) ∉ S := by
    intro S i h k hk
    have := Finset.card_eq_zero.1 h
    exact Finset.notMem_empty (i, k) (this ▸ Finset.mem_filter.2 ⟨hk, rfl⟩)
  -- signals at which bidder 1 has to win a unit, and bidder 3 no unit
  have hx := hbox 1 zero_le_one le_rfl
  obtain ⟨S, hS⟩ := exists_isWinning fun j => β j ((![1 / 2, 1, 7 / 10] : Fin 3 → ℝ) j)
  have he := (threeBidder_efficient (hcon _ hx S hS)).1 rfl
  obtain ⟨k, hk⟩ := hpos S 0 he.1
  -- signals at which bidder 3 has to win a unit, and bidder 1 no unit
  have hx' := hbox (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := exists_isWinning fun j => β j ((![1 / 2, 3 / 4, 7 / 10] : Fin 3 → ℝ) j)
  have he' := (threeBidder_efficient (hcon _ hx' T hT)).2 rfl
  obtain ⟨l, hl⟩ := hpos T 2 he'.2
  have h1 : β 0 (1 / 2) k ≤ β 2 (7 / 10) l := hT.le _ hl _ (hzero T 0 he'.1 k)
  -- so at the first signals bidder 3 can win too
  have hU := isWinning_swap hS hk (hzero S 2 he.2 l) h1
  have he'' := (threeBidder_efficient (hcon _ hx _ hU)).1 rfl
  exact hzero _ 2 he''.2 l (Finset.mem_insert_self _ _)

end Krishna.MultipleInterdependent
