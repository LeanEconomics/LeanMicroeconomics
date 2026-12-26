/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import KrishnaMultiunitPrivate.TwoBidderUniform

/-!
# Symmetric equilibria of the discriminatory auction with two units and two bidders

Krishna, *Auction Theory*, §13.5 (pp. 196-197).

* `twoBidder_upper`, `twoBidder_lower`: bounds for the expected payoff that hold also if the bids
  have mass points. `symmetric_optimal`: the equilibrium bids maximize
  `H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)`, where `H_1` and `H_2` are the distribution
  functions of the bids for the first and for the second unit.
* `symmetric_bid_le`: a bid above the value never wins.
* `equation_13_6`: the highest bids for the first and for the second unit are the same.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure X}
  [IsProbabilityMeasure μ] {val β : X → BidVec 2}

/-- The distribution function of the bid for unit `k` in the symmetric strategy `β`: `H_1` for `k =
0` and `H_2` for `k = 1`. -/
noncomputable def bidCDF (μ : Measure X) (β : X → BidVec 2) (k : Fin 2) (z : ℝ) : ℝ :=
  μ.real {y | (β y).1 k ≤ z}

omit [MeasurableSingletonClass X] in
theorem bidCDF_mem (k : Fin 2) (z : ℝ) : 0 ≤ bidCDF μ β k z ∧ bidCDF μ β k z ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

omit [MeasurableSingletonClass X] in
theorem bidCDF_mono (k : Fin 2) : Monotone (bidCDF μ β k) := fun _ _ h =>
  measureReal_mono fun _ hx => le_trans hx h

omit [MeasurableSingletonClass X] in
theorem measurable_bid_unit (hβ : Measurable β) (k : Fin 2) : Measurable fun y => (β y).1 k :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp hβ)

omit [MeasurableSingletonClass X] in
theorem twoBidder_integrable (hβ : Measurable β) (i : Fin 2) (v a : BidVec 2) :
    Integrable (fun y => (discriminatory (Fin 2) 2).payoff (bidsWith (fun _ => β y) i a) i
      (totalValue v.1)) μ := by
  have h1 : Measurable fun y : X => fun _ : Fin 2 => y := measurable_pi_iff.2 fun _ => measurable_id
  have h2 := (discriminatory_isMeasurable (ι := Fin 2) (K := 2)).payoff i
    (measurable_bidsWith (X := fun _ => X) (β := fun _ => β) (fun _ => hβ) i a)
      (v := fun _ => totalValue v.1) fun n => measurable_const
  have h3 := h2.comp h1
  refine Integrable.of_bound h3.aestronglyMeasurable (∑ k, (v.1 k + a.1 k))
    (Filter.Eventually.of_forall fun y => ?_)
  change |(discriminatory (Fin 2) 2).payoff (bidsWith (fun _ => β y) i a) i (totalValue v.1)| ≤ _
  rw [discriminatory_payoff_eq, bidsWith_self]
  refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)
  have h1 := v.2.2 k
  have h2 := a.2.2 k
  split_ifs
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [abs_zero]; linarith

/-- An upper bound for the payoff, with every tie resolved in favour of the bidder. -/
theorem twoBidder_upper (hval : Measurable val) (hβ : Measurable β) (i : Fin 2) (t : X)
    (a : BidVec 2) :
    ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => val).interim (fun _ => β) i t a ≤
      (μ.real {y | (β y).1 1 < a.1 0} * ((val t).1 0 - a.1 0) +
        μ.real {y | (β y).1 1 = a.1 0} * max ((val t).1 0 - a.1 0) 0) +
      (μ.real {y | (β y).1 0 < a.1 1} * ((val t).1 1 - a.1 1) +
        μ.real {y | (β y).1 0 = a.1 1} * max ((val t).1 1 - a.1 1) 0) := by
  have hm := measurable_bid_unit hβ
  have g := fun k => integral_bidGain (P := μ) (hm (Fin.rev k)) ((val t).1 k) (a.1 k)
  have u := fun k => integral_unitTie (P := μ) (hm (Fin.rev k)) ((val t).1 k) (a.1 k)
  have hs : ∀ k : Fin 2, Integrable (fun y => bidGain ((val t).1 k) (a.1 k)
      ((β y).1 (Fin.rev k)) + unitTie ((val t).1 k) (a.1 k) ((β y).1 (Fin.rev k))) μ :=
    fun k => (g k).1.add (u k).1
  have h1 : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => val).interim (fun _ => β) i t a ≤ ∫ y, ∑ k : Fin 2,
        (bidGain ((val t).1 k) (a.1 k) ((β y).1 (Fin.rev k)) +
          unitTie ((val t).1 k) (a.1 k) ((β y).1 (Fin.rev k))) ∂μ := by
    rw [twoBidder_interim discriminatory_isMeasurable μ hval hβ]
    refine integral_mono (twoBidder_integrable hβ i _ a)
      (integrable_finsetSum _ fun k _ => hs k) fun y => ?_
    have h2 := discriminatory_payoff_le_units (bidsWith_antitone (fun _ => β y) i a) i (val t).1
    simp only [two_competing, bidsWith_self] at h2
    exact h2
  refine h1.trans_eq ?_
  rw [integral_finsetSum _ fun k _ => hs k, Fin.sum_univ_two]
  have h3 := fun k => integral_add (g k).1 (u k).1
  exact congrArg₂ (· + ·) ((h3 0).trans (congrArg₂ (· + ·) (g 0).2 (u 0).2))
    ((h3 1).trans (congrArg₂ (· + ·) (g 1).2 (u 1).2))

/-- A lower bound for the payoff, if no bid that ties with positive probability exceeds the value of
its unit. -/
theorem twoBidder_lower (hval : Measurable val) (hβ : Measurable β) (i : Fin 2) (t : X)
    (a : BidVec 2) (h0 : a.1 0 ≤ (val t).1 0 ∨ ∀ᵐ y ∂μ, (β y).1 1 ≠ a.1 0)
    (h1 : a.1 1 ≤ (val t).1 1 ∨ ∀ᵐ y ∂μ, (β y).1 0 ≠ a.1 1) :
    μ.real {y | (β y).1 1 < a.1 0} * ((val t).1 0 - a.1 0) +
        μ.real {y | (β y).1 0 < a.1 1} * ((val t).1 1 - a.1 1) ≤
      ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
        fun _ => val).interim (fun _ => β) i t a := by
  have hm := measurable_bid_unit hβ
  have g := fun k => integral_bidGain (P := μ) (hm (Fin.rev k)) ((val t).1 k) (a.1 k)
  have h2 : ∫ y, ∑ k : Fin 2, bidGain ((val t).1 k) (a.1 k) ((β y).1 (Fin.rev k)) ∂μ ≤
      ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
        fun _ => val).interim (fun _ => β) i t a := by
    rw [twoBidder_interim discriminatory_isMeasurable μ hval hβ]
    refine integral_mono_ae (integrable_finsetSum _ fun k _ => (g k).1)
      (twoBidder_integrable hβ i _ a) ?_
    have h0' : ∀ᵐ y ∂μ, (β y).1 1 = a.1 0 → a.1 0 ≤ (val t).1 0 := by
      rcases h0 with h | h
      · exact Filter.Eventually.of_forall fun _ _ => h
      · exact h.mono fun y hy hy' => absurd hy' hy
    have h1' : ∀ᵐ y ∂μ, (β y).1 0 = a.1 1 → a.1 1 ≤ (val t).1 1 := by
      rcases h1 with h | h
      · exact Filter.Eventually.of_forall fun _ _ => h
      · exact h.mono fun y hy hy' => absurd hy' hy
    filter_upwards [h0', h1'] with y hy0 hy1
    have h3 := le_discriminatory_payoff_units (bidsWith_antitone (fun _ => β y) i a) i
      (x := (val t).1) (by
        simp only [two_competing, bidsWith_self]
        exact Fin.forall_fin_two.2 ⟨hy0, hy1⟩)
    simp only [two_competing, bidsWith_self] at h3
    exact h3
  refine le_of_eq_of_le ?_ h2
  rw [integral_finsetSum _ fun k _ => (g k).1, Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) (g 0).2 (g 1).2).symm

/-! ### Optimality of the equilibrium bids -/

omit [MeasurableSingletonClass X] in
/-- Raising a bid `b ≤ x` slightly, but not above the value `x`, secures almost the payoff that
results if all ties at `b` are won. -/
theorem near_bid (k : Fin 2) {x b ε : ℝ} (hε : 0 < ε) :
    bidCDF μ β k b * (x - b) - ε ≤
      μ.real {y | (β y).1 k < min (b + ε) x} * (x - min (b + ε) x) := by
  have h1 := bidCDF_mem (μ := μ) (β := β) k b
  rcases le_or_gt (b + ε) x with h | h
  · rw [min_eq_left h]
    have h2 : bidCDF μ β k b ≤ μ.real {y | (β y).1 k < b + ε} :=
      measureReal_mono fun y (hy : (β y).1 k ≤ b) => hy.trans_lt (lt_add_of_pos_right b hε)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x - (b + ε))
    nlinarith
  · rw [min_eq_right h.le, sub_self, mul_zero]
    rcases le_or_gt x b with h2 | h2
    · nlinarith
    · nlinarith

omit [MeasurableSingletonClass X] in
/-- The upper bound for the contribution of one unit in terms of the distribution function: a bid
above the value is not better than the value itself. -/
theorem upper_unit (hβ : Measurable β) (k : Fin 2) (x b : ℝ) :
    μ.real {y | (β y).1 k < b} * (x - b) + μ.real {y | (β y).1 k = b} * max (x - b) 0 ≤
      bidCDF μ β k (min b x) * (x - min b x) ∧
    (x < b → μ.real {y | (β y).1 k < b} * (x - b) + μ.real {y | (β y).1 k = b} * max (x - b) 0 =
      μ.real {y | (β y).1 k < b} * (x - b)) := by
  have hm := measurable_bid_unit hβ k
  have h1 : bidCDF μ β k b = μ.real {y | (β y).1 k < b} + μ.real {y | (β y).1 k = b} := by
    have hd : Disjoint {y | (β y).1 k < b} {y | (β y).1 k = b} :=
      Set.disjoint_left.2 fun y (h : (β y).1 k < b) (h' : (β y).1 k = b) => h.ne h'
    have he : MeasurableSet {y | (β y).1 k = b} := hm (measurableSet_singleton b)
    rw [← measureReal_union hd he]
    refine congrArg _ (Set.ext fun y => ?_)
    exact le_iff_lt_or_eq (a := (β y).1 k)
  constructor
  · rcases le_or_gt b x with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), h1]
      linarith
    · rw [min_eq_right h.le, max_eq_right (by linarith), sub_self, mul_zero, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (by linarith)
  · intro h
    rw [max_eq_right (by linarith), mul_zero, add_zero]

variable (hval : Measurable val) (hβ : Measurable β)
  (heq : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
    fun _ => val).IsBNE fun _ => β)

include hval hβ heq

/-- The equilibrium payoff is at least what bids `b₂ ≤ b₁` give if all ties are won. -/
theorem symmetric_payoff_ge (i : Fin 2) (t : X) {b₁ b₂ : ℝ} (h12 : b₂ ≤ b₁) (h2 : 0 ≤ b₂) :
    bidCDF μ β 1 b₁ * ((val t).1 0 - b₁) + bidCDF μ β 0 b₂ * ((val t).1 1 - b₂) ≤
      ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
        fun _ => val).interim (fun _ => β) i t (β t) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hx : (val t).1 1 ≤ (val t).1 0 := (val t).2.1 (Fin.zero_le 1)
  have hx0 := (val t).2.2 1
  have h3 := near_bid (μ := μ) (β := β) 1 (x := (val t).1 0) (b := b₁) (half_pos hε)
  have h4 := near_bid (μ := μ) (β := β) 0 (x := (val t).1 1) (b := b₂) (half_pos hε)
  set a := pairBid (min (b₁ + ε / 2) ((val t).1 0)) (min (b₂ + ε / 2) ((val t).1 1))
    (min_le_min (by linarith) hx) (le_min (by linarith) hx0) with ha
  have h5 := twoBidder_lower (μ := μ) hval hβ i t a (Or.inl (min_le_right _ _))
    (Or.inl (min_le_right _ _))
  have h6 := heq i t a
  change μ.real {y | (β y).1 1 < min (b₁ + ε / 2) ((val t).1 0)} *
    ((val t).1 0 - min (b₁ + ε / 2) ((val t).1 0)) +
      μ.real {y | (β y).1 0 < min (b₂ + ε / 2) ((val t).1 1)} *
        ((val t).1 1 - min (b₂ + ε / 2) ((val t).1 1)) ≤ _ at h5
  linarith

/-- A bid above the value of the unit never wins (except possibly at a tie). -/
theorem symmetric_bid_le (t : X) :
    ((val t).1 0 < (β t).1 0 → μ.real {y | (β y).1 1 < (β t).1 0} = 0) ∧
      ((val t).1 1 < (β t).1 1 → μ.real {y | (β y).1 0 < (β t).1 1} = 0) := by
  have hu := twoBidder_upper (μ := μ) hval hβ 0 t (β t)
  have u0 := upper_unit (μ := μ) hβ 1 ((val t).1 0) ((β t).1 0)
  have u1 := upper_unit (μ := μ) hβ 0 ((val t).1 1) ((β t).1 1)
  have hl := symmetric_payoff_ge hval hβ heq 0 t (b₁ := min ((β t).1 0) ((val t).1 0))
    (b₂ := min ((β t).1 1) ((val t).1 1))
    (min_le_min ((β t).2.1 (Fin.zero_le 1)) ((val t).2.1 (Fin.zero_le 1)))
    (le_min ((β t).2.2 1) ((val t).2.2 1))
  constructor
  · intro h
    have h1 := u0.2 h
    rw [min_eq_right h.le, sub_self, mul_zero] at hl
    have h2 : 0 ≤ μ.real {y | (β y).1 1 < (β t).1 0} * ((val t).1 0 - (β t).1 0) := by
      linarith [u1.1]
    nlinarith [measureReal_nonneg (μ := μ) (s := {y | (β y).1 1 < (β t).1 0})]
  · intro h
    have h1 := u1.2 h
    rw [min_eq_right (a := (β t).1 1) h.le, sub_self, mul_zero] at hl
    have h2 : 0 ≤ μ.real {y | (β y).1 0 < (β t).1 1} * ((val t).1 1 - (β t).1 1) := by
      linarith [u0.1]
    nlinarith [measureReal_nonneg (μ := μ) (s := {y | (β y).1 0 < (β t).1 1})]

/-- If the equilibrium bids do not exceed the values, they maximize
`H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)` subject to `b_1 ≥ b_2`. No assumption about mass
points is needed. -/
theorem symmetric_optimal {t : X} (hle : ∀ k, (β t).1 k ≤ (val t).1 k) {b₁ b₂ : ℝ} (h12 : b₂ ≤ b₁)
    (h2 : 0 ≤ b₂) :
    bidCDF μ β 1 b₁ * ((val t).1 0 - b₁) + bidCDF μ β 0 b₂ * ((val t).1 1 - b₂) ≤
      bidCDF μ β 1 ((β t).1 0) * ((val t).1 0 - (β t).1 0) +
        bidCDF μ β 0 ((β t).1 1) * ((val t).1 1 - (β t).1 1) := by
  have hu := twoBidder_upper (μ := μ) hval hβ 0 t (β t)
  have u0 := (upper_unit (μ := μ) hβ 1 ((val t).1 0) ((β t).1 0)).1
  have u1 := (upper_unit (μ := μ) hβ 0 ((val t).1 1) ((β t).1 1)).1
  rw [min_eq_left (hle 0)] at u0
  rw [min_eq_left (hle 1)] at u1
  have hl := symmetric_payoff_ge hval hβ heq 0 t h12 h2
  linarith

/-! ### The highest bids -/

/-- **p. 196** (Krishna): "if the highest amount ever bid on the second unit is `b`, it makes no
sense for a bidder to bid more than `b` on the first unit". -/
theorem claim_13_highest_bid {B : ℝ} (hB : ∀ y, (β y).1 1 ≤ B) (t : X) : (β t).1 0 ≤ B := by
  refine not_lt.1 fun hlt => ?_
  have hB0 : 0 ≤ B := ((β t).2.2 1).trans (hB t)
  set a₀ := (B + (β t).1 0) / 2 with ha₀
  have h1 : B < a₀ := by linarith
  have h2 : a₀ < (β t).1 0 := by linarith
  have hone : ∀ z, B < z → μ.real {y | (β y).1 1 < z} = 1 := fun z hz => by
    rw [show {y | (β y).1 1 < z} = Set.univ from Set.eq_univ_of_forall fun y => (hB y).trans_lt hz,
      probReal_univ]
  have hzero : ∀ z, B < z → μ.real {y | (β y).1 1 = z} = 0 := fun z hz => by
    rw [show {y | (β y).1 1 = z} = ∅ from Set.eq_empty_of_forall_notMem fun y hy =>
      absurd (hB y) (not_le.2 (hz.trans_eq (show (β y).1 1 = z from hy).symm)), measureReal_empty]
  set ε := (a₀ - B) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hu := twoBidder_upper (μ := μ) hval hβ 0 t (β t)
  rw [hone _ hlt, hzero _ hlt] at hu
  have u1 := (upper_unit (μ := μ) hβ 0 ((val t).1 1) ((β t).1 1)).1
  have h3 := near_bid (μ := μ) (β := β) 0 (x := (val t).1 1)
    (b := min ((β t).1 1) ((val t).1 1)) hε0
  set a₁ := min (min ((β t).1 1) ((val t).1 1) + ε) ((val t).1 1) with ha₁
  have h4 : a₁ ≤ a₀ := by
    have h5 := min_le_left (min ((β t).1 1) ((val t).1 1) + ε) ((val t).1 1)
    have h6 := min_le_left ((β t).1 1) ((val t).1 1)
    have h7 := hB t
    linarith
  have h5 : 0 ≤ a₁ := le_min (add_nonneg (le_min ((β t).2.2 1) ((val t).2.2 1)) hε0.le)
    ((val t).2.2 1)
  have h6 := twoBidder_lower (μ := μ) hval hβ 0 t (pairBid a₀ a₁ h4 h5)
    (Or.inr (Filter.Eventually.of_forall fun y => ((hB y).trans_lt h1).ne))
      (Or.inl (min_le_right _ _))
  have h7 := heq 0 t (pairBid a₀ a₁ h4 h5)
  change μ.real {y | (β y).1 1 < a₀} * ((val t).1 0 - a₀) +
    μ.real {y | (β y).1 0 < a₁} * ((val t).1 1 - a₁) ≤ _ at h6
  rw [hone _ h1] at h6
  linarith

/-- **(13.6)** (Krishna, p. 196): in a symmetric equilibrium of the discriminatory auction with two
units and two bidders the highest bids for the first and for the second unit are the same. In
general these are suprema: `sup β_1 = sup β_2`. If `β_2` has a highest value, it is also the highest
value of `β_1`. The values are bounded; the bids may have mass points. -/
theorem equation_13_6 {ω : ℝ} (hω : ∀ t, (val t).1 0 ≤ ω) :
    BddAbove (Set.range fun t => (β t).1 0) ∧
      (⨆ t, (β t).1 0) = (⨆ t, (β t).1 1) ∧
        ∀ b, IsGreatest (Set.range fun t => (β t).1 1) b →
          IsGreatest (Set.range fun t => (β t).1 0) b := by
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hge : ∀ t, (β t).1 1 ≤ (β t).1 0 := fun t => (β t).2.1 (Fin.zero_le 1)
  -- the bids are bounded
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ {y | (β y).1 1 < n} := by
    by_contra h
    push Not at h
    have h1 : μ (⋃ n : ℕ, {y | (β y).1 1 < n}) = 0 :=
      measure_iUnion_null fun n => nonpos_iff_eq_zero.1 (h n)
    have h2 : (⋃ n : ℕ, {y | (β y).1 1 < n}) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun y => exists_nat_gt ((β y).1 1)
    rw [h2] at h1
    exact one_ne_zero (measure_univ.symm.trans h1)
  have hbdd : ∀ t, (β t).1 0 ≤ max ω n := fun t => by
    by_contra h
    rw [not_le, max_lt_iff] at h
    have h1 := (symmetric_bid_le hval hβ heq t).1 ((hω t).trans_lt h.1)
    rw [measureReal_eq_zero_iff] at h1
    exact hn.ne' (measure_mono_null (fun y (hy : (β y).1 1 < n) => hy.trans h.2) h1)
  have hB0 : BddAbove (Set.range fun t => (β t).1 0) := ⟨max ω n, by
    rintro _ ⟨t, rfl⟩; exact hbdd t⟩
  have hB1 : BddAbove (Set.range fun t => (β t).1 1) := ⟨max ω n, by
    rintro _ ⟨t, rfl⟩; exact (hge t).trans (hbdd t)⟩
  refine ⟨hB0, le_antisymm (ciSup_le fun t => claim_13_highest_bid hval hβ heq
    (fun y => le_ciSup hB1 y) t) (ciSup_mono hB0 hge), ?_⟩
  rintro b ⟨⟨t, rfl⟩, ht⟩
  have h1 : ∀ s, (β s).1 0 ≤ (β t).1 1 := claim_13_highest_bid hval hβ heq fun y =>
    ht (Set.mem_range_self y)
  refine ⟨⟨t, le_antisymm (h1 t) (hge t)⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact h1 s

end Krishna.MultiunitPrivate
