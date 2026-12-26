/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.PayoffEquivalence
import KrishnaMultiunitRevenue.SecondUnitModel
import KrishnaMultiunitPrivate.UnshadedBids

/-!
# Auctions of three units in which each of two bidders submits two bids

Krishna, *Auction Theory*, §14.2 (pp. 206-210). Each of the two bidders wants two units, and submits
two bids `b_1 ≥ b_2`. Three units are sold, so of the four bids only the lowest one loses, and each
bidder is sure to win at least one unit.

* `extraUnit s c`: the probability of winning a second unit with the second bid `s` against the
  rival's second bid `c`. Ties are broken by a fair coin.
* `twoBidForm p`: the auction form with the payment `p a c`, where `a` are the own bids and `c` is
  the rival's second bid; `vickreyPay`, `uniformPay`, `discriminatoryPay`: the three auctions.
* `twoBid_interim`: expected payoffs; `twoBid_isBNE`: a condition for equilibrium;
  `twoBid_allocProb`, `twoBid_expPay`, `twoBid_revenue`: the allocation probabilities, expected
  payments and the expected revenue.
* `twoBid_interim_at`, `exists_cutoff`: with rival bids that are increasing in `x_2`, every second
  bid wins against the values below some `z`.
* `twoBid_equivalence`: revenue equivalence in this environment, from the general result: if in two
  symmetric equilibria the second bids are strictly increasing in `x_2`, the expected payments are
  the same up to a constant.
* `twoBid_eq_format`: with positive first bids and different second bids, the outcomes are those of
  the auctions of Chapter 12 for three units, with the bid vectors `(b_1, b_2, 0)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- The probability of winning the second unit with the second bid `s` if the second bid of the
rival is `c`: the lowest of the four bids loses, and ties are broken by a fair coin. -/
noncomputable def extraUnit (s c : ℝ) : ℝ := if c < s then 1 else if c = s then 1 / 2 else 0

theorem extraUnit_mem (s c : ℝ) : 0 ≤ extraUnit s c ∧ extraUnit s c ≤ 1 := by
  unfold extraUnit
  split_ifs <;> norm_num

theorem extraUnit_add (s c : ℝ) : extraUnit s c + extraUnit c s = 1 := by
  unfold extraUnit
  rcases lt_trichotomy c s with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · subst h
    norm_num
  · simp [h, h.ne', not_lt.2 h.le]

theorem extraUnit_of_ne {s c : ℝ} (h : c ≠ s) : extraUnit s c = if c < s then 1 else 0 := by
  simp [extraUnit, h]

theorem measurable_extraUnit (s : ℝ) : Measurable (extraUnit s) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_singleton s) measurable_const measurable_const)

/-- The allocation in which bidder `i` gets two units and the other bidder one unit. -/
def extraAlloc (i : Fin 2) : Fin 2 → Fin (3 + 1) := fun j => if j = i then 2 else 1

/-- The auction form with two bids per bidder. A bidder with the bids `a` pays `p a c` if the second
bid of his rival is `c`. -/
noncomputable def twoBidForm (p : BidVec 2 → ℝ → ℝ) : AuctionForm (Fin 2) 3 fun _ => BidVec 2 where
  lottery b n := ∑ i, if n = extraAlloc i then extraUnit ((b i).1 1) ((b (i + 1)).1 1) else 0
  pay b i := p (b i) ((b (i + 1)).1 1)
  nonneg b n := Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [(extraUnit_mem _ _).1, le_rfl]
  sum_one b := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_two]
    exact extraUnit_add _ _
  feasible b n h := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : n = extraAlloc i := by
      by_contra h2
      exact hi (ite_eq_right h2)
    rw [h1]
    exact (by decide : ∀ i, ∑ j, (extraAlloc i j : ℕ) ≤ 3) i

/-- Payments that exist and are bounded, whatever the bid of the rival. -/
structure IsPricing (p : BidVec 2 → ℝ → ℝ) : Prop where
  meas : ∀ a, Measurable (p a)
  bound : ∀ a c, 0 ≤ c → 0 ≤ p a c ∧ p a c ≤ 2 * a.1 0

/-- **p. 207** (Krishna), the Vickrey auction: the first unit is free, since the third-highest
competing bid is `0`; the price of a second unit is the second bid of the rival. -/
noncomputable def vickreyPay (a : BidVec 2) (c : ℝ) : ℝ := extraUnit (a.1 1) c * c

/-- **p. 208** (Krishna), the uniform-price auction: the price of every unit is the lowest of the
four bids, which is the highest losing bid. -/
noncomputable def uniformPay (a : BidVec 2) (c : ℝ) : ℝ := (1 + extraUnit (a.1 1) c) * min (a.1 1) c

/-- **p. 210** (Krishna), the discriminatory auction: a bidder pays his own winning bids. -/
noncomputable def discriminatoryPay (a : BidVec 2) (c : ℝ) : ℝ :=
  a.1 0 + extraUnit (a.1 1) c * a.1 1

theorem isPricing_vickrey : IsPricing vickreyPay := by
  refine ⟨fun a => (measurable_extraUnit _).mul measurable_id, fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  unfold vickreyPay extraUnit
  split_ifs <;> constructor <;> linarith

theorem isPricing_uniform : IsPricing uniformPay := by
  refine ⟨fun a => ((measurable_extraUnit _).const_add 1).mul (measurable_const.min measurable_id),
    fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have h3 := extraUnit_mem (a.1 1) c
  have h4 : 0 ≤ min (a.1 1) c := le_min h1 hc
  have h5 : min (a.1 1) c ≤ a.1 0 := (min_le_left _ _).trans h2
  constructor
  · exact mul_nonneg (by linarith) h4
  · exact mul_le_mul (by linarith) h5 h4 (by norm_num)

theorem isPricing_discriminatory : IsPricing discriminatoryPay := by
  refine ⟨fun a => ((measurable_extraUnit _).mul_const _).const_add _, fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have h3 := extraUnit_mem (a.1 1) c
  unfold discriminatoryPay
  constructor
  · exact add_nonneg (a.2.2 0) (mul_nonneg h3.1 h1)
  · nlinarith

/-! ### Allocation and payoffs -/

variable {p : BidVec 2 → ℝ → ℝ}

/-- **p. 206** (Krishna): every bidder is sure to win the first unit; the second one is won with the
probability `extraUnit`, and nobody wins three units. -/
theorem twoBid_winProb (b : Fin 2 → BidVec 2) (i : Fin 2) : (twoBidForm p).winProb b i =
    ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0] := by
  have h1 : ∀ k : Fin 3, (twoBidForm p).winProb b i k =
      ∑ j : Fin 2, if (k : ℕ) < extraAlloc j i then
        extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0 := fun k => by
    change ∑ n : Fin 2 → Fin (3 + 1), (if (k : ℕ) < n i then ∑ j, (if n = extraAlloc j then
      extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0) = _
    have h2 : ∀ n : Fin 2 → Fin (3 + 1), (if (k : ℕ) < n i then ∑ j, (if n = extraAlloc j then
        extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0) =
          ∑ j, if n = extraAlloc j then (if (k : ℕ) < n i then
            extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0 := fun n => by
      by_cases h : (k : ℕ) < n i <;> simp [h]
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 := extraUnit_add ((b 0).1 1) ((b 1).1 1)
  funext k
  rw [h1, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp only [extraAlloc, Fin.isValue] <;> norm_num [h2]

theorem twoBid_payoff (b : Fin 2 → BidVec 2) (i : Fin 2) {ω : ℝ} (t : valueSet ω 2) :
    (twoBidForm p).payoff b i (threeValue t).1 =
      t.1 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * t.1 1 - p (b i) ((b (i + 1)).1 1) := by
  rw [AuctionForm.payoff_eq, twoBid_winProb]
  change _ - p (b i) ((b (i + 1)).1 1) = _
  simp [threeValue, dotProduct, Fin.sum_univ_three]

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
  {β : valueSet ω 2 → BidVec 2}

/-- The auction as a game: the signals are the value vectors, independent draws from `μ`. -/
noncomputable abbrev twoBidGame (p : BidVec 2 → ℝ → ℝ) (μ : Measure (valueSet ω 2))
    [IsProbabilityMeasure μ] : IncompleteGame (fun _ : Fin 2 => BidVec 2) fun _ => valueSet ω 2 :=
  (twoBidForm p).game (SignalStructure.indep fun _ => μ) fun _ => threeValue

/-- The expectation of a function of the second bid of the rival, over the signals of both
bidders. -/
theorem twoBid_integral (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x, g ((Function.update (playAt (fun _ : Fin 2 => β) x) i a (i + 1)).1 1)
      ∂(Measure.pi fun _ : Fin 2 => μ) = ∫ y, g ((β y).1 1) ∂μ := by
  have hi : i + 1 ≠ i := by revert i; decide
  have h1 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
  have h2 : Measurable fun y => g ((β y).1 1) :=
    hg.comp ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp hβ))
  have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => μ) h1.measurable.aemeasurable
    (f := fun y => g ((β y).1 1)) h2.aestronglyMeasurable
  rw [h1.map_eq] at h3
  simp only [Function.update_of_ne hi]
  exact h3.symm

theorem measurable_rivalSecond (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    Measurable fun x : Fin 2 → valueSet ω 2 =>
      (Function.update (playAt (fun _ : Fin 2 => β) x) i a (i + 1)).1 1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  simp only [Function.update_of_ne hi]
  exact (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
    (hβ.comp (measurable_pi_apply (i + 1))))

/-- The expected payoff from the bids `a` for a bidder with the values `(x_1, x_2)`. -/
theorem twoBid_interim (hp : IsPricing p) (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 2) : (twoBidGame p μ).interim (fun _ => β) i t a =
      ∫ y, (t.1 0 + extraUnit (a.1 1) ((β y).1 1) * t.1 1 - p a ((β y).1 1)) ∂μ := by
  have hm : Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm p).payoff
      (Function.update (playAt (fun _ : Fin 2 => β) x) i a) i (threeValue (x i)).1 := by
    simp only [twoBid_payoff, Function.update_self]
    have h1 := measurable_rivalSecond hβ i a
    exact ((measurable_firstValue.comp (measurable_pi_apply i)).add
      (((measurable_extraUnit _).comp h1).mul
        (measurable_secondValue.comp (measurable_pi_apply i)))).sub ((hp.meas a).comp h1)
  refine (IncompleteGame.interim_indep (fun _ : Fin 2 => μ)
    (fun i b x => (twoBidForm p).payoff b i (threeValue (x i)).1) (fun _ => β) i t a hm).trans ?_
  simp only [twoBid_payoff, Function.update_self]
  have hg : Measurable fun c => t.1 0 + extraUnit (a.1 1) c * t.1 1 - p a c :=
    (((measurable_extraUnit _).mul_const _).const_add _).sub (hp.meas a)
  exact twoBid_integral hβ i a hg

theorem twoBid_integrable (hp : IsPricing p) (hβ : Measurable β) (a : BidVec 2) :
    Integrable (fun y => extraUnit (a.1 1) ((β y).1 1)) μ ∧
      Integrable (fun y => p a ((β y).1 1)) μ := by
  have h1 : Measurable fun y => (β y).1 1 :=
    (measurable_pi_apply 1).comp (measurable_subtype_coe.comp hβ)
  constructor
  · refine Integrable.of_bound ((measurable_extraUnit _).comp h1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    have := extraUnit_mem (a.1 1) ((β y).1 1)
    exact abs_le.2 ⟨by linarith, this.2⟩
  · refine Integrable.of_bound ((hp.meas a).comp h1).aestronglyMeasurable (2 * a.1 0)
      (Filter.Eventually.of_forall fun y => ?_)
    have := hp.bound a _ ((β y).2.2 1)
    exact abs_le.2 ⟨by linarith, this.2⟩

/-- The expectations of §14.1 exist. -/
theorem twoBid_isRegular (hp : IsPricing p) (hβ : Measurable β) :
    (twoBidForm p).IsRegular (fun _ => μ) fun _ => β := by
  have hm : ∀ i : Fin 2, ∀ z, Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm p).pay
      (Function.update (playAt (fun _ => β) x) i (β z)) i := fun i z => by
    change Measurable fun x : Fin 2 → valueSet ω 2 => p (Function.update
      (playAt (fun _ : Fin 2 => β) x) i (β z) i) _
    simp only [Function.update_self]
    exact (hp.meas _).comp (measurable_rivalSecond hβ i (β z))
  refine ⟨fun i z n => ?_, hm, fun i z => ?_⟩
  · change Measurable fun x : Fin 2 → valueSet ω 2 => ∑ j, if n = extraAlloc j then
      extraUnit ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) j).1 1)
        ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) (j + 1)).1 1) else 0
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    by_cases hn : n = extraAlloc j
    · simp only [hn, ↓reduceIte]
      have h1 : ∀ j, Measurable fun x : Fin 2 → valueSet ω 2 =>
          (Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) j).1 1 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          exact measurable_const
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
            (hβ.comp (measurable_pi_apply j)))
      exact Measurable.ite (measurableSet_lt (h1 (j + 1)) (h1 j)) measurable_const
        (Measurable.ite (measurableSet_eq_fun (h1 (j + 1)) (h1 j)) measurable_const
          measurable_const)
    · simp only [hn, ↓reduceIte]
      exact measurable_const
  · refine Integrable.of_bound (hm i z).aestronglyMeasurable (2 * (β z).1 0)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := hp.bound (β z) _ ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z)
      (i + 1)).2.2 1)
    change ‖p (Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) i) _‖ ≤ _
    rw [Function.update_self, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, h1.2⟩

/-- The probabilities `q_k^i(z^i)` of p. 204. -/
theorem twoBid_allocProb (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    (twoBidForm p).allocProb (fun _ => μ) (fun _ => β) i a =
      ![1, ∫ y, extraUnit (a.1 1) ((β y).1 1) ∂μ, 0] := by
  funext k
  unfold AuctionForm.allocProb
  simp only [twoBid_winProb, Function.update_self]
  fin_cases k
  · simp
  · exact twoBid_integral hβ i a (measurable_extraUnit _)
  · simp

/-- The expected payments `m^i(z^i)` of p. 204. -/
theorem twoBid_expPay (hp : IsPricing p) (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    (twoBidForm p).expPay (fun _ => μ) (fun _ => β) i a = ∫ y, p a ((β y).1 1) ∂μ := by
  unfold AuctionForm.expPay
  change ∫ x, p (Function.update (playAt (fun _ : Fin 2 => β) x) i a i) _ ∂_ = _
  simp only [Function.update_self]
  exact twoBid_integral hβ i a (hp.meas a)

/-! ### Revenue equivalence -/

omit [IsProbabilityMeasure μ] in
/-- If the second bids are given by a function `g` that is strictly increasing on `[0, ω]`, the
second unit goes almost surely to the bidder with the higher value for it: the allocation is
efficient, whatever the first bids are. -/
theorem twoBid_efficient {D : ValueDist} (h : IsSecondUnitLaw μ D) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (t : valueSet ω 2) :
    (∀ᵐ y ∂μ, extraUnit ((β t).1 1) ((β y).1 1) = if y.1 1 < t.1 1 then 1 else 0) ∧
      ∫ y, extraUnit ((β t).1 1) ((β y).1 1) ∂μ = D.F (t.1 1) := by
  have h1 : ∀ᵐ y ∂μ, extraUnit ((β t).1 1) ((β y).1 1) = if y.1 1 < t.1 1 then 1 else 0 := by
    filter_upwards [h.ae_mem (t.1 1)] with y hy
    rw [hβg, hβg, extraUnit_of_ne fun he => hy.2 (hg.injOn (y.2.2 1) (t.2.2 1) he)]
    simp only [hg.lt_iff_lt (y.2.2 1) (t.2.2 1)]
  exact ⟨h1, (integral_congr_ae h1).trans (secondUnit_prob h (t.2.2 1))⟩

/-- **Revenue equivalence** (Krishna, pp. 208 and 210), as an application of Proposition 14.1. Take
symmetric equilibria of two auctions in which the second bids are strictly increasing functions of
`x_2`. Both allocate efficiently, so the expected payments of a type `t` differ by the difference
of the payments of the type `(0, 0)`. -/
theorem twoBid_equivalence {D : ValueDist} (h : IsSecondUnitLaw μ D) {p' : BidVec 2 → ℝ → ℝ}
    {β' : valueSet ω 2 → BidVec 2} (hp : IsPricing p) (hp' : IsPricing p') (hβ : Measurable β)
    (hβ' : Measurable β') {g g' : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hg' : StrictMonoOn g' (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (hβg' : ∀ t, (β' t).1 1 = g' (t.1 1)) (heq : (twoBidGame p μ).IsBNE fun _ => β)
    (heq' : (twoBidGame p' μ).IsBNE fun _ => β') {t₀ : valueSet ω 2} (h0 : t₀.1 = 0)
    (t : valueSet ω 2) :
    ∫ y, p' (β' t) ((β' y).1 1) ∂μ - ∫ y, p' (β' t₀) ((β' y).1 1) ∂μ =
      ∫ y, p (β t) ((β y).1 1) ∂μ - ∫ y, p (β t₀) ((β y).1 1) ∂μ := by
  have h1 := payoff_equivalence (i := (0 : Fin 2)) (T := fun _ => Set.univ)
    (fun _ => measurable_threeValue) (twoBid_isRegular hp hβ) (twoBid_isRegular hp' hβ')
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq') (fun t _ s hs => by
      refine ⟨⟨_, smul_mem_valueSet t.2 hs⟩, Set.mem_univ _, ?_⟩
      funext k
      fin_cases k <;> simp [threeValue]) (fun t _ => by
        rw [twoBid_allocProb hβ, twoBid_allocProb hβ', (twoBid_efficient h hg hβg t).2,
          (twoBid_efficient h hg' hβg' t).2]) (t₀ := t₀) (Set.mem_univ _) (by
        funext k
        fin_cases k <;> simp [threeValue, h0]) (Set.mem_univ t)
  have h2 := h1.2
  rw [twoBid_expPay hp hβ, twoBid_expPay hp hβ, twoBid_expPay hp' hβ', twoBid_expPay hp' hβ'] at h2
  linarith

/-- The expected revenue is twice the average expected payment of a bidder. -/
theorem twoBid_revenue (hp : IsPricing p) (hβ : Measurable β) {C : ℝ}
    (hC : ∀ t, (β t).1 0 ≤ C) (hpm : Measurable fun z : valueSet ω 2 × ℝ => p (β z.1) z.2) :
    expRevenue (twoBidForm p) (fun _ => μ) (fun _ => β) =
      2 * ∫ t, ∫ y, p (β t) ((β y).1 1) ∂μ ∂μ := by
  have hi : ∀ i : Fin 2, Integrable (fun x : Fin 2 → valueSet ω 2 =>
      (twoBidForm p).pay (playAt (fun _ => β) x) i) (Measure.pi fun _ => μ) := fun i => by
    have h1 : Measurable fun x : Fin 2 → valueSet ω 2 =>
        (twoBidForm p).pay (playAt (fun _ => β) x) i := by
      have h2 : Measurable fun x : Fin 2 → valueSet ω 2 => (x i, (β (x (i + 1))).1 1) :=
        (measurable_pi_apply i).prodMk ((measurable_pi_apply 1).comp
          (measurable_subtype_coe.comp (hβ.comp (measurable_pi_apply (i + 1)))))
      exact hpm.comp h2
    refine Integrable.of_bound h1.aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun x => ?_)
    have h2 := hp.bound (β (x i)) _ ((β (x (i + 1))).2.2 1)
    have h3 : 0 ≤ (twoBidForm p).pay (playAt (fun _ => β) x) i := h2.1
    exact abs_le.2 ⟨by linarith [h2.1, h2.2, hC (x i)], h2.2.trans (by linarith [hC (x i)])⟩
  rw [(expRevenue_eq hi (twoBid_isRegular hp hβ)).2]
  simp only [twoBid_expPay hp hβ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### Equilibrium -/

/-- **A condition for equilibrium.** Suppose that the payoff of every type `t` from any bids is at
most `x_1 + F_2(z) x_2 - ∫₀ᶻ y f_2(y) dy` for some `z`, and that he gets this with `z = x_2` in
equilibrium. Then the strategies form an equilibrium. The bids of a type `z` are as good as a report
of the value `z` for the second unit. -/
theorem twoBid_isBNE {D : ValueDist}
    (h1 : ∀ (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2), ∃ z,
      (twoBidGame p μ).interim (fun _ => β) i t a ≤ t.1 0 + (D.F z * t.1 1 - lowMean D z))
    (h2 : ∀ (i : Fin 2) (t : valueSet ω 2), (twoBidGame p μ).interim (fun _ => β) i t (β t) =
      t.1 0 + (D.F (t.1 1) * t.1 1 - lowMean D (t.1 1))) :
    (twoBidGame p μ).IsBNE fun _ => β := by
  intro i t a
  obtain ⟨z, hz⟩ := h1 i t a
  have := lowMean_optimal D (t.1 1) z
  rw [h2]
  linarith

/-- Payoffs and payments from bids `a` that win a second unit exactly against the rivals with
`y_2 < z`, if the payment is `q(y_2)` against these rivals and `c` against the others. -/
theorem twoBid_interim_at {D : ValueDist} (h : IsSecondUnitLaw μ D) (hp : IsPricing p)
    (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2) {z : ℝ}
    (hz : z ∈ Set.Icc 0 ω) {q : ℝ → ℝ} (hq : AEStronglyMeasurable q D.law) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 ω, |q y| ≤ C) {c : ℝ}
    (he : ∀ᵐ y ∂μ, extraUnit (a.1 1) ((β y).1 1) = if y.1 1 < z then 1 else 0)
    (hpay : ∀ᵐ y ∂μ, p a ((β y).1 1) = if y.1 1 < z then q (y.1 1) else c) :
    ∫ y, p a ((β y).1 1) ∂μ = (∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c ∧
      (twoBidGame p μ).interim (fun _ => β) i t a =
        t.1 0 + (D.F z * t.1 1 - ((∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c)) := by
  have h1 : ∫ y, p a ((β y).1 1) ∂μ = (∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c :=
    (integral_congr_ae hpay).trans (secondUnit_integral h hz hq hC c)
  have h2 : ∫ y, extraUnit (a.1 1) ((β y).1 1) ∂μ = D.F z :=
    (integral_congr_ae he).trans (secondUnit_prob h hz)
  obtain ⟨h3, h4⟩ := twoBid_integrable (μ := μ) hp hβ a
  refine ⟨h1, ?_⟩
  have h5 : Integrable (fun y => t.1 0 + extraUnit (a.1 1) ((β y).1 1) * t.1 1) μ :=
    (integrable_const _).add (h3.mul_const _)
  rw [twoBid_interim hp hβ, integral_sub h5 h4,
    integral_add (integrable_const _) (h3.mul_const _), integral_mul_const, h1, h2,
    integral_const, probReal_univ, one_smul]
  ring

omit [IsProbabilityMeasure μ] in
/-- If the second bid of the rival is `g(y_2)` with a continuous and strictly increasing function
`g`, `g(0) = 0`, every second bid `s ≥ 0` wins exactly against the values `y_2` below some `z`.
Here `z` satisfies `g(z) = s`, or `z = ω` if `s` is higher than all bids `g(y_2)`. -/
theorem exists_cutoff {D : ValueDist} (h : IsSecondUnitLaw μ D) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 ω)) (hc : ContinuousOn g (Set.Icc 0 ω)) (h0 : g 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) : ∃ z ∈ Set.Icc 0 ω, (g z = s ∨ z = ω) ∧ g z ≤ s ∧
      ∀ᵐ y ∂μ, (g (y.1 1) < s ↔ y.1 1 < z) ∧ g (y.1 1) ≠ s := by
  have hω := h.pos
  rcases le_or_gt s (g ω) with h1 | h1
  · obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc hω.le hc ⟨h0.trans_le hs, h1⟩
    refine ⟨z, hz, Or.inl hzs, hzs.le, ?_⟩
    filter_upwards [h.ae_mem z] with y hy
    rw [← hzs]
    exact ⟨hg.lt_iff_lt (y.2.2 1) hz, fun he => hy.2 (hg.injOn (y.2.2 1) hz he)⟩
  · refine ⟨ω, ⟨hω.le, le_rfl⟩, Or.inr rfl, h1.le, ?_⟩
    filter_upwards [h.ae_mem ω] with y hy
    have h2 : g (y.1 1) < s :=
      (hg.monotoneOn (y.2.2 1) ⟨hω.le, le_rfl⟩ (y.2.2 1).2).trans_lt h1
    exact ⟨⟨fun _ => hy.1.2, fun _ => h2⟩, h2.ne⟩

/-! ### The auctions of Chapter 12 -/

/-- The bid vector `(a_1, a_2, 0)` for three units. -/
def padBid (a : BidVec 2) : BidVec 3 :=
  ⟨![a.1 0, a.1 1, 0], Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2
      ⟨a.2.1 (by decide), a.2.2 1⟩),
    Fin.forall_fin_succ.2 ⟨a.2.2 0, Fin.forall_fin_two.2 ⟨a.2.2 1, le_rfl⟩⟩⟩

/-- An average of `z_1 + ⋯ + z_n` over the ways to break ties, where `n` is the number of units
won. -/
theorem tieAverage_totalValue (A : MultiunitFormat (Fin 2) 3) (b : Fin 2 → BidVec 3) (i : Fin 2)
    (z : Fin 3 → ℝ) : tieAverage (fun j => (b j).1) (fun S => totalValue z (units S i)) =
      ∑ k, (ofFormat A).winProb b i k * z k := by
  simp only [ofFormat_winProb, ← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **p. 206** (Krishna): "in any standard auction each bidder is assured of winning at least one
unit". If the first bids are positive and the second bids are different, the auctions of Chapter 12
for three units with the bid vectors `(b_1, b_2, 0)` have the same allocation probabilities and the
same payments as the auction forms of this module. The first bids must be positive because otherwise
they can be tied with the bid `0` for the third unit. -/
theorem twoBid_eq_format {b : Fin 2 → BidVec 2} (h0 : ∀ i, 0 < (b i).1 0)
    (h1 : (b 0).1 1 ≠ (b 1).1 1) (i : Fin 2) :
    (∀ A : MultiunitFormat (Fin 2) 3, (ofFormat A).winProb (fun j => padBid (b j)) i =
        ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0]) ∧
      (ofFormat (vickrey (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        vickreyPay (b i) ((b (i + 1)).1 1) ∧
      (ofFormat (uniformPrice (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        uniformPay (b i) ((b (i + 1)).1 1) ∧
      (ofFormat (discriminatory (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        discriminatoryPay (b i) ((b (i + 1)).1 1) := by
  have hi : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hne : (b (i + 1)).1 1 ≠ (b i).1 1 := by
    fin_cases i
    exacts [h1.symm, h1]
  have hB : ∀ j, Antitone (padBid (b j)).1 := fun j => (padBid (b j)).2.1
  have hc : ∀ k, competing (fun j => (padBid (b j)).1) i k = (padBid (b (i + 1))).1 k :=
    competing_of_two hB (hi i).1 (hi i).2
  have hties : ∀ k, competing (fun j => (padBid (b j)).1) i (Fin.rev k) ≠ (padBid (b i)).1 k :=
    fun k => by
      rw [hc]
      fin_cases k
      exacts [(h0 i).ne, hne, (h0 (i + 1)).ne']
  have hw : ∀ A : MultiunitFormat (Fin 2) 3, (ofFormat A).winProb (fun j => padBid (b j)) i =
      ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0] := fun A => by
    funext k
    rw [ofFormat_winProb_eq A _ i k (hties k), hc]
    fin_cases k
    · exact ite_eq_left (h0 i)
    · exact (extraUnit_of_ne hne).symm
    · exact ite_eq_right (not_lt.2 (h0 (i + 1)).le)
  refine ⟨hw, ?_, ?_, ?_⟩
  · refine (tieAverage_totalValue (vickrey (Fin 2) 3) (fun j => padBid (b j)) i
      fun k => competing (fun j => (padBid (b j)).1) i (Fin.rev k)).trans ?_
    rw [hw]
    simp only [hc, Fin.sum_univ_three]
    change 1 * 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * (b (i + 1)).1 1 + 0 * _ = _
    rw [vickreyPay]
    ring
  · have h2 := uniformPrice_payoff_eq_units hB i (fun _ => 0) hties
    have h3 := ofFormat_payoff (uniformPrice (Fin 2) 3) (fun j => padBid (b j)) i fun _ => 0
    rw [AuctionForm.payoff_eq, h2, Fin.sum_univ_three] at h3
    simp only [hc, prevBid, Fin.val_zero, Fin.val_one, ↓reduceIte] at h3
    have h4 : unitSurplus 0 0 ((padBid (b i)).1 0) ((padBid (b (i + 1))).1 (Fin.rev 0)) 0 = 0 := by
      change unitSurplus 0 0 ((b i).1 0) 0 0 = 0
      simp [unitSurplus]
    have h5 : unitSurplus 2 0 ((padBid (b i)).1 2) ((padBid (b (i + 1))).1 (Fin.rev 2))
        ((padBid (b (i + 1))).1 1) = 0 :=
      unitSurplus_zero ((padBid (b (i + 1))).2.2 _) ((padBid (b (i + 1))).2.2 _)
    have h6 : unitSurplus 1 0 ((padBid (b i)).1 1) ((padBid (b (i + 1))).1 (Fin.rev 1))
        ((padBid (b (i + 1))).1 2) = -uniformPay (b i) ((b (i + 1)).1 1) := by
      change unitSurplus 1 0 ((b i).1 1) ((b (i + 1)).1 1) 0 = _
      have h7 := (b i).2.2 1
      rw [unitSurplus, uniformPay, extraUnit_of_ne hne, sub_zero, max_eq_left h7]
      rcases lt_or_gt_of_ne hne with h8 | h8
      · simp only [h8, ↓reduceIte, min_eq_right h8.le]
        push_cast
        ring
      · simp only [not_lt.2 h8.le, ↓reduceIte, min_eq_left h8.le]
        push_cast
        ring
    have h7 : (0 : ℝ) - (ofFormat (uniformPrice (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        unitSurplus 0 0 ((padBid (b i)).1 0) ((padBid (b (i + 1))).1 (Fin.rev 0)) 0 +
          unitSurplus 1 0 ((padBid (b i)).1 1) ((padBid (b (i + 1))).1 (Fin.rev 1))
            ((padBid (b (i + 1))).1 2) +
          unitSurplus 2 0 ((padBid (b i)).1 2) ((padBid (b (i + 1))).1 (Fin.rev 2))
            ((padBid (b (i + 1))).1 1) := by
      refine Eq.trans ?_ h3
      simp [dotProduct]
    rw [h4, h5, h6] at h7
    linarith
  · refine (tieAverage_totalValue (discriminatory (Fin 2) 3) (fun j => padBid (b j)) i
      (padBid (b i)).1).trans ?_
    rw [hw, Fin.sum_univ_three]
    change 1 * (b i).1 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * (b i).1 1 + 0 * _ = _
    rw [discriminatoryPay]
    ring

end Krishna.MultiunitRevenue
