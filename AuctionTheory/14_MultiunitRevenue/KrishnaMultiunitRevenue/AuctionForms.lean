/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoUnitPayoff
import Mathlib.Data.Matrix.Mul

/-!
# Auction forms for several units

Krishna, *Auction Theory*, §14.1 (p. 204).

* `AuctionForm ι K B`: any auction for `K` identical units. The bidders choose actions `b_j ∈ B_j`;
  these determine a probability distribution over the allocations, given by the numbers of units
  that the bidders get, and an (expected) payment of every bidder.
* `AuctionForm.game`: the auction as a game of incomplete information in which the signal of a
  bidder determines the vector of his marginal values.
* `AuctionForm.winProb b i k`: the probability that bidder `i` wins at least `k + 1` units;
  `footnote_14_1`: differences of these are the probabilities of winning exactly `k` units.
* `AuctionForm.allocProb`, `AuctionForm.expPay`: the book's `q_k^i(z^i)` and `m^i(z^i)`,
  expectations over the signals of the others, who follow their strategies.
* `AuctionForm.interim_eq`: the expected payoff is `q^i(z^i) · x^i - m^i(z^i)` (p. 204).
* `ofFormat A`: the sealed-bid auctions of Chapter 12 are auction forms with the same games
  (`ofFormat_game`).
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- **p. 204** (Krishna): an auction form for allocating `K` identical units among the bidders `ι`.
If the bidders take the actions `b`, the allocation is `n`, with `n j` units for bidder `j`, with
the probability `lottery b n`, and bidder `i`'s expected payment is `pay b i`. -/
structure AuctionForm (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) (B : ι → Type*) where
  lottery : (∀ j, B j) → (ι → Fin (K + 1)) → ℝ
  pay : (∀ j, B j) → ι → ℝ
  nonneg : ∀ b n, 0 ≤ lottery b n
  sum_one : ∀ b, ∑ n, lottery b n = 1
  feasible : ∀ b n, lottery b n ≠ 0 → ∑ j, (n j : ℕ) ≤ K

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {B : ι → Type*}

namespace AuctionForm

variable (A : AuctionForm ι K B)

/-- The probability that bidder `i` wins unit `k` at the actions `b`, that is, at least `k + 1`
units. (Units are numbered from `0`.) -/
noncomputable def winProb (b : ∀ j, B j) (i : ι) (k : Fin K) : ℝ :=
  ∑ n, if (k : ℕ) < n i then A.lottery b n else 0

theorem winProb_mem (b : ∀ j, B j) (i : ι) (k : Fin K) :
    0 ≤ A.winProb b i k ∧ A.winProb b i k ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun n _ => by split_ifs; exacts [A.nonneg b n, le_rfl]
  · rw [← A.sum_one b]
    exact Finset.sum_le_sum fun n _ => by split_ifs; exacts [le_rfl, A.nonneg b n]

/-- The expected payoff of bidder `i` with the marginal values `x` at the actions `b`. -/
noncomputable def payoff (b : ∀ j, B j) (i : ι) (x : Fin K → ℝ) : ℝ :=
  ∑ n, A.lottery b n * totalValue x (n i) - A.pay b i

/-- The payoff in terms of the probabilities of winning the units. -/
theorem payoff_eq (b : ∀ j, B j) (i : ι) (x : Fin K → ℝ) :
    A.payoff b i x = A.winProb b i ⬝ᵥ x - A.pay b i := by
  simp only [payoff, winProb, totalValue, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The auction as a game of incomplete information. Bidder `i`'s signal `t` determines the vector
`val i t` of his marginal values. If the signals are the value vectors themselves, `val i` is the
inclusion. -/
noncomputable def game (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    IncompleteGame B X where
  signals := S
  payoff i b x := A.payoff b i (val i (x i)).1

/-- **Footnote 1, p. 204** (Krishna): the probability of winning exactly `k` units is the
difference of the probabilities of winning the `k`-th and the `(k + 1)`-th unit, and the probability
of winning all `K` units is that of winning the `K`-th one. -/
theorem footnote_14_1 (b : ∀ j, B j) (i : ι) :
    (∀ k l : Fin K, (l : ℕ) = k + 1 → A.winProb b i k - A.winProb b i l =
        ∑ n, if (n i : ℕ) = k + 1 then A.lottery b n else 0) ∧
      ∀ k : Fin K, (k : ℕ) + 1 = K →
        A.winProb b i k = ∑ n, if (n i : ℕ) = K then A.lottery b n else 0 := by
  constructor
  · intro k l hl
    rw [winProb, winProb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases lt_trichotomy ((n i : ℕ)) (k + 1) with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), sub_zero]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), sub_self]
  · intro k hk
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := (n i).2
    by_cases h' : (n i : ℕ) = K
    · rw [ite_eq_left (by omega), ite_eq_left h']
    · rw [ite_eq_right (by omega), ite_eq_right h']

/-! ### Expectations over the signals of the others -/

variable (μ : ∀ i, Measure (X i)) (β : ∀ i, X i → B i)

/-- **p. 204** (Krishna): the probability that bidder `i` wins unit `k` if he takes the action `a`
and the others follow their strategies `β_j`. The book's `q_k^i(z^i)` is the value at the action
`β_i(z^i)`. -/
noncomputable def allocProb (i : ι) (a : B i) (k : Fin K) : ℝ :=
  ∫ x, A.winProb (Function.update (playAt β x) i a) i k ∂(Measure.pi μ)

/-- **p. 204** (Krishna): the expected payment of bidder `i` if he takes the action `a` and the
others follow their strategies. The book's `m^i(z^i)` is the value at the action `β_i(z^i)`. -/
noncomputable def expPay (i : ι) (a : B i) : ℝ :=
  ∫ x, A.pay (Function.update (playAt β x) i a) i ∂(Measure.pi μ)

/-- The expectations of the text exist, for the actions that are used in equilibrium. -/
structure IsRegular : Prop where
  lottery_meas : ∀ i z n, Measurable fun x => A.lottery (Function.update (playAt β x) i (β i z)) n
  pay_meas : ∀ i z, Measurable fun x => A.pay (Function.update (playAt β x) i (β i z)) i
  pay_int : ∀ i z,
    Integrable (fun x => A.pay (Function.update (playAt β x) i (β i z)) i) (Measure.pi μ)

variable {A μ β} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem IsRegular.winProb_meas (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    Measurable fun x => A.winProb (Function.update (playAt β x) i (β i z)) i k :=
  Finset.measurable_sum _ fun n _ => by
    split_ifs
    exacts [h.lottery_meas i z n, measurable_const]

theorem IsRegular.winProb_int (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    Integrable (fun x => A.winProb (Function.update (playAt β x) i (β i z)) i k)
      (Measure.pi μ) :=
  Integrable.of_bound (h.winProb_meas i z k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      have := A.winProb_mem (Function.update (playAt β x) i (β i z)) i k
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, this.2⟩)

theorem allocProb_mem (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    0 ≤ A.allocProb μ β i (β i z) k ∧ A.allocProb μ β i (β i z) k ≤ 1 := by
  constructor
  · exact integral_nonneg fun x => (A.winProb_mem _ i k).1
  · have := integral_mono (h.winProb_int i z k) (integrable_const 1)
      fun x => (A.winProb_mem (Function.update (playAt β x) i (β i z)) i k).2
    rw [integral_const, probReal_univ, one_smul] at this
    exact this

theorem abs_allocProb_le (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    |A.allocProb μ β i (β i z) k| ≤ 1 :=
  abs_le.2 ⟨by linarith [(allocProb_mem h i z k).1], (allocProb_mem h i z k).2⟩

/-- **p. 204** (Krishna): if the signals are independent, the expected payoff of a bidder with the
value vector `x = val_i(t)` who acts as if his signal were `z` is `q^i(z) · x - m^i(z)`. -/
theorem interim_eq [∀ i, MeasurableSingletonClass (X i)] {val : ∀ i, X i → BidVec K}
    (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β) (i : ι) (t z : X i) :
    (A.game (SignalStructure.indep μ) val).interim β i t (β i z) =
      A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z) := by
  have hm : Measurable fun x : ∀ j, X j => A.payoff (Function.update (playAt β x) i (β i z)) i
      (val i (x i)).1 := by
    simp only [payoff_eq, dotProduct]
    refine (Finset.measurable_fun_sum _ fun k _ => (h.winProb_meas i z k).mul ?_).sub
      (h.pay_meas i z)
    exact (measurable_pi_apply k).comp
      (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
  have h1 := IncompleteGame.interim_indep μ
    (fun i b x => A.payoff b i (val i (x i)).1) β i t (β i z) hm
  refine h1.trans ?_
  simp only [Function.update_self, payoff_eq]
  have h2 : ∀ k ∈ Finset.univ, Integrable (fun x => A.winProb
      (Function.update (playAt β x) i (β i z)) i k * (val i t).1 k) (Measure.pi μ) :=
    fun k _ => (h.winProb_int i z k).mul_const _
  simp only [dotProduct]
  rw [integral_sub (integrable_finsetSum _ h2) (h.pay_int i z), integral_finsetSum _ h2]
  simp only [integral_mul_const]
  rfl

end AuctionForm

/-! ### The sealed-bid auctions of Chapter 12 -/

variable [Nontrivial ι]

/-- A standard auction of Chapter 12, with its tie rule, as an auction form. -/
noncomputable def ofFormat (A : MultiunitFormat ι K) : AuctionForm ι K fun _ => BidVec K where
  lottery b n := tieAverage (fun j => (b j).1) fun S => if ∀ j, units S j = n j then 1 else 0
  pay b i := A.payment (fun j => (b j).1) i
  nonneg b n := mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num)
  sum_one b := by
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S _ => ?_
    have h : ∀ n : ι → Fin (K + 1), (∀ j, units S j = n j) ↔
        n = fun j => ⟨units S j, Nat.lt_succ_of_le (units_le S j)⟩ := fun n =>
      ⟨fun h => funext fun j => Fin.ext (h j).symm, fun h j => by rw [h]⟩
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  feasible b n h := by
    by_contra h1
    refine h (tieAverage_eq fun S hS => ite_eq_right fun h2 => h1 ?_)
    rw [← Finset.sum_congr rfl fun j _ => h2 j, sum_units, hS.card]

/-- Expectations of functions of the allocation in a standard auction. -/
theorem ofFormat_sum (A : MultiunitFormat ι K) (b : ι → BidVec K) (g : (ι → ℕ) → ℝ) :
    ∑ n, (ofFormat A).lottery b n * g (fun j => n j) =
      tieAverage (fun j => (b j).1) fun S => g (units S) := by
  change ∑ n : ι → Fin (K + 1), tieAverage _ (fun S => if ∀ j, units S j = n j then 1 else 0) *
    g (fun j => n j) = _
  simp only [← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => ?_
  have h : ∀ n : ι → Fin (K + 1), (∀ j, units S j = n j) ↔
      n = fun j => ⟨units S j, Nat.lt_succ_of_le (units_le S j)⟩ := fun n =>
    ⟨fun h => funext fun j => Fin.ext (h j).symm, fun h j => by rw [h]⟩
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem ofFormat_winProb (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (k : Fin K) :
    (ofFormat A).winProb b i k =
      tieAverage (fun j => (b j).1) fun S => if (k : ℕ) < units S i then 1 else 0 := by
  rw [← ofFormat_sum A b fun n => if (k : ℕ) < n i then 1 else 0]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp

theorem ofFormat_payoff (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (x : Fin K → ℝ) :
    (ofFormat A).payoff b i x = A.payoff (fun j => (b j).1) i (totalValue x) := by
  rw [MultiunitFormat.payoff_eq_sub, AuctionForm.payoff,
    ofFormat_sum A b fun n => totalValue x (n i)]
  rfl

/-- The auction form `ofFormat A` gives the game of Chapters 12 and 13. -/
theorem ofFormat_game (A : MultiunitFormat ι K) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    (ofFormat A).game S val = A.privateGame S val := by
  have h : ((ofFormat A).game S val).payoff = (A.privateGame S val).payoff :=
    funext fun i => funext fun b => funext fun x => ofFormat_payoff A b i _
  change IncompleteGame.mk S ((ofFormat A).game S val).payoff = _
  rw [h]
  rfl

/-- Without a tie at unit `k`, it is won if the bid exceeds the bid to be defeated. -/
theorem ofFormat_winProb_eq (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (k : Fin K)
    (h : competing (fun j => (b j).1) i (Fin.rev k) ≠ (b i).1 k) :
    (ofFormat A).winProb b i k =
      if competing (fun j => (b j).1) i (Fin.rev k) < (b i).1 k then 1 else 0 := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  rw [ofFormat_winProb]
  refine tieAverage_eq fun S hS => ?_
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_left h1, ite_eq_left]
    by_contra h2
    exact absurd (hS.le_competing hb (not_lt.1 h2)) (not_le.2 h1)
  · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right]
    exact fun h2 => absurd (hS.competing_le hb h2) (not_le.2 h1)

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The expectations of the text exist in a standard auction with bounded bids if the payments are
bounded for bounded bids. -/
theorem ofFormat_isRegular {A : MultiunitFormat ι K} (hA : A.IsMeasurable) {C M : ℝ}
    (hM : ∀ b : ι → BidVec K, (∀ j k, (b j).1 k ≤ C) → ∀ i, ∀ n ≤ K,
      |A.pay (fun j => (b j).1) i n| ≤ M)
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) (hC : ∀ i t k, (β i t).1 k ≤ C) :
    (ofFormat A).IsRegular μ β := by
  have hg : ∀ i z, Measurable fun x : ∀ j, X j => fun j =>
      (Function.update (playAt β x) i (β i z) j).1 := fun i z => measurable_bidsWith hβ i (β i z)
  have hm : ∀ i z, Measurable fun x : ∀ j, X j =>
      A.payment (fun j => (Function.update (playAt β x) i (β i z) j).1) i := fun i z =>
    measurable_tieAverage (hg i z) fun S => (hA i _).comp (hg i z)
  refine ⟨fun i z n => measurable_tieAverage (hg i z) fun _ => measurable_const, hm, fun i z => ?_⟩
  refine Integrable.of_bound (hm i z).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => ?_)
  refine abs_tieAverage_le fun S _ => hM _ (fun j k => ?_) i _ (units_le S i)
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hC j z k
  · rw [Function.update_of_ne hj]
    exact hC j (x j) k

/-- In the three auctions of Chapter 12 the payments are bounded if the bids are. -/
theorem pay_bounds {b : ι → BidVec K} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ j k, (b j).1 k ≤ C) (i : ι)
    {n : ℕ} (hn : n ≤ K) : |(discriminatory ι K).pay (fun j => (b j).1) i n| ≤ K * C ∧
      |(uniformPrice ι K).pay (fun j => (b j).1) i n| ≤ K * C ∧
        |(vickrey ι K).pay (fun j => (b j).1) i n| ≤ K * C := by
  have key : ∀ y : Fin K → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ C) → |totalValue y n| ≤ K * C := fun y hy => by
    rw [abs_of_nonneg (totalValue_nonneg (fun k => (hy k).1) n)]
    calc totalValue y n ≤ ∑ _k : Fin K, C := Finset.sum_le_sum fun k _ => by
          split_ifs; exacts [(hy k).2, hC]
      _ = K * C := by simp
  have h0 : ∀ j k, 0 ≤ (b j).1 k := fun j => (b j).2.2
  refine ⟨key _ fun k => ⟨h0 i k, hb i k⟩, ?_, key _ fun k => ⟨competing_nonneg h0 i _, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      obtain rfl : n = 0 := by omega
      simp [uniformPrice]
    · obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
      obtain ⟨-, -, c, -, hc⟩ := hS.clearingPrice_spec hK
      have h1 : 0 ≤ clearingPrice fun j => (b j).1 := hc ▸ h0 _ _
      have h2 : clearingPrice (fun j => (b j).1) ≤ C := hc ▸ hb _ _
      change |(n : ℝ) * clearingPrice fun j => (b j).1| ≤ _
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h1)]
      exact mul_le_mul (by exact_mod_cast hn) h2 h1 (Nat.cast_nonneg K)
  · obtain ⟨c, hc⟩ := exists_orderStat_eq (k := ((Fin.rev k : Fin K) : ℕ) + 1) (by omega)
      ((Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (b c.1).1 c.2
    exact hc.trans_le (hb _ _)

/-- The expectations of the text exist in the three auctions of Chapter 12 if the bids are
bounded. -/
theorem isRegular_of_bounded (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i t k, (β i t).1 k ≤ C) : (ofFormat (discriminatory ι K)).IsRegular μ β ∧
      (ofFormat (uniformPrice ι K)).IsRegular μ β ∧ (ofFormat (vickrey ι K)).IsRegular μ β :=
  ⟨ofFormat_isRegular discriminatory_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).1) μ hβ hC,
    ofFormat_isRegular uniformPrice_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).2.1) μ hβ hC,
    ofFormat_isRegular vickrey_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).2.2) μ hβ hC⟩

end Krishna.MultiunitRevenue
