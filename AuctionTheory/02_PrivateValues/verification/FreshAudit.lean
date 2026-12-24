import KrishnaFoundations.OrderStatistics
import KrishnaFoundations.Distributions
import KrishnaFoundations.IncompleteInformation
import KrishnaFoundations.OrderStatisticsDensities
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.HazardRates
import TIOGameTheoryManual.AuctionUniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import KrishnaFoundations.SecondOrderDominance
import KrishnaFoundations.StochasticOrders
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sealed-bid auctions of one object

Krishna, *Auction Theory*, §1.1, §1.5 and the payoffs of §2.2-§2.3 (pp. 2-6, 13-14).

* `winners r b`: the highest bidders at the bids `b`, provided they bid at least the reserve price
  `r`; `winProb r b i`: the probability that bidder `i` gets the object when it goes to each
  highest bidder with equal probability.
* `Format`: a standard auction, that is, one in which the highest bidder gets the object. It
  consists of a reserve price and of what a bidder pays if he wins and if he loses. The formats of
  the text are `firstPrice r` and `secondPrice r`; the auctions without a reserve price have
  `r = 0`. Payments of losers are part of the definition so that all-pay auctions fit in.
* `Format.payment`, `Format.payoff`, `Format.expUtility`: expected payment, expected profit and
  expected utility of a bidder at given bids, the expectation being over the random tie-break.
* Anonymity (§1.5).

A bid is any real number. A bid below the reserve price never wins, and it costs nothing in the two
formats of the text, so with `r = 0` the negative numbers stand for staying out of the auction. An
equilibrium of this model is therefore immune to all nonnegative bids and to staying out.
-/

namespace Krishna.PrivateValues

open Krishna.Foundations

variable {ι : Type*} [Fintype ι]

/-! ### Who wins -/

/-- The highest bidders, provided that they bid at least the reserve price `r`. -/
noncomputable def winners (r : ℝ) (b : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => r ≤ b i ∧ ∀ j, b j ≤ b i

theorem mem_winners {r : ℝ} {b : ι → ℝ} {i : ι} :
    i ∈ winners r b ↔ r ≤ b i ∧ ∀ j, b j ≤ b i := by
  simp [winners]

open Classical in
/-- Krishna, p. 13: the probability that bidder `i` gets the object at the bids `b`. The object goes
to each highest bidder with equal probability, and it is not sold if all bids are below `r`. -/
noncomputable def winProb (r : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ winners r b then ((winners r b).card : ℝ)⁻¹ else 0

theorem winProb_of_mem {r : ℝ} {b : ι → ℝ} {i : ι} (h : i ∈ winners r b) :
    winProb r b i = ((winners r b).card : ℝ)⁻¹ := by
  simp [winProb, h]

theorem winProb_of_notMem {r : ℝ} {b : ι → ℝ} {i : ι} (h : i ∉ winners r b) :
    winProb r b i = 0 := by
  simp [winProb, h]

theorem winProb_nonneg (r : ℝ) (b : ι → ℝ) (i : ι) : 0 ≤ winProb r b i := by
  unfold winProb; split_ifs <;> positivity

theorem winProb_le_one (r : ℝ) (b : ι → ℝ) (i : ι) : winProb r b i ≤ 1 := by
  unfold winProb
  split_ifs with h
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Finset.card_pos.2 ⟨i, h⟩)
  · exact zero_le_one

/-- A bidder has a chance to win iff he is one of the highest bidders. -/
theorem winProb_pos_iff {r : ℝ} {b : ι → ℝ} {i : ι} : 0 < winProb r b i ↔ i ∈ winners r b := by
  constructor
  · intro h
    by_contra hn
    rw [winProb_of_notMem hn] at h
    exact lt_irrefl _ h
  · intro h
    rw [winProb_of_mem h]
    exact inv_pos.2 (by exact_mod_cast Finset.card_pos.2 ⟨i, h⟩)

/-- A bid below the reserve price loses. -/
theorem winProb_of_lt_reserve {r : ℝ} {b : ι → ℝ} {i : ι} (h : b i < r) : winProb r b i = 0 :=
  winProb_of_notMem fun hi => absurd (mem_winners.1 hi).1 (not_le.2 h)

/-- A bid below another bid loses. -/
theorem winProb_of_lt {r : ℝ} {b : ι → ℝ} {i j : ι} (h : b i < b j) : winProb r b i = 0 :=
  winProb_of_notMem fun hi => absurd ((mem_winners.1 hi).2 j) (not_le.2 h)

/-- A bid above the reserve price and above all other bids wins. -/
theorem winProb_of_forall_lt {r : ℝ} {b : ι → ℝ} {i : ι} (hr : r ≤ b i)
    (h : ∀ j, j ≠ i → b j < b i) : winProb r b i = 1 := by
  have : winners r b = {i} := by
    ext j
    rw [mem_winners, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact absurd (hj.2 i) (not_le.2 (h j hne))
    · rintro rfl
      exact ⟨hr, fun k => by
        by_cases hk : k = j
        · rw [hk]
        · exact (h k hk).le⟩
  rw [winProb_of_mem (by simp [this]), this]
  simp

/-- The object is sold with probability one if some bid reaches the reserve price. -/
theorem sum_winProb {r : ℝ} {b : ι → ℝ} (h : ∃ i, r ≤ b i) : ∑ i, winProb r b i = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max b
  have hmem : i ∈ winners r b := mem_winners.2 ⟨hi₀.trans (hi i₀), hi⟩
  have hc : ((winners r b).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨i, hmem⟩).ne'
  have h1 : ∀ j, winProb r b j = if j ∈ winners r b then ((winners r b).card : ℝ)⁻¹ else 0 :=
    fun j => by by_cases hj : j ∈ winners r b <;> simp [winProb, hj]
  simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

/-- The object is not sold if all bids are below the reserve price. -/
theorem winProb_eq_zero_of_forall_lt {r : ℝ} {b : ι → ℝ} (h : ∀ i, b i < r) (i : ι) :
    winProb r b i = 0 := winProb_of_lt_reserve (h i)

/-- The winners do not depend on the bidders' names. -/
theorem mem_winners_comp_equiv (σ : Equiv.Perm ι) (r : ℝ) (b : ι → ℝ) (i : ι) :
    i ∈ winners r (fun j => b (σ j)) ↔ σ i ∈ winners r b := by
  rw [mem_winners, mem_winners]
  exact and_congr_right fun _ => ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩

/-- **§1.5** (Krishna, p. 6): the bidders' names play no role in who gets the object. -/
theorem winProb_comp_equiv (σ : Equiv.Perm ι) (r : ℝ) (b : ι → ℝ) (i : ι) :
    winProb r (fun j => b (σ j)) i = winProb r b (σ i) := by
  have hc : (winners r fun j => b (σ j)).card = (winners r b).card :=
    Finset.card_equiv σ fun j => mem_winners_comp_equiv σ r b j
  by_cases h : σ i ∈ winners r b
  · rw [winProb_of_mem h, winProb_of_mem ((mem_winners_comp_equiv σ r b i).2 h), hc]
  · rw [winProb_of_notMem h, winProb_of_notMem fun h' => h ((mem_winners_comp_equiv σ r b i).1 h')]

/-- The probability of winning is a measurable function of the bids. -/
theorem measurable_winProb (r : ℝ) (i : ι) : Measurable fun b : ι → ℝ => winProb r b i := by
  classical
  have hs : ∀ j : ι, MeasurableSet {b : ι → ℝ | j ∈ winners r b} := by
    intro j
    have : {b : ι → ℝ | j ∈ winners r b} =
        {b | r ≤ b j} ∩ ⋂ k, {b : ι → ℝ | b k ≤ b j} := by
      ext b; simp [mem_winners]
    rw [this]
    exact (measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun k =>
        measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j))
  have hc : Measurable fun b : ι → ℝ => ((winners r b).card : ℝ) := by
    have : (fun b : ι → ℝ => ((winners r b).card : ℝ)) =
        fun b => ∑ j, if j ∈ winners r b then (1 : ℝ) else 0 := by
      funext b; simp
    rw [this]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (hs j) measurable_const measurable_const
  have h2 : (fun b : ι → ℝ => winProb r b i) =
      fun b => if i ∈ winners r b then ((winners r b).card : ℝ)⁻¹ else 0 := by
    funext b; by_cases h : i ∈ winners r b <;> simp [winProb, h]
  rw [h2]
  exact Measurable.ite (hs i) hc.inv measurable_const

/-! ### The highest rival bid -/

variable [DecidableEq ι]

/-- Krishna, p. 13: the highest competing bid `max_{j ≠ i} b_j`. It is `0` if there is no other
bidder. -/
noncomputable def highestRival (b : ι → ℝ) (i : ι) : ℝ :=
  orderStat 1 fun j : {j // j ≠ i} => b j

theorem le_highestRival (b : ι → ℝ) {i j : ι} (h : j ≠ i) : b j ≤ highestRival b i :=
  le_orderStat_one (fun j : {j // j ≠ i} => b j) ⟨j, h⟩

omit [Fintype ι] [DecidableEq ι] in
/-- With at least two bidders everybody has a rival. -/
theorem nonempty_rivals [Nontrivial ι] (i : ι) : Nonempty {j // j ≠ i} :=
  let ⟨j, hj⟩ := exists_ne i
  ⟨⟨j, hj⟩⟩

theorem highestRival_le_iff [Nontrivial ι] (b : ι → ℝ) (i : ι) (y : ℝ) :
    highestRival b i ≤ y ↔ ∀ j, j ≠ i → b j ≤ y := by
  have := nonempty_rivals i
  rw [highestRival, orderStat_one_le_iff]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

theorem highestRival_lt_iff [Nontrivial ι] (b : ι → ℝ) (i : ι) (y : ℝ) :
    highestRival b i < y ↔ ∀ j, j ≠ i → b j < y := by
  have := nonempty_rivals i
  rw [highestRival, orderStat_one_lt_iff]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

/-- Some rival makes the highest competing bid. -/
theorem exists_highestRival_eq [Nontrivial ι] (b : ι → ℝ) (i : ι) :
    ∃ j, j ≠ i ∧ highestRival b i = b j := by
  have := nonempty_rivals i
  obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos fun j : {j // j ≠ i} => b j
  exact ⟨j, j.2, hj⟩

/-- The highest competing bid does not depend on one's own bid. -/
theorem highestRival_update (b : ι → ℝ) (i : ι) (a : ℝ) :
    highestRival (Function.update b i a) i = highestRival b i := by
  unfold highestRival
  congr 1
  funext j
  exact Function.update_of_ne j.2 a b

theorem measurable_highestRival (i : ι) : Measurable fun b : ι → ℝ => highestRival b i :=
  (measurable_orderStat 1).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

/-- For a highest bidder the highest competing bid is the second-highest of all bids. -/
theorem highestRival_eq_orderStat_two [Nontrivial ι] {b : ι → ℝ} {i : ι} (h : ∀ j, b j ≤ b i) :
    highestRival b i = orderStat 2 b :=
  (orderStat_two_eq_of_forall_le h Fintype.one_lt_card).symm

/-- The highest competing bid does not depend on the rivals' names. -/
theorem highestRival_comp_equiv (σ : Equiv.Perm ι) (b : ι → ℝ) (i : ι) :
    highestRival (fun j => b (σ j)) i = highestRival b (σ i) := by
  exact orderStat_comp_equiv (σ.subtypeEquiv fun j => by simp :
    {j // j ≠ i} ≃ {j // j ≠ σ i}) 1 fun j : {j // j ≠ σ i} => b j

omit [DecidableEq ι] in
/-- Winning requires bidding at least the reserve price. -/
theorem reserve_le_of_mem_winners {r : ℝ} {b : ι → ℝ} {i : ι} (h : i ∈ winners r b) : r ≤ b i :=
  (mem_winners.1 h).1

/-- Winning requires bidding at least the highest competing bid. -/
theorem highestRival_le_of_mem_winners [Nontrivial ι] {r : ℝ} {b : ι → ℝ} {i : ι}
    (h : i ∈ winners r b) : highestRival b i ≤ b i :=
  (highestRival_le_iff b i _).2 fun j _ => (mem_winners.1 h).2 j

/-! ### Formats, payments and payoffs -/

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- A **standard auction**: the highest bidder gets the object if he bids at least the reserve
price. The payments of a winner and of a loser are functions of all the bids. -/
structure Format where
  reserve : ℝ
  payWin : (ι → ℝ) → ι → ℝ
  payLose : (ι → ℝ) → ι → ℝ

namespace Format

variable (A : Format ι)

omit [DecidableEq ι] in
/-- The expected payment of bidder `i` at the bids `b`, given the random tie-break. -/
noncomputable def payment (b : ι → ℝ) (i : ι) : ℝ :=
  winProb A.reserve b i * A.payWin b i + (1 - winProb A.reserve b i) * A.payLose b i

omit [DecidableEq ι] in
/-- The expected profit of bidder `i` at the bids `b` if the object is worth `v` to him. -/
noncomputable def payoff (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  winProb A.reserve b i * (v - A.payWin b i) + (1 - winProb A.reserve b i) * (0 - A.payLose b i)

omit [DecidableEq ι] in
/-- The expected utility of bidder `i` at the bids `b` if the object is worth `v` to him and his
utility of a profit is `u`. -/
noncomputable def expUtility (u : ℝ → ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  winProb A.reserve b i * u (v - A.payWin b i) +
    (1 - winProb A.reserve b i) * u (0 - A.payLose b i)

omit [DecidableEq ι] in
/-- A risk-neutral bidder's expected utility is his expected profit. -/
theorem expUtility_id (b : ι → ℝ) (i : ι) (v : ℝ) :
    A.expUtility (fun z => z) b i v = A.payoff b i v := rfl

omit [DecidableEq ι] in
/-- Expected profit is value times the probability of winning less the expected payment. -/
theorem payoff_eq (b : ι → ℝ) (i : ι) (v : ℝ) :
    A.payoff b i v = winProb A.reserve b i * v - A.payment b i := by
  unfold payoff payment; ring

omit [DecidableEq ι] in
/-- The seller's revenue at the bids `b`. -/
noncomputable def revenueAt (b : ι → ℝ) : ℝ := ∑ i, A.payment b i

omit [DecidableEq ι] in
/-- The payment rules are measurable functions of the bids. -/
structure IsMeasurable : Prop where
  win : ∀ i, Measurable fun b => A.payWin b i
  lose : ∀ i, Measurable fun b => A.payLose b i

omit [DecidableEq ι] in
/-- **Anonymity** (Krishna, §1.5, p. 6): if the bids are permuted among the bidders, so are the
payments. For the allocation see `winProb_comp_equiv`. -/
structure IsAnonymous : Prop where
  win : ∀ (σ : Equiv.Perm ι) b i, A.payWin (fun j => b (σ j)) i = A.payWin b (σ i)
  lose : ∀ (σ : Equiv.Perm ι) b i, A.payLose (fun j => b (σ j)) i = A.payLose b (σ i)

variable {A}

omit [DecidableEq ι] in
theorem IsMeasurable.payment (h : A.IsMeasurable) (i : ι) : Measurable fun b => A.payment b i :=
  ((measurable_winProb _ i).mul (h.win i)).add
    ((measurable_const.sub (measurable_winProb _ i)).mul (h.lose i))

omit [DecidableEq ι] in
theorem IsMeasurable.payoff (h : A.IsMeasurable) (i : ι) :
    Measurable fun p : (ι → ℝ) × ℝ => A.payoff p.1 i p.2 := by
  simp only [payoff_eq]
  exact (((measurable_winProb _ i).comp measurable_fst).mul measurable_snd).sub
    ((h.payment i).comp measurable_fst)

omit [DecidableEq ι] in
/-- **§1.5** (Krishna, p. 6): in an anonymous auction, if two bidders exchange their bids, or more
generally if the bids are permuted, the payoffs are permuted in the same way. A bidder whose bid
stays the same is unaffected. -/
theorem IsAnonymous.outcome (h : A.IsAnonymous) (σ : Equiv.Perm ι) (b : ι → ℝ) (i : ι) :
    winProb A.reserve (fun j => b (σ j)) i = winProb A.reserve b (σ i) ∧
      A.payment (fun j => b (σ j)) i = A.payment b (σ i) := by
  refine ⟨winProb_comp_equiv σ _ b i, ?_⟩
  unfold Format.payment
  rw [winProb_comp_equiv, h.win, h.lose]

end Format

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- **The sealed-bid first-price auction** (Krishna, pp. 2, 13) with reserve price `r`: the highest
bidder gets the object and pays what he bid. -/
def firstPrice (r : ℝ) : Format ι where
  reserve := r
  payWin b i := b i
  payLose _ _ := 0

variable (ι) in
/-- **The sealed-bid second-price auction** (Krishna, pp. 2, 13) with reserve price `r`: the highest
bidder gets the object and pays the highest competing bid, or `r` if that is larger. -/
noncomputable def secondPrice (r : ℝ) : Format ι where
  reserve := r
  payWin b i := max r (highestRival b i)
  payLose _ _ := 0

omit [DecidableEq ι] in
theorem firstPrice_payoff (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (firstPrice ι r).payoff b i v = winProb r b i * (v - b i) := by
  simp [Format.payoff, firstPrice]

omit [DecidableEq ι] in
theorem firstPrice_payment (r : ℝ) (b : ι → ℝ) (i : ι) :
    (firstPrice ι r).payment b i = winProb r b i * b i := by
  simp [Format.payment, firstPrice]

theorem secondPrice_payoff (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (secondPrice ι r).payoff b i v = winProb r b i * (v - max r (highestRival b i)) := by
  simp [Format.payoff, secondPrice]

theorem secondPrice_payment (r : ℝ) (b : ι → ℝ) (i : ι) :
    (secondPrice ι r).payment b i = winProb r b i * max r (highestRival b i) := by
  simp [Format.payment, secondPrice]

omit [Fintype ι] [DecidableEq ι] in
theorem firstPrice_isMeasurable (r : ℝ) : (firstPrice ι r).IsMeasurable :=
  ⟨fun i => measurable_pi_apply i, fun _ => measurable_const⟩

theorem secondPrice_isMeasurable (r : ℝ) : (secondPrice ι r).IsMeasurable :=
  ⟨fun i => measurable_const.max (measurable_highestRival i), fun _ => measurable_const⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **§1.5** (Krishna, p. 6): the first-price auction is anonymous. -/
theorem firstPrice_isAnonymous (r : ℝ) : (firstPrice ι r).IsAnonymous :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **§1.5** (Krishna, p. 6): the second-price auction is anonymous. -/
theorem secondPrice_isAnonymous (r : ℝ) : (secondPrice ι r).IsAnonymous :=
  ⟨fun σ b i => congrArg (max r) (highestRival_comp_equiv σ b i), fun _ _ _ => rfl⟩

/-- **§2.2** (Krishna, p. 13): the payoffs in the second-price auction without a reserve price. At
nonnegative bids bidder `i` gets `x_i - max_{j ≠ i} b_j` if he bids more than everybody else and
`0` if he bids less than somebody else. In a tie he gets the object with probability one over the
number of highest bidders. -/
theorem claim_2_a [Nontrivial ι] (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ι) (x : ℝ) :
    (highestRival b i < b i → (secondPrice ι 0).payoff b i x = x - highestRival b i) ∧
      (b i < highestRival b i → (secondPrice ι 0).payoff b i x = 0) ∧
      (b i = highestRival b i → (secondPrice ι 0).payoff b i x =
        1 / (Finset.univ.filter fun j => b j = b i).card * (x - highestRival b i)) := by
  have hp : max 0 (highestRival b i) = highestRival b i := by
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    exact max_eq_right (hj ▸ hb j)
  rw [secondPrice_payoff, hp]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [winProb_of_forall_lt (hb i) ((highestRival_lt_iff b i _).1 h), one_mul]
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (h.trans_eq hj), zero_mul]
  · have hmax : ∀ j, b j ≤ b i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · exact h ▸ le_highestRival b hj
    have hw : winners 0 b = Finset.univ.filter fun j => b j = b i := by
      ext j
      rw [mem_winners, Finset.mem_filter]
      exact ⟨fun hj => ⟨Finset.mem_univ j, le_antisymm (hmax j) (hj.2 i)⟩,
        fun hj => ⟨hb j, fun k => (hmax k).trans_eq hj.2.symm⟩⟩
    rw [winProb_of_mem (mem_winners.2 ⟨hb i, hmax⟩), hw, one_div]

/-- **§2.3** (Krishna, pp. 13-14): the payoffs in the first-price auction without a reserve price.
At nonnegative bids bidder `i` gets `x_i - b_i` if he bids more than everybody else and `0` if he
bids less than somebody else. In a tie he gets the object with probability one over the number of
highest bidders. -/
theorem claim_2_b [Nontrivial ι] (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ι) (x : ℝ) :
    (highestRival b i < b i → (firstPrice ι 0).payoff b i x = x - b i) ∧
      (b i < highestRival b i → (firstPrice ι 0).payoff b i x = 0) ∧
      (b i = highestRival b i → (firstPrice ι 0).payoff b i x =
        1 / (Finset.univ.filter fun j => b j = b i).card * (x - b i)) := by
  rw [firstPrice_payoff]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [winProb_of_forall_lt (hb i) ((highestRival_lt_iff b i _).1 h), one_mul]
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (h.trans_eq hj), zero_mul]
  · have hmax : ∀ j, b j ≤ b i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · exact h ▸ le_highestRival b hj
    have hw : winners 0 b = Finset.univ.filter fun j => b j = b i := by
      ext j
      rw [mem_winners, Finset.mem_filter]
      exact ⟨fun hj => ⟨Finset.mem_univ j, le_antisymm (hmax j) (hj.2 i)⟩,
        fun hj => ⟨hb j, fun k => (hmax k).trans_eq hj.2.symm⟩⟩
    rw [winProb_of_mem (mem_winners.2 ⟨hb i, hmax⟩), hw, one_div]

omit [DecidableEq ι] in
/-- At nonnegative bids the object is always sold without a reserve price, and the revenue of the
first-price auction is the highest bid. -/
theorem firstPrice_revenueAt [Nonempty ι] (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (firstPrice ι 0).revenueAt b = orderStat 1 b := by
  have h : ∀ i, winProb 0 b i * b i = winProb 0 b i * orderStat 1 b := fun i => by
    by_cases hi : i ∈ winners 0 b
    · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
    · rw [winProb_of_notMem hi, zero_mul, zero_mul]
  simp only [Format.revenueAt, firstPrice_payment, h]
  rw [← Finset.sum_mul, sum_winProb ⟨Classical.arbitrary ι, hb _⟩, one_mul]

/-- At nonnegative bids the revenue of the second-price auction without a reserve price is the
second-highest bid. -/
theorem secondPrice_revenueAt [Nontrivial ι] (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (secondPrice ι 0).revenueAt b = orderStat 2 b := by
  have h : ∀ i, winProb 0 b i * max 0 (highestRival b i) = winProb 0 b i * orderStat 2 b :=
    fun i => by
      by_cases hi : i ∈ winners 0 b
      · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
        rw [max_eq_right (hj ▸ hb j), highestRival_eq_orderStat_two (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
  simp only [Format.revenueAt, secondPrice_payment, h]
  rw [← Finset.sum_mul, sum_winProb ⟨Classical.arbitrary ι, hb _⟩, one_mul]

/-! ### Efficiency -/

omit [DecidableEq ι] in
/-- **§1.4** (Krishna, p. 5): at the bids `b` and the values `x` the auction is efficient if the
object is sold, and only to a bidder who values it the most. -/
def IsEfficientAt (r : ℝ) (b x : ι → ℝ) : Prop :=
  (∃ i, r ≤ b i) ∧ ∀ i, 0 < winProb r b i → ∀ j, x j ≤ x i

omit [DecidableEq ι] in
/-- An auction is efficient at `b` and `x` iff the expected value of the object to the bidder who
gets it is the highest value. Some value is assumed to be positive, because otherwise it is also
efficient to keep the object. -/
theorem isEfficientAt_iff {r : ℝ} {b x : ι → ℝ} (hx : 0 < orderStat 1 x) :
    IsEfficientAt r b x ↔ ∑ i, winProb r b i * x i = orderStat 1 x := by
  have hle : ∀ i ∈ Finset.univ, winProb r b i * x i ≤ winProb r b i * orderStat 1 x := fun i _ =>
    mul_le_mul_of_nonneg_left (le_orderStat_one x i) (winProb_nonneg r b i)
  constructor
  · rintro ⟨hs, h⟩
    have h1 : ∀ i, winProb r b i * x i = winProb r b i * orderStat 1 x := fun i => by
      by_cases hi : 0 < winProb r b i
      · rw [orderStat_one_eq_of_forall_le (h i hi)]
      · rw [le_antisymm (not_lt.1 hi) (winProb_nonneg r b i), zero_mul, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul, sum_winProb hs, one_mul]
  · intro h
    have hs : ∃ i, r ≤ b i := by
      by_contra hn
      push Not at hn
      simp only [winProb_eq_zero_of_forall_lt hn, zero_mul, Finset.sum_const_zero] at h
      exact hx.ne h
    refine ⟨hs, fun i hi j => ?_⟩
    have h2 : ∑ i, winProb r b i * x i = ∑ i, winProb r b i * orderStat 1 x := by
      rw [← Finset.sum_mul, sum_winProb hs, one_mul, h]
    have h3 := (Finset.sum_eq_sum_iff_of_le hle).1 h2 i (Finset.mem_univ i)
    rw [mul_right_inj' hi.ne'] at h3
    rw [h3]
    exact le_orderStat_one x j

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Private values and symmetric equilibria

Krishna, *Auction Theory*, §2.1 (pp. 11-12), and the winning probabilities used in §2.3 (p. 14).

* `Format.game A S`: the game of incomplete information in which bidder `i`'s signal is his own
  value, for any joint distribution of the values. The strategies are functions from values to
  bids.
* `Format.interimPayoff A μ β i x b`: with independent values `X_j ∼ μ_j`, the expected profit of
  bidder `i` with value `x` who bids `b` against rivals who follow `β_j`. It is an integral over the
  rivals' values, with ties resolved as in the auction. `interim_eq_interimPayoff` shows that it is
  the interim payoff of the game. `interimPayment` and `winChance` are the corresponding expected
  payment and probability of winning.
* `Format.IsSymmetricEq A D β`: values are independent draws from `D`, and bidding `β(x)` is optimal
  at every `x ∈ [0, ω]` against all other bids when the others follow `β`.
* `winChance_eq_prod`: if ties have probability zero, a bid `b` wins with probability
  `∏_{j ≠ i} Prob[β_j(X_j) < b]`. For a symmetric increasing `β` this gives
  `G(z) = F(z)^{N-1}` at the bid `β(z)` (`winChance_symmetric`).
* `Format.expRevenue`, `Format.IsEfficient`: expected revenue and ex post efficiency.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Independent draws -/

omit [DecidableEq ι] in
/-- With independent signals, an event of probability one for bidder `j` has probability one. -/
theorem ae_pi_of_ae {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {j : ι} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(μ j), p t) : ∀ᵐ y ∂(Measure.pi μ), p (y j) :=
  (measurePreserving_eval μ j).quasiMeasurePreserving.ae h

/-- The bids of the others when bidder `i` bids `b` are measurable functions of the values. -/
theorem aemeasurable_bids {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    AEMeasurable (fun y : ι → ℝ => Function.update (fun j => β j (y j)) i b) (Measure.pi μ) := by
  refine measurable_update_left.comp_aemeasurable (aemeasurable_pi_iff.2 fun j => ?_)
  exact (hβ j).comp_quasiMeasurePreserving (measurePreserving_eval μ j).quasiMeasurePreserving

/-- An increasing function on the support is measurable with respect to the law of a value. -/
theorem aemeasurable_of_monotoneOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (closedSupport D.ω)) : AEMeasurable β D.law := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := D.law) (measurableSet_openSupport D.ω)
    (hβ.mono (openSupport_subset_closedSupport D.ω))
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport] at h

/-- For a strictly increasing strategy no bid is made with positive probability. -/
theorem law_eq_zero_of_strictMonoOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (b : ℝ) : D.law {y | β y = b} = 0 := by
  have := D.noAtoms_law
  have hs : ({y | β y = b} ∩ openSupport D.ω).Subsingleton := fun y hy z hz =>
    hβ.injOn (openSupport_subset_closedSupport _ hy.2) (openSupport_subset_closedSupport _ hz.2)
      (hy.1.trans hz.1.symm)
  refine measure_mono_null (t := ({y | β y = b} ∩ openSupport D.ω) ∪ (openSupport D.ω)ᶜ)
    (fun y hy => ?_) (measure_union_null (hs.measure_zero D.law) D.ae_mem_openSupport)
  by_cases h : y ∈ openSupport D.ω
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- `Prob[β(X) < β(z)] = F(z)` for a strictly increasing strategy. -/
theorem law_lt_of_strictMonoOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    D.law.real {y | β y < β z} = D.F z := by
  rw [← D.law_real_Iio z]
  refine measureReal_congr ?_
  filter_upwards [D.ae_mem_openSupport] with y hy
  exact propext (hβ.lt_iff_lt (openSupport_subset_closedSupport _ hy) hz)

/-! ### The probability of winning -/

/-- The probability that bidder `i` wins with the bid `b` if the reserve price is `r`, the values
are independent with laws `μ_j`, and the others follow `β_j`. -/
noncomputable def winChance (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  ∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂(Measure.pi μ)

/-- A bid below the reserve price never wins. -/
theorem winChance_of_lt_reserve {r : ℝ} (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) {b : ℝ}
    (hb : b < r) : winChance r μ β i b = 0 := by
  have h : ∀ y : ι → ℝ, winProb r (Function.update (fun j => β j (y j)) i b) i = 0 := fun y =>
    winProb_of_lt_reserve (by rwa [Function.update_self])
  simp only [winChance, h, integral_zero]

/-- If the bids of the others equal `b` with probability zero, then almost surely bidder `i` wins
with the bid `b ≥ r` iff everybody else bids less. -/
theorem winProb_ae_eq_indicator {r : ℝ} {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} {i : ι} {b : ℝ} (hb : r ≤ b) (h0 : ∀ j, j ≠ i → μ j {y | β j y = b} = 0) :
    (fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i) =ᵐ[Measure.pi μ]
      {y | ∀ j, j ≠ i → β j (y j) < b}.indicator fun _ => 1 := by
  have hne : ∀ᵐ y ∂(Measure.pi μ), ∀ j, j ≠ i → β j (y j) ≠ b := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun y h => absurd hj h
    · exact (ae_pi_of_ae (measure_eq_zero_iff_ae_notMem.1 (h0 j hj))).mono fun y hy _ => hy
  filter_upwards [hne] with y hy
  by_cases h : ∀ j, j ≠ i → β j (y j) < b
  · rw [Set.indicator_of_mem (show y ∈ {y | ∀ j, j ≠ i → β j (y j) < b} from h)]
    refine winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact h j hj
  · rw [Set.indicator_of_notMem (show y ∉ {y | ∀ j, j ≠ i → β j (y j) < b} from h)]
    push Not at h
    obtain ⟨j, hj, hle⟩ := h
    refine winProb_of_lt (j := j) ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact lt_of_le_of_ne hle (hy j hj).symm

/-- If ties have probability zero, a bid `b ≥ r` wins with probability
`∏_{j ≠ i} Prob[β_j(X_j) < b]`. -/
theorem winChance_eq_prod {r : ℝ} {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ} (hb : r ≤ b)
    (h0 : ∀ j, j ≠ i → μ j {y | β j y = b} = 0) :
    winChance r μ β i b = ∏ j ∈ Finset.univ.erase i, (μ j).real {y | β j y < b} := by
  have hset : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} =
      Set.univ.pi fun j => if j = i then Set.univ else {y | β j y < b} := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i <;> simp [hj]
  have hm : NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} (Measure.pi μ) := by
    have : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} =
        ⋂ j, ⋂ _ : j ≠ i, (fun y : ι → ℝ => β j (y j)) ⁻¹' Set.Iio b := by ext y; simp
    rw [this]
    exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
      ((hβ j).comp_quasiMeasurePreserving
        (measurePreserving_eval μ j).quasiMeasurePreserving).nullMeasurableSet_preimage
        measurableSet_Iio
  unfold winChance
  rw [integral_congr_ae (winProb_ae_eq_indicator hb h0), integral_indicator₀ hm,
    setIntegral_const, smul_eq_mul, mul_one, hset, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rfl

/-- **p. 14** (Krishna): if the others follow the increasing strategy `β`, the bid `β(z)` wins with
probability `G(z) = F(z)^{N-1}`, the probability that all other values are below `z`. -/
theorem winChance_symmetric {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hr : r ≤ β z) :
    winChance r (fun _ => D.law) (fun _ => β) i (β z) = D.F z ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => aemeasurable_of_monotoneOn hβ.monotoneOn) hr
    fun _ _ => law_eq_zero_of_strictMonoOn hβ _]
  simp only [law_lt_of_strictMonoOn hβ hz, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- If the others follow a strictly increasing strategy, any bid `b ≥ r` wins with probability
`Prob[β(X) < b]^{N-1}`. -/
theorem winChance_symmetric' {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b) :
    winChance r (fun _ => D.law) (fun _ => β) i b =
      D.law.real {y | β y < b} ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => aemeasurable_of_monotoneOn hβ.monotoneOn) hr
    fun _ _ => law_eq_zero_of_strictMonoOn hβ _]
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- A bid above all bids `β(y)` wins for sure. -/
theorem winChance_of_forall_lt {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b)
    (hb : ∀ y ∈ openSupport D.ω, β y < b) :
    winChance r (fun _ => D.law) (fun _ => β) i b = 1 := by
  have := D.isProbabilityMeasure_law
  have h : D.law.real {y | β y < b} = 1 := by
    rw [← probReal_univ (μ := D.law)]
    refine measureReal_congr ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    exact propext ⟨fun _ => trivial, fun _ => hb y hy⟩
  rw [winChance_symmetric' hβ i hr, h, one_pow]

/-- **p. 14** (Krishna): a higher bid wins with a higher probability. -/
theorem winChance_mono {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) :
    Monotone (winChance r (fun _ => D.law) (fun _ => β) i) := by
  have := D.isProbabilityMeasure_law
  intro a b hab
  rcases lt_or_ge a r with ha | ha
  · rw [winChance_of_lt_reserve _ _ i ha]
    exact integral_nonneg fun y => winProb_nonneg _ _ _
  · rw [winChance_symmetric' hβ i ha, winChance_symmetric' hβ i (ha.trans hab)]
    exact pow_le_pow_left₀ measureReal_nonneg
      (measureReal_mono fun y (hy : β y < a) => hy.trans_le hab) _

/-! ### Interim payoffs -/

namespace Format

variable (A : Format ι)

/-- **The private values model** (Krishna, pp. 3, 12): the game of incomplete information in which
each bidder knows his own value `x_i` only, and gets the payoff of the auction `A`. The values can
have any joint distribution. -/
noncomputable def game (S : SignalStructure fun _ : ι => ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ) where
  signals := S
  payoff i b x := A.payoff b i (x i)

/-- The expected profit of bidder `i` with value `x` from the bid `b`, if the values are independent
with laws `μ_j` and the others follow `β_j`. The integrand does not depend on `y_i`. -/
noncomputable def interimPayoff (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, A.payoff (Function.update (fun j => β j (y j)) i b) i x ∂(Measure.pi μ)

/-- The expected payment of bidder `i` from the bid `b`, if the values are independent with laws
`μ_j` and the others follow `β_j`. -/
noncomputable def interimPayment (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  ∫ y, A.payment (Function.update (fun j => β j (y j)) i b) i ∂(Measure.pi μ)

variable {A}

/-- Given his own value, a bidder believes that the others' values have their prior laws. -/
theorem measurePreserving_indepPost_ne {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {i j : ι} (hj : j ≠ i) (x : ℝ) :
    MeasurePreserving (fun y : ι → ℝ => y j) (indepPost μ i x) (μ j) := by
  refine ⟨measurable_pi_apply j, ?_⟩
  rw [indepPost_apply, Measure.map_map (measurable_pi_apply j) measurable_update_left]
  have : ((fun y : ι → ℝ => y j) ∘ fun y => Function.update y i x) = fun y => y j := by
    funext y; exact Function.update_of_ne hj _ _
  rw [this]
  exact (measurePreserving_eval μ j).map_eq

/-- The interim payoff does not change if the others' strategies change with probability zero. -/
theorem interim_congr {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β β' : ι → ℝ → ℝ} (hae : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t) (i : ι) (x b : ℝ) :
    (A.game (SignalStructure.indep μ)).interim β i x b =
      (A.game (SignalStructure.indep μ)).interim β' i x b := by
  have hall : ∀ᵐ y ∂(indepPost μ i x), ∀ j, j ≠ i → β j (y j) = β' j (y j) := by
    rw [ae_all_iff]
    intro j
    by_cases h : j = i
    · exact Filter.Eventually.of_forall fun y h' => absurd h h'
    · exact ((measurePreserving_indepPost_ne h x).quasiMeasurePreserving.ae (hae j)).mono
        fun y hy _ => hy
  refine integral_congr_ae ?_
  filter_upwards [hall] with y hy
  have : Function.update (playAt β y) i b = Function.update (playAt β' y) i b := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hy j h
  simp only [IncompleteGame.devPayoff, this]

/-- With independent values, the interim payoff in the game is an integral over the others'
values. -/
theorem interim_eq_interimPayoff (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : ι) (x b : ℝ) :
    (A.game (SignalStructure.indep μ)).interim β i x b = A.interimPayoff μ β i x b := by
  obtain ⟨β', hm', hae⟩ : ∃ β' : ι → ℝ → ℝ, (∀ j, Measurable (β' j)) ∧
      ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t :=
    ⟨fun j => (hβ j).mk (β j), fun j => (hβ j).measurable_mk, fun j => (hβ j).ae_eq_mk⟩
  have h0 : Measurable fun y : ι → ℝ => (fun j => β' j (y j) : ι → ℝ) :=
    measurable_pi_iff.2 fun j => (hm' j).comp (measurable_pi_apply j)
  have hplay : Measurable fun y : ι → ℝ => Function.update (fun j => β' j (y j)) i b :=
    measurable_update_left.comp h0
  have hi : Measurable fun y : ι → ℝ => y i := measurable_pi_apply i
  have hu := (hA.payoff i).comp (hplay.prodMk hi)
  have h2 := IncompleteGame.interim_indep μ (fun i b x => A.payoff b i (x i)) β' i x b hu
  rw [interim_congr hae]
  refine h2.trans (integral_congr_ae ?_)
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (hae j)
  filter_upwards [hall] with y hy
  have : playAt β' y = fun j => β j (y j) := funext fun j => (hy j).symm
  rw [Function.update_self, this]

/-- Expected payments that are bounded by a constant, whatever the rivals bid, are integrable. -/
theorem integrable_payment (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : ι) (b : ℝ) {C : ℝ} (hC : ∀ a, a i = b → |A.payment a i| ≤ C) :
    Integrable (fun y => A.payment (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ) :=
  Integrable.of_bound
    ((hA.payment i).comp_aemeasurable (aemeasurable_bids hβ i b)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ => hC _ (Function.update_self _ _ _))

/-- **Expected profit** is value times the probability of winning less the expected payment. -/
theorem interimPayoff_eq {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ}
    (hp : Integrable (fun y => A.payment (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ)) (x : ℝ) :
    A.interimPayoff μ β i x b =
      winChance A.reserve μ β i b * x - A.interimPayment μ β i b := by
  have hw : Integrable (fun y : ι → ℝ =>
      winProb A.reserve (Function.update (fun j => β j (y j)) i b) i) (Measure.pi μ) :=
    Integrable.of_bound ((measurable_winProb _ i).comp_aemeasurable
      (aemeasurable_bids hβ i b)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
        exact winProb_le_one _ _ _)
  unfold interimPayoff interimPayment winChance
  simp only [payoff_eq]
  rw [integral_sub (hw.mul_const x) hp, integral_mul_const]

/-! ### Symmetric equilibrium -/

variable (A) in
/-- **Symmetric equilibrium** (Krishna, p. 12): the values are independent draws from the
distribution `D`, and all bidders following `β : [0, ω] → ℝ` is a Bayesian-Nash equilibrium. At
every value `x ∈ [0, ω]` the bid `β(x)` is optimal against *all* alternative bids. -/
def IsSymmetricEq (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  (A.game (iidSignals ι D)).IsBNEOn (fun _ => closedSupport D.ω) fun _ => β

/-- A strategy is a symmetric equilibrium iff `β(x)` maximizes the expected profit, as an integral
over the others' values, over all bids `b`. -/
theorem isSymmetricEq_iff (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) :
    A.IsSymmetricEq D β ↔ ∀ i, ∀ x ∈ closedSupport D.ω, ∀ b,
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
  have := D.isProbabilityMeasure_law
  have h : ∀ i x b, (A.game (iidSignals ι D)).interim (fun _ => β) i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    interim_eq_interimPayoff hA (fun _ => hβ) i x b
  simp only [IsSymmetricEq, IncompleteGame.IsBNEOn, h]

/-- Being a symmetric equilibrium depends only on the strategy on `[0, ω]`. -/
theorem IsSymmetricEq.congr (hA : A.IsMeasurable) {D : ValueDist} {β β' : ℝ → ℝ}
    (h : A.IsSymmetricEq D β) (hβ : AEMeasurable β D.law)
    (heq : Set.EqOn β β' (closedSupport D.ω)) : A.IsSymmetricEq D β' := by
  have := D.isProbabilityMeasure_law
  have hae : β =ᵐ[D.law] β' :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_closedSupport _ hx)
  have hpay : ∀ (i : ι) x b, A.interimPayoff (fun _ => D.law) (fun _ => β') i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := by
    intro i x b
    have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
    refine integral_congr_ae (hall.mono fun y hy => ?_)
    simp only [hy]
  rw [isSymmetricEq_iff hA (hβ.congr hae)]
  rw [isSymmetricEq_iff hA hβ] at h
  intro i x hx b
  rw [hpay, hpay, ← heq hx]
  exact h i x hx b

/-! ### Revenue and efficiency -/

variable (A) in
/-- **Revenue** (Krishna, §1.4, p. 5): the expected selling price, or more generally the expected
sum of the bidders' payments, if the values are independent with laws `μ_j` and the bidders follow
`β_j`. -/
noncomputable def expRevenue (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) : ℝ :=
  ∫ y, A.revenueAt (fun j => β j (y j)) ∂(Measure.pi μ)

/-- The ex ante expected payment of bidder `i` is the expectation of his interim expected payment
over his own value. -/
theorem integral_payment_eq (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι)
    (hp : Integrable (fun y => A.payment (fun j => β j (y j)) i) (Measure.pi μ)) :
    Integrable (fun x => A.interimPayment μ β i (β i x)) (μ i) ∧
      ∫ y, A.payment (fun j => β j (y j)) i ∂(Measure.pi μ) =
        ∫ x, A.interimPayment μ β i (β i x) ∂(μ i) := by
  set β' : ι → ℝ → ℝ := fun j => (hβ j).mk (β j)
  have hm' : ∀ j, Measurable (β' j) := fun j => (hβ j).measurable_mk
  have hae : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t := fun j => (hβ j).ae_eq_mk
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (hae j)
  have hh : Measurable fun y : ι → ℝ => A.payment (fun j => β' j (y j)) i :=
    (hA.payment i).comp (measurable_pi_iff.2 fun j => (hm' j).comp (measurable_pi_apply j))
  have h1 : (fun y : ι → ℝ => A.payment (fun j => β j (y j)) i) =ᵐ[Measure.pi μ]
      fun y => A.payment (fun j => β' j (y j)) i := by
    filter_upwards [hall] with y hy
    simp only [hy]
  have h2 := (isPosterior_indepPost μ i).integral_eq (hp.congr h1)
  rw [(measurePreserving_eval μ i).map_eq] at h2
  have h3 : (fun t => ∫ y, A.payment (fun j => β' j (y j)) i ∂(indepPost μ i t)) =ᵐ[μ i]
      fun x => A.interimPayment μ β i (β i x) := by
    filter_upwards [hae i] with t ht
    rw [indepPost_apply, integral_map measurable_update_left.aemeasurable hh.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    have : (fun j => β' j (Function.update y i t j)) =
        Function.update (fun j => β j (y j)) i (β i t) := by
      funext j
      by_cases h : j = i
      · subst h; simp [ht]
      · rw [Function.update_of_ne h, Function.update_of_ne h, hy j]
    rw [this]
  exact ⟨h2.1.congr h3, by rw [integral_congr_ae h1, h2.2, integral_congr_ae h3]⟩

/-- The expected revenue is the sum over the bidders of their ex ante expected payments. -/
theorem expRevenue_eq_sum (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (hp : ∀ i, Integrable (fun y => A.payment (fun j => β j (y j)) i) (Measure.pi μ)) :
    A.expRevenue μ β = ∑ i, ∫ x, A.interimPayment μ β i (β i x) ∂(μ i) := by
  unfold expRevenue revenueAt
  rw [integral_finsetSum _ fun i _ => hp i]
  exact Finset.sum_congr rfl fun i _ => (integral_payment_eq hA hβ i (hp i)).2

omit [DecidableEq ι] in
variable (A) in
/-- **Efficiency** (Krishna, §1.4, p. 5): almost surely the object ends up in the hands of a bidder
who values it the most ex post. -/
def IsEfficient (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(Measure.pi μ), IsEfficientAt A.reserve (fun j => β j (x j)) x

omit [DecidableEq ι] in
/-- A symmetric strategy that is strictly increasing on the support and always reaches the reserve
price allocates the object efficiently. -/
theorem isEfficient_of_strictMonoOn [Nonempty ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (hr : ∀ x ∈ openSupport D.ω, A.reserve ≤ β x) :
    A.IsEfficient (fun _ => D.law) fun _ => β := by
  have := D.isProbabilityMeasure_law
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : ι => D.law), ∀ i, x i ∈ openSupport D.ω :=
    ae_all_iff.2 fun i => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport
  filter_upwards [hall] with x hx
  refine ⟨⟨Classical.arbitrary ι, hr _ (hx _)⟩, fun i hi j => ?_⟩
  have := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
  exact (hβ.le_iff_le (openSupport_subset_closedSupport _ (hx j))
    (openSupport_subset_closedSupport _ (hx i))).1 this

end Format

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The highest value of the rivals and its conditional mean

Krishna, *Auction Theory*, §2.2-§2.3 (pp. 13-16). `Y₁` is the highest of `m = N - 1` independent
draws from `F`. Its distribution function is `G = F^m`.

* `highestDist D m`: the distribution of `Y₁` as a `ValueDist`, with the support `[0, ω]` of `F` and
  the density `g = m F^{m-1} f`. All results on `ValueDist` apply to it.
* The conditional mean `E[X | X < x]` of any value distribution is strictly increasing on `[0, ω]`,
  continuous, below `x`, and at most `E[X]`, which is its limit at `ω`.
* `firstPriceBid D N x = E[Y₁ | Y₁ < x]`, the strategy (2.4), and its properties.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

/-! ### Conditional means of a value distribution -/

/-- `F(x) E[X | X < x] = x F(x) - ∫₀ˣ F` also at `x = 0`. -/
theorem condMean_F_mul (D : ValueDist) {x : ℝ} (hx : 0 ≤ x) :
    D.F x * D.condMeanBelow x = x * D.F x - ∫ t in (0 : ℝ)..x, D.F t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [D.F_zero]
  · exact (D.equation_A_2 h).2

/-- The conditional mean is `0` at `x ≤ 0`, where the condition has probability zero. -/
theorem condMean_of_nonpos (D : ValueDist) {x : ℝ} (hx : x ≤ 0) : D.condMeanBelow x = 0 := by
  rw [condMeanBelow, D.F_eq_zero hx, div_zero, zero_mul]

theorem condMean_nonneg (D : ValueDist) (x : ℝ) : 0 ≤ D.condMeanBelow x := by
  rcases le_or_gt x 0 with h | h
  · rw [condMean_of_nonpos D h]
  · exact (D.condMeanBelow_mem_Ioo h).1.le

/-- `x (F(y) - F(x)) ≤ F(y) E[X | X < y] - F(x) E[X | X < x]` for `0 ≤ x ≤ y`. -/
theorem condMean_increment (D : ValueDist) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (D.F y - D.F x) ≤ D.F y * D.condMeanBelow y - D.F x * D.condMeanBelow x := by
  have hi : ∀ a b, IntervalIntegrable D.F volume a b :=
    fun a b => D.F_continuous.intervalIntegrable a b
  have h1 : ∫ t in x..y, D.F t ≤ ∫ _ in x..y, D.F y :=
    intervalIntegral.integral_mono_on hxy (hi x y) intervalIntegrable_const
      fun t ht => D.F_mono ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
  rw [condMean_F_mul D (hx.trans hxy), condMean_F_mul D hx]
  nlinarith

/-- `E[X | X < x]` is nondecreasing on the whole real line. -/
theorem condMean_monotone (D : ValueDist) : Monotone D.condMeanBelow := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [condMean_of_nonpos D hx]; exact condMean_nonneg D y
  · have h1 := condMean_increment D hx.le hxy
    have h2 := (D.condMeanBelow_mem_Ioo hx).2
    have hy := D.F_pos (hx.trans_le hxy)
    have h3 := D.F_mono hxy
    refine le_of_mul_le_mul_left ?_ hy
    nlinarith

/-- `E[X | X < x]` is strictly increasing on the support `[0, ω]`. -/
theorem condMean_strictMonoOn (D : ValueDist) :
    StrictMonoOn D.condMeanBelow (closedSupport D.ω) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · rw [condMean_of_nonpos D h.symm.le]
    exact (D.condMeanBelow_mem_Ioo (hx.1.trans_lt hxy)).1
  · have h1 := condMean_increment D hx.1 hxy.le
    have h2 := (D.condMeanBelow_mem_Ioo h).2
    have hF := D.F_pos (h.trans hxy)
    have h3 := D.F_strictMonoOn hx hy hxy
    refine lt_of_mul_lt_mul_left ?_ hF.le
    nlinarith

/-- `E[X | X < x]` is continuous on the whole real line. -/
theorem condMean_continuous (D : ValueDist) : Continuous D.condMeanBelow := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy x 0 with hx | hx | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using (condMean_of_nonpos D (le_of_lt hy)).symm
  · subst hx
    rw [ContinuousAt, condMean_of_nonpos D le_rfl]
    refine squeeze_zero (condMean_nonneg D) (g := fun y => |y|) (fun y => ?_) ?_
    · rcases le_or_gt y 0 with h | h
      · rw [condMean_of_nonpos D h]; exact abs_nonneg y
      · exact (D.condMeanBelow_mem_Ioo h).2.le.trans (le_abs_self y)
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · have hc : ContinuousAt (fun y => 1 / D.F y * ∫ t in (0 : ℝ)..y, t * D.f t) x :=
      (continuousAt_const.div D.F_continuous.continuousAt (D.F_pos hx).ne').mul
        (intervalIntegral.continuous_primitive (D.intervalIntegrable_id_mul_f) 0).continuousAt
    exact hc

/-- `E[X | X < x]` as an integral over the event `X < x`. -/
theorem condMean_mul_eq_setIntegral (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.F x * D.condMeanBelow x = ∫ t in Set.Iio x, t ∂D.law := by
  rw [D.F_mul_condMeanBelow hx, D.setIntegral_law_Iio (fun t => t) hx.le]

/-- **p. 17** (Krishna): `E[X | X < x] ≤ E[X]`, strictly if `x < ω`. -/
theorem condMean_lt_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) {x : ℝ}
    (hx : (x : EReal) < D.ω) : D.condMeanBelow x < D.mean := by
  have := D.isProbabilityMeasure_law
  have hmean : 0 < D.mean := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun y hy => hy.1.le) hD).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (μ := D.law)
      (show openSupport D.ω ⊆ Function.support fun y : ℝ => y from fun y hy => hy.1.ne'))
    rw [(prob_compl_eq_zero_iff (measurableSet_openSupport D.ω)).1 D.ae_mem_openSupport]
    exact one_pos
  rcases le_or_gt x 0 with h | h
  · rwa [condMean_of_nonpos D h]
  · have h1 := condMean_mul_eq_setIntegral D h
    have h2 : D.mean = (∫ t in Set.Iio x, t ∂D.law) + ∫ t in (Set.Iio x)ᶜ, t ∂D.law :=
      (integral_add_compl measurableSet_Iio hD).symm
    have h3 : x * (1 - D.F x) ≤ ∫ t in (Set.Iio x)ᶜ, t ∂D.law := by
      have h4 : ∫ _ in (Set.Iio x)ᶜ, x ∂D.law ≤ ∫ t in (Set.Iio x)ᶜ, t ∂D.law :=
        setIntegral_mono_on (integrable_const x).integrableOn hD.integrableOn
          measurableSet_Iio.compl fun t ht => not_lt.1 ht
      rwa [setIntegral_const, Set.compl_Iio, law_real_Ici, smul_eq_mul, mul_comm,
        ← Set.compl_Iio] at h4
    have h5 := (D.condMeanBelow_mem_Ioo h).2
    have h6 := D.one_sub_F_pos hx
    nlinarith

/-- `E[X | X < x] ≤ E[X]` for all `x`. -/
theorem condMean_le_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) (x : ℝ) :
    D.condMeanBelow x ≤ D.mean := by
  rcases lt_or_ge (x : EReal) D.ω with h | h
  · exact (condMean_lt_mean D hD h).le
  · have hx : 0 < x := by exact_mod_cast D.ω_pos.trans_le h
    have h1 := condMean_mul_eq_setIntegral D hx
    rw [D.F_eq_one h, one_mul] at h1
    rw [h1, mean]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).le
    filter_upwards [D.ae_mem_openSupport] with t ht hn
    exact absurd (EReal.coe_lt_coe_iff.1 (ht.2.trans_le h)) hn

/-- `E[X | X < x] → E[X]` as `x → ∞`. -/
theorem condMean_tendsto_mean (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    Tendsto D.condMeanBelow atTop (𝓝 D.mean) := by
  have h1 : Tendsto (fun x : ℝ => ∫ t in Set.Iio x, t ∂D.law) atTop (𝓝 D.mean) :=
    (aecover_Iio tendsto_id).integral_tendsto_of_countably_generated hD
  have h2 := h1.div D.F_tendsto_atTop one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Pi.div_apply, ← condMean_mul_eq_setIntegral D hx, mul_div_cancel_left₀ _ (D.F_pos hx).ne']

/-! ### The distribution of the highest of `m` draws -/

theorem highestPDF_integrable (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (highestPDF D m) ∧ ∫ y, highestPDF D m y = 1 := by
  have := D.isProbabilityMeasure_law
  have hp := isProbabilityMeasure_orderStatLaw D.law m 1
  have h1 : ∫⁻ y, ENNReal.ofReal (highestPDF D m y) = 1 := by
    have := hp.measure_univ
    rwa [claim_C_c D hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hae : 0 ≤ᵐ[volume] highestPDF D m := Eventually.of_forall (highestPDF_nonneg D m)
  have hmeas := (measurable_highestPDF D m).aestronglyMeasurable (μ := volume)
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hae, h1]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hae hmeas, h1, ENNReal.toReal_one]

/-- **p. 13** (Krishna): the distribution of `Y₁^{(m)}`, the highest of `m ≥ 1` independent draws
from `F`. It has the same support `[0, ω]`, and the density `g = m F^{m-1} f`. -/
noncomputable def highestDist (D : ValueDist) (m : ℕ) (hm : 1 ≤ m) : ValueDist where
  ω := D.ω
  f := highestPDF D m
  ω_pos := D.ω_pos
  f_nonneg := highestPDF_nonneg D m
  f_pos x h0 h1 := mul_pos (mul_pos (by exact_mod_cast hm) (pow_pos (D.F_pos h0) _))
    (D.f_pos x h0 h1)
  f_zero x hx := by rw [highestPDF, D.f_zero x hx, mul_zero]
  f_cont := (continuousOn_const.mul (D.F_continuous.continuousOn.pow _)).mul D.f_cont
  f_int := (highestPDF_integrable D hm).1
  f_one := (highestPDF_integrable D hm).2

/-- The law of `Y₁^{(m)}`. -/
theorem highestDist_law (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    (highestDist D m hm).law = orderStatLaw D.law m 1 := (claim_C_c D hm).symm

/-- **p. 13** (Krishna): the distribution function of `Y₁^{(m)}` is `G(y) = F(y)^m`. -/
theorem highestDist_F (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (highestDist D m hm).F y = D.F y ^ m := by
  have := D.isProbabilityMeasure_law
  rw [F_eq_measureReal, highestDist_law, D.F_eq_measureReal, ← orderStatCDF_one D.law hm,
    orderStatCDF]

/-- If `E[X] < ∞` then `E[Y₁] < ∞`. -/
theorem highestDist_integrable (D : ValueDist) (hD : Integrable (fun x => x) D.law) {m : ℕ}
    (hm : 1 ≤ m) : Integrable (fun x => x) (highestDist D m hm).law := by
  have := D.isProbabilityMeasure_law
  rw [highestDist_law, orderStatLaw]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_orderStat 1).aemeasurable).2 (integrable_orderStat hD 1)

/-- The highest of one draw is that draw. -/
theorem highestDist_one_law (D : ValueDist) : (highestDist D 1 le_rfl).law = D.law := by
  refine law_eq_of_F_eq (funext fun y => ?_)
  rw [highestDist_F, pow_one]

/-! ### The strategy (2.4) -/

/-- **(2.4)** (Krishna, p. 15): `β^I(x) = E[Y₁ | Y₁ < x]`, where `Y₁` is the highest of `N - 1`
independently drawn values. The conditional expectation is the integral against the conditional
law; it is `0` if `x ≤ 0`, where the condition has probability zero. -/
noncomputable def firstPriceBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x))

theorem firstPriceBid_eq_condMean (D : ValueDist) {N : ℕ} (hN : 1 ≤ N - 1) (x : ℝ) :
    firstPriceBid D N x = (highestDist D (N - 1) hN).condMeanBelow x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [condMeanBelow_eq_cond _ hx, highestDist_law]; rfl
  · have h : (highestDist D (N - 1) hN).law (Set.Iio x) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (by
        rw [law_Iic, F_eq_zero _ hx.le, ENNReal.ofReal_zero])
    rw [condMean_of_nonpos _ hx.le, firstPriceBid, ← highestDist_law D hN,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h, integral_zero_measure]

/-- **p. 15** (Krishna): `β(x) = (1/G(x)) ∫₀ˣ y g(y) dy`. -/
theorem firstPriceBid_eq_integral (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    firstPriceBid D N x =
      1 / D.F x ^ (N - 1) * ∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y := by
  rw [firstPriceBid_eq_condMean D (by omega), condMeanBelow, highestDist_F]; rfl

/-- **p. 16** (Krishna): the equilibrium bid can be written `β(x) = x - ∫₀ˣ G(y)/G(x) dy` for
`x > 0`, where `G = F^{N-1}`. -/
theorem firstPriceBid_eq_sub (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    firstPriceBid D N x = x - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) / D.F x ^ (N - 1) := by
  rw [firstPriceBid_eq_condMean D (by omega), condMeanBelow_eq _ hx]
  simp only [highestDist_F]

/-- `G(x) β(x) = x G(x) - ∫₀ˣ G(y) dy`, the integration by parts on p. 15. -/
theorem firstPriceBid_F_mul (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    D.F x ^ (N - 1) * firstPriceBid D N x =
      x * D.F x ^ (N - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) := by
  have hm : 1 ≤ N - 1 := by omega
  have h := condMean_F_mul (highestDist D (N - 1) hm) hx
  simp only [highestDist_F] at h
  rw [firstPriceBid_eq_condMean D hm, h]

/-- **p. 14** (Krishna): `β(0) = 0`. -/
theorem firstPriceBid_of_nonpos (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≤ 0) :
    firstPriceBid D N x = 0 := by
  rw [firstPriceBid_eq_condMean D (by omega), condMean_of_nonpos _ hx]

theorem firstPriceBid_nonneg (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    0 ≤ firstPriceBid D N x := by
  rw [firstPriceBid_eq_condMean D (by omega)]; exact condMean_nonneg _ x

/-- **p. 16** (Krishna): the bid is positive and less than the value. -/
theorem firstPriceBid_mem_Ioo (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    firstPriceBid D N x ∈ Set.Ioo 0 x := by
  rw [firstPriceBid_eq_condMean D (by omega)]; exact condMeanBelow_mem_Ioo _ hx

/-- **p. 15** (Krishna): `β` is increasing on `[0, ω]`. -/
theorem firstPriceBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (firstPriceBid D N) (closedSupport D.ω) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_strictMonoOn (highestDist D (N - 1) (by omega))

theorem firstPriceBid_monotone (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    Monotone (firstPriceBid D N) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_monotone _

/-- **p. 15** (Krishna): `β` is continuous. -/
theorem firstPriceBid_continuous (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    Continuous (firstPriceBid D N) := by
  have h : firstPriceBid D N = (highestDist D (N - 1) (by omega)).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D (by omega) x
  rw [h]
  exact condMean_continuous _

/-- `E[Y₁]` as the mean of `highestDist`. -/
theorem highestDist_mean (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) :
    (highestDist D m hm).mean = ∫ y, y ∂(orderStatLaw D.law m 1) := by
  rw [mean, highestDist_law]

/-- **p. 17** (Krishna): `β(x) = E[Y₁ | Y₁ < x] ≤ E[Y₁]` for all `x`, and the inequality is strict
if `x < ω`. The mean of `X` is assumed to be finite, as in §2.1. -/
theorem claim_2_i (D : ValueDist) (hD : Integrable (fun x => x) D.law) {N : ℕ} (hN : 2 ≤ N)
    (x : ℝ) :
    firstPriceBid D N x ≤ ∫ y, y ∂(orderStatLaw D.law (N - 1) 1) ∧
      ((x : EReal) < D.ω → firstPriceBid D N x < ∫ y, y ∂(orderStatLaw D.law (N - 1) 1)) := by
  have hm : 1 ≤ N - 1 := by omega
  rw [firstPriceBid_eq_condMean D hm, ← highestDist_mean D hm]
  exact ⟨condMean_le_mean _ (highestDist_integrable D hD hm) x,
    fun h => condMean_lt_mean _ (highestDist_integrable D hD hm) h⟩

/-- **p. 17** (Krishna): with two bidders `E[Y₁] = E[X]`. -/
theorem claim_2_j (D : ValueDist) : ∫ y, y ∂(orderStatLaw D.law (2 - 1) 1) = D.mean := by
  rw [← highestDist_law D (m := 2 - 1) le_rfl, highestDist_one_law, mean]

/-- As the value tends to infinity (when `ω = ∞`), or for a value of `ω` or more, the bid tends to
the unconditional expectation `E[Y₁]`. -/
theorem firstPriceBid_tendsto (D : ValueDist) (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) :
    Tendsto (firstPriceBid D N) atTop (𝓝 (∫ y, y ∂(orderStatLaw D.law (N - 1) 1))) := by
  have hm : 1 ≤ N - 1 := by omega
  have h : firstPriceBid D N = (highestDist D (N - 1) hm).condMeanBelow :=
    funext fun x => firstPriceBid_eq_condMean D hm x
  rw [h, ← highestDist_mean D hm]
  exact condMean_tendsto_mean _ (highestDist_integrable D hD hm)

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Second-price auctions

Krishna, *Auction Theory*, §2.2 (pp. 12-13).

* `secondPrice_payoff_self`, `secondPrice_payoff_le_self`: bidding one's value `v` yields
  `max(v - p, 0)`, where `p` is the larger of the reserve price and the highest competing bid, and
  no bid yields more. No assumption on the distribution of the values enters.
* `proposition_2_1`: with `N ≥ 2` bidders and nonnegative values and bids, bidding one's value is a
  dominant strategy in the sense of Appendix F, for any joint distribution of the values. That
  definition requires that bidding the value does strictly better than any other strategy at some
  values and competing bids, which uses `N ≥ 2`. It is the only dominant strategy and the only
  strategy that is always optimal (`proposition_2_1_unique`).
* `proposition_2_1_exPost`: truthful bidding is an ex post equilibrium for any joint distribution
  of the values and any reserve price; `proposition_2_1_symmetricEq` is the symmetric model.
* `equation_2_1`: the expected payment `m^II(x) = G(x) E[Y₁ | Y₁ < x]`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bidding one's value -/

/-- Bidding one's value `v` in a second-price auction yields `max(v - p, 0)`, where `p` is the
larger of the reserve price and the highest competing bid. In a tie the bidder is indifferent
between winning and losing. -/
theorem secondPrice_payoff_self [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (secondPrice ι r).payoff (Function.update b i v) i v =
      max (v - max r (highestRival b i)) 0 := by
  rw [secondPrice_payoff, highestRival_update]
  rcases lt_or_ge v r with h | h
  · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul,
      max_eq_right (sub_nonpos.2 (h.le.trans (le_max_left _ _)))]
  rcases lt_trichotomy (highestRival b i) v with h1 | h1 | h1
  · rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
      rw [Function.update_self, Function.update_of_ne hj]
      exact (highestRival_lt_iff b i v).1 h1 j hj, one_mul,
      max_eq_left (sub_nonneg.2 (max_le h h1.le))]
  · rw [h1, max_eq_right h, sub_self, mul_zero, max_self]
  · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj, ← hjb]; exact h1), zero_mul,
      max_eq_right (sub_nonpos.2 (h1.le.trans (le_max_right _ _)))]

/-- Whatever the competing bids, no bid `z` does better than bidding one's value `v`. -/
theorem secondPrice_payoff_le_self [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (secondPrice ι r).payoff (Function.update b i z) i v ≤
      (secondPrice ι r).payoff (Function.update b i v) i v := by
  rw [secondPrice_payoff_self, secondPrice_payoff, highestRival_update]
  have h0 := winProb_nonneg r (Function.update b i z) i
  have h1 := winProb_le_one r (Function.update b i z) i
  rcases le_total (v - max r (highestRival b i)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h h1).trans (le_max_left _ _)

/-- Any bid `z ≠ v`, with `z ≥ 0` and `v ≥ 0`, does strictly worse than bidding one's value `v` if
all others bid halfway between `z` and `v`. -/
theorem secondPrice_payoff_lt_self [Nontrivial ι] {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hne : z ≠ v) (i : ι) :
    (secondPrice ι 0).payoff (Function.update (fun _ => (z + v) / 2) i z) i v <
      (secondPrice ι 0).payoff (Function.update (fun _ => (z + v) / 2) i v) i v := by
  have hp : highestRival (fun _ : ι => (z + v) / 2) i = (z + v) / 2 :=
    (exists_highestRival_eq (fun _ : ι => (z + v) / 2) i).elim fun _ h => h.2
  rw [secondPrice_payoff_self, secondPrice_payoff, highestRival_update, hp,
    max_eq_right (by linarith)]
  obtain ⟨j, hj⟩ := exists_ne i
  rcases lt_or_gt_of_ne hne with h | h
  · rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj]; linarith), zero_mul]
    exact lt_max_of_lt_left (by linarith)
  · rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun k hk => by
      rw [Function.update_self, Function.update_of_ne hk]; linarith, one_mul]
    exact lt_max_of_lt_right (by linarith)

/-! ### Proposition 2.1 -/

/-- The game of a second-price auction without a reserve price in which the values lie in a set `V`
(such as `[0, ω]`) and the bids are nonnegative numbers, as on p. 12. The values can have any
joint distribution. -/
noncomputable def secondPriceGame {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => Set.Ici (0 : ℝ)) (fun _ : ι => V) where
  signals := S
  payoff i b x := (secondPrice ι 0).payoff (fun j => (b j : ℝ)) i (x i)

omit [Fintype ι] in
/-- The bids as real numbers after a change of one bid. -/
theorem coe_update (b : ι → Set.Ici (0 : ℝ)) (i : ι) (z : Set.Ici (0 : ℝ)) :
    (fun j => ((Function.update b i z j : Set.Ici (0 : ℝ)) : ℝ)) =
      Function.update (fun j => (b j : ℝ)) i (z : ℝ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- **Proposition 2.1** (Krishna, p. 13). In a second-price sealed-bid auction with at least two
bidders it is a weakly dominant strategy to bid one's value: for every other strategy it is at
least as good at all values and all competing bids, and strictly better at some. The values can
have any joint distribution (the remark after the proof), so neither independence nor symmetry
matters. -/
theorem proposition_2_1 [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (secondPriceGame S).IsDominantEq fun _ x => ⟨x, hV x.2⟩ := by
  intro i
  rw [IncompleteGame.isDominant_iff]
  refine ⟨fun x a b => ?_, fun α' hα' => ?_⟩
  · simp only [secondPriceGame, coe_update]
    exact secondPrice_payoff_le_self 0 _ i _ _
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hα'
    have hv : (0 : ℝ) ≤ t := hV t.2
    have hz : (0 : ℝ) ≤ α' t := (α' t).2
    have hne : ((α' t : Set.Ici (0 : ℝ)) : ℝ) ≠ t := fun h => ht (Subtype.ext h)
    refine ⟨fun _ => t, fun _ => ⟨((α' t : ℝ) + t) / 2, ?_⟩, ?_⟩
    · simp only [Set.mem_Ici]; linarith
    · simp only [secondPriceGame, coe_update]
      exact (secondPrice_payoff_lt_self hv hz hne i).ne

/-- Bidding one's value is the only strategy that is optimal at all values and competing bids, and
in particular the only dominant strategy. -/
theorem proposition_2_1_unique [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (i : ι) {α : V → Set.Ici (0 : ℝ)}
    (h : (secondPriceGame S).IsAlwaysOptimal i α) : α = fun x => ⟨x, hV x.2⟩ := by
  funext t
  by_contra ht
  have hv : (0 : ℝ) ≤ t := hV t.2
  have hz : (0 : ℝ) ≤ α t := (α t).2
  have hne : ((α t : Set.Ici (0 : ℝ)) : ℝ) ≠ t := fun h => ht (Subtype.ext h)
  have h1 := h (fun _ => t) (fun _ => ⟨((α t : ℝ) + t) / 2, by
    simp only [Set.mem_Ici]; linarith⟩) ⟨t, hv⟩
  simp only [secondPriceGame, coe_update] at h1
  exact absurd (secondPrice_payoff_lt_self hv hz hne i) (not_lt.2 h1)

/-- With one bidder, bidding one's value is not a dominant strategy in the sense of Appendix F: all
nonnegative bids win at the price `0`. This is why Proposition 2.1 needs `N ≥ 2`. -/
theorem proposition_2_1_one_bidder [Unique ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (hne : V.Nonempty) :
    ¬ (secondPriceGame S).IsDominantEq fun _ x => ⟨x, hV x.2⟩ := by
  intro h
  obtain ⟨t₀, ht₀⟩ := hne
  have h1 := (IncompleteGame.isDominant_iff.1 (h default)).2
    (fun x => ⟨x + 1, by have : (0 : ℝ) ≤ x := hV x.2; simp only [Set.mem_Ici]; linarith⟩)
    (fun h => by
      have := congrArg Subtype.val (congrFun h ⟨t₀, ht₀⟩)
      simp at this)
  obtain ⟨x, a, hxa⟩ := h1
  have hr : ∀ b : ι → ℝ, highestRival b default = highestRival (fun _ => 0) default := fun b => by
    unfold highestRival
    congr 1
    funext j
    exact absurd (Unique.eq_default j.1) j.2
  have hw : ∀ b : ι → ℝ, 0 ≤ b default → winProb 0 b default = 1 := fun b hb =>
    winProb_of_forall_lt hb fun j hj => absurd (Unique.eq_default j) hj
  have hv : (0 : ℝ) ≤ x default := hV (x default).2
  refine hxa ?_
  simp only [secondPriceGame, coe_update, secondPrice_payoff, highestRival_update]
  rw [hw _ (by rw [Function.update_self]; linarith), hw _ (by rwa [Function.update_self])]

/-- Truthful bidding is always optimal, for every reserve price, all real values and all real bids
(bids below the reserve price stand for staying out). -/
theorem proposition_2_1_reserve [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ)
    (i : ι) : ((secondPrice ι r).game S).IsAlwaysOptimal i fun x => x :=
  fun x a b => secondPrice_payoff_le_self r a i (x i) b

/-- In a second-price auction a bidder's profit is bounded, whatever the others do. -/
theorem abs_secondPrice_payoff_le [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    |(secondPrice ι r).payoff b i v| ≤ |v| + (|r| + |b i|) := by
  rw [secondPrice_payoff]
  by_cases h : i ∈ winners r b
  · have h1 := reserve_le_of_mem_winners h
    have h2 := highestRival_le_of_mem_winners h
    have h3 : |max r (highestRival b i)| ≤ |r| + |b i| := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [le_max_left r (highestRival b i), neg_abs_le r, abs_nonneg (b i)]
      · linarith [max_le h1 h2, le_abs_self (b i), abs_nonneg r]
    rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)).trans ?_
    exact (abs_sub _ _).trans (by linarith)
  · rw [winProb_of_notMem h, zero_mul, abs_zero]
    positivity

/-- Interim payoffs exist in a second-price auction, for all measurable strategies and all joint
distributions of the values. -/
theorem secondPrice_interimIntegrable [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ)
    {β : ι → ℝ → ℝ} (hβ : ∀ j, Measurable (β j)) :
    ((secondPrice ι r).game S).InterimIntegrable β := by
  intro i t b
  have hK := (S.post_spec i).markov
  have : IsProbabilityMeasure ((((secondPrice ι r).game S).post i) t) := hK.isProbabilityMeasure t
  have h0 : Measurable fun y : ι → ℝ => (fun j => β j (y j) : ι → ℝ) :=
    measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j)
  have hplay : Measurable fun y : ι → ℝ => Function.update (fun j => β j (y j)) i b :=
    measurable_update_left.comp h0
  have hi : Measurable fun y : ι → ℝ => y i := measurable_pi_apply i
  have hm := ((secondPrice_isMeasurable (ι := ι) r).payoff i).comp (hplay.prodMk hi)
  refine Integrable.of_bound (C := |t| + (|r| + |b|)) hm.aestronglyMeasurable ?_
  filter_upwards [(S.post_spec i).own t] with y hy
  have h := abs_secondPrice_payoff_le r (Function.update (fun j => β j (y j)) i b) i (y i)
  have e : |y i| = |t| := by rw [hy]
  rw [Function.update_self, e] at h
  exact h

/-- **Proposition 2.1**, consequence: whatever the joint distribution of the values and the reserve
price, truthful bidding is an ex post equilibrium, and in particular a Bayesian-Nash equilibrium,
against all real bids. -/
theorem proposition_2_1_exPost [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ) :
    ((secondPrice ι r).game S).IsExPost fun _ x => x :=
  (IncompleteGame.noRegret_of_isAlwaysOptimal fun i => proposition_2_1_reserve r S i).isExPost
    (secondPrice_interimIntegrable r S fun _ => measurable_id)

/-- **Proposition 2.1** in the symmetric model: `β^II(x) = x` is a symmetric equilibrium of the
second-price auction. -/
theorem proposition_2_1_symmetricEq [Nontrivial ι] (r : ℝ) (D : ValueDist) :
    (secondPrice ι r).IsSymmetricEq D fun x => x :=
  fun i t _ b => (proposition_2_1_exPost r (iidSignals ι D)).1 i t b

/-! ### The expected payment -/

/-- The highest of the rivals' values has the law of `Y₁^{(N-1)}`. -/
theorem map_highestRival (D : ValueDist) (i : ι) :
    (Measure.pi fun _ : ι => D.law).map (fun y => highestRival y i) =
      orderStatLaw D.law (Fintype.card ι - 1) 1 := by
  have := D.isProbabilityMeasure_law
  have h1 := (measurePreserving_own_others (fun _ : ι => D.law) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => D.law) i).measurable
  have h3 : (Measure.pi fun _ : ι => D.law).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => D.law := by
    have := congrArg (Measure.map Prod.snd) h1
    rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this
  have h4 : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← map_orderStat_pi (ι := {j // j ≠ i}) D.law (by simp) 1, ← h3,
    Measure.map_map (measurable_orderStat 1) h4]
  rfl

/-- **(2.1)** (Krishna, p. 13): when everybody bids his value in a second-price auction, the
expected payment of a bidder with value `x`, that is, the expectation over the others' values of
what he pays, ties included, is

`m^II(x) = Prob[Win] × E[second-highest value | x is the highest value] = G(x) E[Y₁ | Y₁ < x]`,

where `G = F^{N-1}` is the distribution function of the highest of the other `N - 1` values. -/
theorem equation_2_1 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
      D.F x ^ (Fintype.card ι - 1) *
        ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (Fintype.card ι - 1) 1)
          (Set.Iio x)) := by
  have := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have hpos : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, 0 ≤ y j :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law)
      (D.ae_mem_openSupport.mono fun y hy => hy.1.le)
  -- the payment is `Y₁` on the event `Y₁ < x`
  have h1 : (fun y : ι → ℝ => (secondPrice ι 0).payment (Function.update (fun j => y j) i x) i)
      =ᵐ[Measure.pi fun _ : ι => D.law]
        fun y => (Set.Iio x).indicator (fun t => t) (highestRival y i) := by
    filter_upwards [winProb_ae_eq_indicator (β := fun _ y => y) (μ := fun _ : ι => D.law) (i := i)
      hx (fun j _ => by simp), hpos] with y hy hy0
    rw [secondPrice_payment, hy, highestRival_update]
    have h0 : max 0 (highestRival (fun j => y j) i) = highestRival y i := by
      obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
      exact max_eq_right (hj ▸ hy0 j)
    rw [h0]
    by_cases h : highestRival y i < x
    · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → y j < x} from
        (highestRival_lt_iff y i x).1 h), Set.indicator_of_mem (Set.mem_Iio.2 h), one_mul]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → y j < x} from
        fun h' => h ((highestRival_lt_iff y i x).2 h')), zero_mul,
        Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio x from h)]
  unfold Format.interimPayment
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio x).indicator fun t => t) (measurable_highestRival i).aemeasurable
      (measurable_id.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival, integral_indicator measurableSet_Iio, ← highestDist_law D hN,
    ← highestDist_F D hN]
  rcases hx.eq_or_lt with h | h
  · rw [← h, ValueDist.F_zero, zero_mul]
    have h0 : (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (by
        rw [ValueDist.law_Iic, ValueDist.F_zero, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
  · rw [← condMean_mul_eq_setIntegral _ h, ValueDist.condMeanBelow_eq_cond _ hx]

/-- (2.1) in terms of the strategy (2.4): `m^II(x) = G(x) β^I(x)`. -/
theorem equation_2_1_bid [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
      D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x :=
  equation_2_1 D i hx

/-- The first factor in (2.1): with truthful bids, `Prob[Win] = G(x)`. -/
theorem equation_2_1_winChance (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    winChance 0 (fun _ => D.law) (fun _ y => y) i x = D.F x ^ (Fintype.card ι - 1) :=
  winChance_symmetric (β := fun y => y) (fun _ _ _ _ h => h) i hx hx.1

/-- The symmetric equilibrium of the second-price auction is efficient. -/
theorem secondPrice_isEfficient [Nonempty ι] (D : ValueDist) :
    (secondPrice ι 0).IsEfficient (fun _ => D.law) fun _ x => x :=
  Format.isEfficient_of_strictMonoOn (β := fun y => y) (fun _ _ _ _ h => h) fun _ hx => hx.1.le

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# First-price auctions

Krishna, *Auction Theory*, §2.3 (pp. 13-16). Values are independent draws from a distribution `F` on
`[0, ω]`, `ω = ∞` allowed, there are `N ≥ 2` bidders, and `G = F^{N-1}`.

* `firstPrice_interimPayoff`: the expected profit from the bid `b ≥ 0` is `Prob[Win] (x - b)`; if
  the others follow an increasing `β` and `b = β(z)` it is `G(z) (x - β(z))`.
* `proposition_2_2`: `β^I(x) = E[Y₁ | Y₁ < x]` is a symmetric equilibrium. The bid `β(x)` is optimal
  at every `x ∈ [0, ω]` against every real bid, including those outside the range of `β`.
* The derivation of `β` as a necessary condition: `equation_2_2`, `equation_2_3`, `claim_2_e`, and
  `proposition_2_2_unique`: every symmetric equilibrium that is strictly increasing on `[0, ω]`
  with nonnegative bids equals `β^I` there. Differentiability is not needed for uniqueness.
* `claim_2_g` is the loss from a wrong bid (Figure 2.1), `claim_2_h` the effect of the number of
  bidders on the shading `x - β(x)`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Expected profits -/

/-- **p. 14** (Krishna): the expected profit from the bid `b` is the probability of winning times
`x - b`. -/
theorem firstPrice_interimPayoff (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (firstPrice ι r).interimPayoff μ β i x b = winChance r μ β i b * (x - b) := by
  simp only [Format.interimPayoff, firstPrice_payoff, Function.update_self]
  exact integral_mul_const _ _

/-- **p. 14** (Krishna): if the others follow the increasing strategy `β`, the expected profit from
the bid `β(z) ≥ 0` is `G(z) (x - β(z))`. In the book's notation `z = β⁻¹(b)`. -/
theorem firstPrice_interimPayoff_symmetric {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (h0 : 0 ≤ β z) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      D.F z ^ (Fintype.card ι - 1) * (x - β z) := by
  rw [firstPrice_interimPayoff, winChance_symmetric hβ i hz h0]

/-- The expected profit from bidding `β^I(z)` with value `x`:
`G(z) (x - z) + ∫₀ᶻ G(y) dy` (Krishna, p. 15). -/
theorem firstPrice_profit_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    D.F z ^ (N - 1) * (x - firstPriceBid D N z) =
      D.F z ^ (N - 1) * (x - z) + ∫ y in (0 : ℝ)..z, D.F y ^ (N - 1) := by
  rw [mul_sub, firstPriceBid_F_mul D hN hz]; ring

/-- The loss from bidding `β^I(z)` instead of `β^I(x)` with value `x` is
`G(z) (z - x) - ∫ₓᶻ G(y) dy ≥ 0`, whether `z ≥ x` or `z ≤ x` (Krishna, p. 15). -/
theorem firstPrice_loss (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x z : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) :
    D.F x ^ (N - 1) * (x - firstPriceBid D N x) - D.F z ^ (N - 1) * (x - firstPriceBid D N z) =
        D.F z ^ (N - 1) * (z - x) - ∫ y in x..z, D.F y ^ (N - 1) ∧
      0 ≤ D.F z ^ (N - 1) * (z - x) - ∫ y in x..z, D.F y ^ (N - 1) := by
  have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hm : Monotone fun y => D.F y ^ (N - 1) := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  constructor
  · rw [firstPrice_profit_eq D hN x hx, firstPrice_profit_eq D hN x hz,
      ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 z)
        (hc.intervalIntegrable 0 x)]
    ring
  · rcases le_total x z with h | h
    · have := intervalIntegral.integral_mono_on h (hc.intervalIntegrable x z)
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith
    · have := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) (hc.intervalIntegrable z x)
        fun t ht => hm ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      nlinarith

/-! ### Proposition 2.2 -/

/-- The bids `β^I(z)`, `z ∈ [0, ω]`, and the bids above all of them are all the nonnegative
bids. -/
theorem firstPriceBid_cover (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∃ z ∈ closedSupport D.ω, firstPriceBid D N z = b) ∨
      ∀ y ∈ openSupport D.ω, firstPriceBid D N y < b := by
  by_cases h : ∀ y ∈ openSupport D.ω, firstPriceBid D N y < b
  · exact Or.inr h
  · push Not at h
    obtain ⟨y, hy, hle⟩ := h
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hy.1.le
      (firstPriceBid_continuous D hN).continuousOn
      (show b ∈ Set.Icc (firstPriceBid D N 0) (firstPriceBid D N y) from
        ⟨by rwa [firstPriceBid_of_nonpos D hN le_rfl], hle⟩)
    exact Or.inl ⟨z, ⟨hz.1, (EReal.coe_le_coe_iff.2 hz.2).trans hy.2.le⟩, hzb⟩

/-- **Proposition 2.2** (Krishna, p. 15). In a first-price auction with `N ≥ 2` bidders whose values
are independent draws from `F` on `[0, ω]`, the strategy

`β^I(x) = E[Y₁ | Y₁ < x]`,

where `Y₁` is the highest of `N - 1` independently drawn values, is a symmetric equilibrium: if the
others follow it, the bid `β^I(x)` maximizes the expected profit of a bidder with value `x` over all
bids, for every `x ∈ [0, ω]`. The mean of `F` need not be finite, and `ω` may be infinite. -/
theorem proposition_2_2 [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).IsSymmetricEq D (firstPriceBid D (Fintype.card ι)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone D hN).measurable.aemeasurable]
  intro i x hx b
  rw [firstPrice_interimPayoff_symmetric hβ i x hx (firstPriceBid_nonneg D hN x)]
  have hprofit : 0 ≤ D.F x ^ (Fintype.card ι - 1) *
      (x - firstPriceBid D (Fintype.card ι) x) := by
    rw [firstPrice_profit_eq D hN x hx.1, sub_self, mul_zero, zero_add]
    exact intervalIntegral.integral_nonneg hx.1 fun y _ => pow_nonneg (D.F_nonneg y) _
  have key : ∀ z, 0 ≤ z → D.F z ^ (Fintype.card ι - 1) *
      (x - firstPriceBid D (Fintype.card ι) z) ≤ D.F x ^ (Fintype.card ι - 1) *
        (x - firstPriceBid D (Fintype.card ι) x) := fun z hz => by
    have := firstPrice_loss D hN hx.1 hz
    linarith [this.1, this.2]
  rcases lt_or_ge b 0 with hb | hb
  · rwa [firstPrice_interimPayoff, winChance_of_lt_reserve _ _ i hb, zero_mul]
  rcases firstPriceBid_cover D hN hb with ⟨z, hz, rfl⟩ | habove
  · rw [firstPrice_interimPayoff_symmetric hβ i x hz hb]
    exact key z hz.1
  · -- `b` is above all bids: compare with `β(z)` as `z → ω`
    rw [firstPrice_interimPayoff, winChance_of_forall_lt hβ i hb habove, one_mul]
    have := upperEnd_neBot D.ω_pos
    have hlim : Tendsto (fun z => D.F z ^ (Fintype.card ι - 1) * (x - b)) (upperEnd D.ω)
        (𝓝 (x - b)) := by
      simpa using (D.F_tendsto_upperEnd.pow (Fintype.card ι - 1)).mul_const (x - b)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using D.ω_pos)] with z hz
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (D.F_nonneg z) _)) (key z hz.1.le)
    linarith [habove z hz]

/-- The equilibrium profit of a bidder with value `x` is `∫₀ˣ G(y) dy`. -/
theorem proposition_2_2_profit [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law)
      (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_interimPayoff_symmetric (firstPriceBid_strictMonoOn D hN) i x hx
    (firstPriceBid_nonneg D hN x), firstPrice_profit_eq D hN x hx.1, sub_self, mul_zero, zero_add]

omit [DecidableEq ι] in
/-- **p. 15** (Krishna): in equilibrium the bidder with the highest value wins, so the first-price
auction is efficient. -/
theorem firstPrice_isEfficient [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).IsEfficient (fun _ => D.law) fun _ => firstPriceBid D (Fintype.card ι) :=
  Format.isEfficient_of_strictMonoOn (firstPriceBid_strictMonoOn D Fintype.one_lt_card)
    fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x

/-! ### Remarks on optimal bids -/

/-- **p. 14** (Krishna): bidding one's value yields an expected profit of `0`, for any behaviour of
the others. -/
theorem claim_2_c (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x : ℝ) :
    (firstPrice ι 0).interimPayoff μ β i x x = 0 := by
  rw [firstPrice_interimPayoff, sub_self, mul_zero]

/-- **p. 14** (Krishna): "no bidder would bid an amount equal to his value". If the others follow an
increasing strategy with nonnegative bids, and a bidder with value `x` can win with positive
probability by some bid below `x`, then that bid is better than `x`. -/
theorem claim_2_c_strict {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (i : ι) {x z : ℝ} (hz : z ∈ closedSupport D.ω) (hz0 : 0 < z) (h0 : 0 ≤ β z) (hzx : β z < x) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x x <
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) := by
  rw [claim_2_c, firstPrice_interimPayoff_symmetric hβ i x hz h0]
  exact mul_pos (pow_pos (D.F_pos hz0) _) (sub_pos.2 hzx)

/-- **p. 14** (Krishna): it is never optimal to bid more than `β(ω)`. If `c` is an upper bound of
the others' bids and `b > c`, a slightly lower bid still wins for sure and costs less. -/
theorem claim_2_d {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι)
    (x : ℝ) {b c : ℝ} (hc : 0 ≤ c) (hbound : ∀ y ∈ openSupport D.ω, β y ≤ c) (hb : c < b) :
    ∃ b' < b, (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b <
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b' := by
  refine ⟨(b + c) / 2, by linarith, ?_⟩
  rw [firstPrice_interimPayoff, firstPrice_interimPayoff,
    winChance_of_forall_lt hβ i (hc.trans hb.le) fun y hy => (hbound y hy).trans_lt hb,
    winChance_of_forall_lt hβ i (by linarith) fun y hy => (hbound y hy).trans_lt (by linarith)]
  linarith

/-! ### The derivation: necessary conditions -/

/-- What an increasing symmetric equilibrium means for the function `G(z) (x - β(z))`. -/
theorem firstPrice_eq_condition [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) :
    D.F z ^ (Fintype.card ι - 1) * (x - β z) ≤ D.F x ^ (Fintype.card ι - 1) * (x - β x) := by
  have i : ι := Classical.arbitrary ι
  have h := (Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
    (aemeasurable_of_monotoneOn hβ.monotoneOn)).1 heq i x hx (β z)
  rwa [firstPrice_interimPayoff_symmetric hβ i x hz (h0 z hz),
    firstPrice_interimPayoff_symmetric hβ i x hx (h0 x hx)] at h

/-- In an increasing symmetric equilibrium nobody bids more than his value. -/
theorem firstPrice_eq_le [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx0 : 0 < x) : β x ≤ x := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have h := firstPrice_eq_condition hβ h0 heq hx
    (z := 0) ⟨le_rfl, by simpa using D.ω_pos.le⟩
  rw [D.F_zero, zero_pow hN, zero_mul] at h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (pow_pos (D.F_pos hx0) _))

/-- **p. 14** (Krishna): `β(0) = 0` in an increasing symmetric equilibrium. A bidder with value `0`
wins with probability zero whatever he bids in `[0, β(0)]`, so his own optimality does not give
this. It follows from the optimality of the bids at small positive values. -/
theorem claim_2_e [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) : β 0 = 0 := by
  have hz : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h0 0 hz)
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hpos : 0 < min ε c := lt_min hε hc.1
  have hm : min ε c ∈ closedSupport D.ω :=
    ⟨hpos.le, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans hc.2.le⟩
  have h1 := hβ hz hm hpos
  have h2 := firstPrice_eq_le hβ h0 heq hm hpos
  linarith [min_le_left ε c]

/-- The increments of the equilibrium profit `U(x) = G(x) (x - β(x))` lie between `G(x) (y - x)` and
`G(y) (y - x)`. -/
theorem firstPrice_eq_increment [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x y : ℝ} (hx : x ∈ closedSupport D.ω)
    (hy : y ∈ closedSupport D.ω) :
    D.F x ^ (Fintype.card ι - 1) * (y - x) ≤
      D.F y ^ (Fintype.card ι - 1) * (y - β y) - D.F x ^ (Fintype.card ι - 1) * (x - β x) := by
  have h := firstPrice_eq_condition hβ h0 heq hy hx
  nlinarith

/-- **p. 15** (Krishna), the derivation of (2.4), without assuming differentiability: a symmetric
equilibrium that is strictly increasing on `[0, ω]`, with nonnegative bids, equals
`β^I(x) = E[Y₁ | Y₁ < x]` at every `x ∈ [0, ω]`. -/
theorem proposition_2_2_unique [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) :
    Set.EqOn β (firstPriceBid D (Fintype.card ι)) (closedSupport D.ω) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set m := Fintype.card ι - 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hz : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hc : Continuous fun y => D.F y ^ m := D.F_continuous.pow _
  have hmono : Monotone fun y => D.F y ^ m := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  intro x hx
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, claim_2_e hβ h0 heq, firstPriceBid_of_nonpos D hN le_rfl]
  -- the profit `U` minus `∫₀ˣ G` is constant on `[0, x]`, because its derivative is `0`
  set W : ℝ → ℝ := fun y => D.F y ^ m * (y - β y) - ∫ t in (0 : ℝ)..y, D.F t ^ m with hW
  have hmem : ∀ y ∈ Set.Icc 0 x, y ∈ closedSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩
  have hbound : ∀ a ∈ Set.Icc 0 x, ∀ b ∈ Set.Icc 0 x, a ≤ b →
      |W b - W a| ≤ (D.F b ^ m - D.F a ^ m) * (b - a) := by
    intro a ha b hb hab
    have h1 := firstPrice_eq_increment hβ h0 heq (hmem a ha) (hmem b hb)
    have h2 := firstPrice_eq_increment hβ h0 heq (hmem b hb) (hmem a ha)
    have h3 := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := volume) (c := D.F a ^ m)) (hc.intervalIntegrable a b)
      fun t ht => hmono ht.1
    have h4 := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume) (c := D.F b ^ m)) fun t ht => hmono ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
    simp only [hW]
    rw [← hm] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith
  have hW0 : W 0 = 0 := by simp [hW, D.F_zero, hm0]
  have hWx : W x = 0 := by
    -- split `[0, x]` into `n` equal parts
    have hn : ∀ n : ℕ, 0 < n → |W x| ≤ x / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      set p : ℕ → ℝ := fun k => k * (x / n) with hp
      have hstep : ∀ k, p (k + 1) - p k = x / n := fun k => by simp only [hp]; push_cast; ring
      have hd : 0 < x / n := div_pos hx0 hn'
      have hpm : ∀ k ≤ n, p k ∈ Set.Icc 0 x := fun k hk => by
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
        refine ⟨by positivity, ?_⟩
        calc (k : ℝ) * (x / n) ≤ n * (x / n) := mul_le_mul_of_nonneg_right hk' hd.le
          _ = x := by field_simp
      have hpn : p n = x := by simp only [hp]; field_simp
      have hp0 : p 0 = 0 := by simp [hp]
      have hind : ∀ k ≤ n, |W (p k)| ≤ D.F (p k) ^ m * (x / n) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [hp0, hW0, abs_zero]
          exact mul_nonneg (pow_nonneg (D.F_nonneg _) _) hd.le
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hbound _ (hpm k (by omega)) _ (hpm (k + 1) hk) (by linarith [hstep k])
          rw [hstep k] at h2
          have h3 := abs_add_le (W (p (k + 1)) - W (p k)) (W (p k))
          rw [sub_add_cancel] at h3
          linarith
      have h1 := hind n le_rfl
      rw [hpn] at h1
      refine h1.trans (mul_le_of_le_one_left hd.le (pow_le_one₀ (D.F_nonneg x) (D.F_le_one x)))
    have hlim : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat x
    have := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hn)
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  have hG : 0 < D.F x ^ m := pow_pos (D.F_pos hx0) _
  have h1 := firstPrice_profit_eq D hN x hx.1
  rw [sub_self, mul_zero, zero_add, ← hm] at h1
  have h2 : D.F x ^ m * (x - β x) = D.F x ^ m * (x - firstPriceBid D (Fintype.card ι) x) := by
    rw [h1]; exact sub_eq_zero.1 hWx
  have h3 := mul_left_cancel₀ hG.ne' h2
  linarith

/-- The derivative of `G = F^{N-1}` is `g = (N-1) F^{N-2} f`, the density of `Y₁`. -/
theorem hasDerivAt_F_pow (D : ValueDist) (m : ℕ) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun y => D.F y ^ m) (highestPDF D m x) x := by
  simpa [highestPDF] using (D.hasDerivAt_F hx).fun_pow m

/-- **(2.2)** (Krishna, p. 14), the first-order condition. Suppose that the others follow the
increasing strategy `β`, that `β` is differentiable at `z ∈ (0, ω)` with `β'(z) ≠ 0`, and that the
bid `b = β(z)`, `z = β⁻¹(b)`, is optimal for a bidder with value `x`. Then

`g(β⁻¹(b)) / β'(β⁻¹(b)) (x - b) - G(β⁻¹(b)) = 0`,

and the left-hand side is the derivative at `b` of the expected profit `G(β⁻¹(b)) (x - b)`. Here
`β⁻¹` is any inverse of `β` on `(0, ω)`. -/
theorem equation_2_2 [Nontrivial ι] {D : ValueDist} {β γ : ℝ → ℝ} {β' : ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ y ∈ closedSupport D.ω, 0 ≤ β y)
    (hcont : ContinuousOn β (openSupport D.ω)) (hγ : ∀ y ∈ openSupport D.ω, γ (β y) = y)
    (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ openSupport D.ω) (hd : HasDerivAt β β' z) (hne : β' ≠ 0)
    (hopt : ∀ b, (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z)) :
    HasDerivAt (fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
        (highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
          D.F (γ (β z)) ^ (Fintype.card ι - 1)) (β z) ∧
      highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
        D.F (γ (β z)) ^ (Fintype.card ι - 1) = 0 := by
  have hopen := isOpen_openSupport D.ω
  have hsub := openSupport_subset_closedSupport D.ω
  -- `β` maps neighbourhoods of `z` to neighbourhoods of `β z`
  have himage : ∀ s ∈ 𝓝 z, β '' (s ∩ openSupport D.ω) ∈ 𝓝 (β z) := by
    intro s hs
    obtain ⟨a, c, hzac, hac⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (Filter.inter_mem hs (hopen.mem_nhds hz))
    obtain ⟨a', ha1, ha2⟩ := exists_between hzac.1
    obtain ⟨c', hc1, hc2⟩ := exists_between hzac.2
    have hIcc : Set.Icc a' c' ⊆ s ∩ openSupport D.ω := fun t ht =>
      hac ⟨ha1.trans_le ht.1, ht.2.trans_lt hc2⟩
    have hle : a' ≤ c' := (ha2.trans hc1).le
    have hiv := intermediate_value_Icc hle (hcont.mono fun t ht => (hIcc ht).2)
    refine mem_of_superset (Icc_mem_nhds ?_ ?_) (hiv.trans (Set.image_mono hIcc))
    · exact hβ (hsub (hIcc (Set.left_mem_Icc.2 hle)).2) (hsub hz) ha2
    · exact hβ (hsub hz) (hsub (hIcc (Set.right_mem_Icc.2 hle)).2) hc1
  have hγz := hγ z hz
  have hγcont : ContinuousAt γ (β z) := by
    intro s hs
    rw [hγz] at hs
    refine mem_map.2 (mem_of_superset (himage s hs) ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_preimage, hγ t ht.2]
    exact ht.1
  have hinv : ∀ᶠ b in 𝓝 (β z), β (γ b) = b ∧ γ b ∈ openSupport D.ω := by
    refine mem_of_superset (himage Set.univ univ_mem) ?_
    rintro _ ⟨t, ht, rfl⟩
    change β (γ (β t)) = β t ∧ γ (β t) ∈ openSupport D.ω
    rw [hγ t ht.2]
    exact ⟨rfl, ht.2⟩
  have hγd : HasDerivAt γ β'⁻¹ (β z) :=
    HasDerivAt.of_local_left_inverse hγcont (by rwa [hγz]) hne (hinv.mono fun b hb => hb.1)
  have hder : HasDerivAt (fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
      (highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
        D.F (γ (β z)) ^ (Fintype.card ι - 1)) (β z) := by
    have h1 := (hasDerivAt_F_pow D (Fintype.card ι - 1) (by rwa [hγz] : γ (β z) ∈ _)).comp (β z) hγd
    have h2 := h1.mul ((hasDerivAt_id (β z)).const_sub x)
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    ring
  refine ⟨hder, ?_⟩
  refine IsLocalMax.hasDerivAt_eq_zero (f := fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
    (a := β z) ?_ hder
  filter_upwards [hinv] with b hb
  have hmem := hsub hb.2
  have h1 := hopt b
  rw [firstPrice_interimPayoff_symmetric hβ i x (hsub hz) (h0 z (hsub hz))] at h1
  rw [hγz]
  calc D.F (γ b) ^ (Fintype.card ι - 1) * (x - b)
      = (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β (γ b)) := by
        rw [firstPrice_interimPayoff_symmetric hβ i x hmem (h0 _ hmem), hb.1]
    _ ≤ _ := by rw [hb.1]; exact h1

/-- **(2.3)** (Krishna, p. 14): an increasing symmetric equilibrium satisfies
`G(x) β'(x) + g(x) β(x) = x g(x)` wherever it is differentiable in `(0, ω)`, or equivalently
`d/dx (G(x) β(x)) = x g(x)`. -/
theorem equation_2_3 [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ} {β' : ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ y ∈ closedSupport D.ω, 0 ≤ β y)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x : ℝ} (hx : x ∈ openSupport D.ω)
    (hd : HasDerivAt β β' x) :
    D.F x ^ (Fintype.card ι - 1) * β' + highestPDF D (Fintype.card ι - 1) x * β x =
        x * highestPDF D (Fintype.card ι - 1) x ∧
      HasDerivAt (fun y => D.F y ^ (Fintype.card ι - 1) * β y)
        (x * highestPDF D (Fintype.card ι - 1) x) x := by
  have hsub := openSupport_subset_closedSupport D.ω
  have hG := hasDerivAt_F_pow D (Fintype.card ι - 1) hx
  have hder := hG.mul (hd.const_sub x)
  have hmax : IsLocalMax (fun z => D.F z ^ (Fintype.card ι - 1) * (x - β z)) x := by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with z hz
    exact firstPrice_eq_condition hβ h0 heq (hsub hx) (hsub hz)
  have hzero := hmax.hasDerivAt_eq_zero hder
  have h1 : D.F x ^ (Fintype.card ι - 1) * β' + highestPDF D (Fintype.card ι - 1) x * β x =
      x * highestPDF D (Fintype.card ι - 1) x := by linarith
  exact ⟨h1, (hG.mul hd).congr_deriv (by linarith)⟩

/-- The derivative of `β^I` on `(0, ω)`, from (2.3): `β'(x) = g(x) (x - β(x)) / G(x) > 0`. In
particular `β'(x) ≠ 0`, as (2.2) requires. -/
theorem firstPriceBid_hasDerivAt (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstPriceBid D N)
        (highestPDF D (N - 1) x * (x - firstPriceBid D N x) / D.F x ^ (N - 1)) x ∧
      0 < highestPDF D (N - 1) x * (x - firstPriceBid D N x) / D.F x ^ (N - 1) := by
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx.1) _
  have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hg := hasDerivAt_F_pow D (N - 1) hx
  have hg0 : 0 < highestPDF D (N - 1) x :=
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 1)) (pow_pos (D.F_pos hx.1) _))
      (D.f_pos_of_mem hx)
  constructor
  · have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h1 := (hasDerivAt_id x).sub (hint.div hg hG.ne')
    have h2 : firstPriceBid D N =ᶠ[𝓝 x]
        fun y => y - (∫ t in (0 : ℝ)..y, D.F t ^ (N - 1)) / D.F y ^ (N - 1) := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      rw [firstPriceBid_eq_sub D hN hy, intervalIntegral.integral_div]
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [h2.eq_of_nhds]
    field_simp
    ring
  · exact div_pos (mul_pos hg0 (sub_pos.2 (firstPriceBid_mem_Ioo D hN hx.1).2)) hG

omit [DecidableEq ι] in
/-- (2.2) at the equilibrium strategy: with value `x ∈ (0, ω)` the bid `β^I(x)` satisfies the
first-order condition. So the hypotheses of `equation_2_2` can be met for every distribution. -/
theorem equation_2_2_equilibrium [Nontrivial ι] (D : ValueDist) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    highestPDF D (Fintype.card ι - 1) x / deriv (firstPriceBid D (Fintype.card ι)) x *
        (x - firstPriceBid D (Fintype.card ι) x) - D.F x ^ (Fintype.card ι - 1) = 0 := by
  classical
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  have hsub := openSupport_subset_closedSupport D.ω
  have hd := firstPriceBid_hasDerivAt D hN hx
  have hinv : ∀ y ∈ openSupport D.ω, Function.invFunOn (firstPriceBid D (Fintype.card ι))
      (openSupport D.ω) (firstPriceBid D (Fintype.card ι) y) = y := fun y hy =>
    (hβ.mono hsub).injOn.leftInvOn_invFunOn hy
  have i : ι := Classical.arbitrary ι
  have h := (equation_2_2 hβ (fun y _ => firstPriceBid_nonneg D hN y)
    (firstPriceBid_continuous D hN).continuousOn hinv i x hx hd.1 hd.2.ne'
    ((Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
      (firstPriceBid_monotone D hN).measurable.aemeasurable).1 (proposition_2_2 D) i x
        (hsub hx))).2
  rwa [hinv x hx, ← hd.1.deriv] at h

/-! ### Losses and shading -/

/-- **Figure 2.1** (Krishna, p. 16): the loss from bidding `β(z)` instead of `β(x)` is the area
between `G` and the horizontal line at `G(z)`, over the interval between `x` and `z`. -/
theorem claim_2_g [Nontrivial ι] (D : ValueDist) (i : ι) {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) -
        (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) z) =
      ∫ y in x..z, (D.F z ^ (Fintype.card ι - 1) - D.F y ^ (Fintype.card ι - 1)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  have hc : Continuous fun y => D.F y ^ (Fintype.card ι - 1) := D.F_continuous.pow _
  rw [firstPrice_interimPayoff_symmetric hβ i x hx (firstPriceBid_nonneg D hN x),
    firstPrice_interimPayoff_symmetric hβ i x hz (firstPriceBid_nonneg D hN z),
    (firstPrice_loss D hN hx.1 hz.1).1,
    intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable x z),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **p. 16** (Krishna): the shading `x - β(x) = ∫₀ˣ (F(y)/F(x))^{N-1} dy` falls as the number of
bidders rises. -/
theorem claim_2_h_mono (D : ValueDist) {N N' : ℕ} (hN : 2 ≤ N) (hNN : N < N') {x : ℝ}
    (hx : x ∈ openSupport D.ω) : firstPriceBid D N x < firstPriceBid D N' x := by
  have hF := D.F_pos hx.1
  have hc : ∀ n : ℕ, Continuous fun y => D.F y ^ n / D.F x ^ n := fun n =>
    (D.F_continuous.pow n).div_const _
  rw [firstPriceBid_eq_sub D hN hx.1, firstPriceBid_eq_sub D (by omega) hx.1]
  refine sub_lt_sub_left ?_ x
  have hle : ∀ y ∈ Set.Icc 0 x, D.F y ^ (N' - 1) / D.F x ^ (N' - 1) ≤
      D.F y ^ (N - 1) / D.F x ^ (N - 1) := fun y hy => by
    rw [← div_pow, ← div_pow]
    exact pow_le_pow_of_le_one (div_nonneg (D.F_nonneg y) hF.le)
      ((div_le_one hF).2 (D.F_mono hy.2)) (by omega)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx.1
    (hc _).continuousOn (hc _).continuousOn (fun y hy => hle y ⟨hy.1.le, hy.2⟩)
    ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.1]⟩, ?_⟩
  rw [← div_pow, ← div_pow]
  have h2 : 0 < x / 2 := half_pos hx.1
  exact pow_lt_pow_right_of_lt_one₀ (div_pos (D.F_pos h2) hF)
    ((div_lt_one hF).2 (D.F_strictMonoOn_of_lt h2.le hx (half_lt_self hx.1))) (by omega)

/-- **p. 16** (Krishna): as the number of bidders increases, the shading tends to `0` and the
equilibrium bid `β(x)` tends to the value `x`. -/
theorem claim_2_h (D : ValueDist) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    Tendsto (fun N => firstPriceBid D N x) atTop (𝓝 x) := by
  rcases hx.1.eq_or_lt with h | hx0
  · refine (tendsto_const_nhds (x := x)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [firstPriceBid_of_nonpos D hN h.symm.le, h]
  have hF := D.F_pos hx0
  have hlim : Tendsto (fun N : ℕ => ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) / D.F x ^ (N - 1)) atTop
      (𝓝 (∫ _ in (0 : ℝ)..x, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun N =>
        ((D.F_continuous.pow (N - 1)).div_const _).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N => Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le hx0.le] at hy
      rw [← div_pow, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (div_nonneg (D.F_nonneg y) hF.le) _)]
      exact pow_le_one₀ (div_nonneg (D.F_nonneg y) hF.le) ((div_le_one hF).2 (D.F_mono hy.2))
    · have hne : ∀ᵐ y : ℝ, y ∉ ({x} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
      filter_upwards [hne] with y hne hy
      rw [Set.uIoc_of_le hx0.le] at hy
      have hyx : y < x := lt_of_le_of_ne hy.2 hne
      have h1 : D.F y / D.F x < 1 := (div_lt_one hF).2 (D.F_strictMonoOn
        ⟨hy.1.le, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩ hx hyx)
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (D.F_nonneg y) hF.le) h1).comp
        (tendsto_sub_atTop_nat 1)
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, div_pow]
  have h3 := hlim.const_sub x
  rw [intervalIntegral.integral_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [firstPriceBid_eq_sub D hN hx0]

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of first-price auctions

Krishna, *Auction Theory*, pp. 16-17.

* `example_2_1`: uniform values on `[0, 1]`, `β^I(x) = (N-1)/N x`; `example_2_1_power` is the case
  `F(x) = x^a`, `a > 0`, and `example_2_1_tirole` the link to Tirole's Exercise 11.10, where this
  strategy is the only symmetric equilibrium among all measurable strategies.
* `example_2_2`: exponential values and two bidders,
  `β^I(x) = 1/λ - x exp(-λx) / (1 - exp(-λx))` for `x > 0`, with the bounds in the text: with
  `λ = 2` nobody bids `1/2` or more, and a bidder with value `10⁶` loses with probability below
  `10^(-400000)`.

The parameter `λ` is written `r`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Example 2.1 -/

/-- The strategy (2.4) if `F(x) = x^a` on `[0, 1]`, `a > 0`: the bid is the constant fraction
`(N-1)a / ((N-1)a + 1)` of the value. -/
theorem firstPriceBid_power {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (powerDist a ha) N x = ((N : ℝ) - 1) * a / (((N : ℝ) - 1) * a + 1) * x := by
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, firstPriceBid_of_nonpos _ hN le_rfl, mul_zero]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc : 0 < ((N : ℝ) - 1) * a := by
    refine mul_pos ?_ ha
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, (powerDist a ha).F y ^ (N - 1) = y ^ (((N : ℝ) - 1) * a) :=
    fun y hy => by
      rw [powerDist_F ha hy, ← Real.rpow_natCast, ← Real.rpow_mul hy.1, hN1, mul_comm]
  have hI : ∫ y in (0 : ℝ)..x, (powerDist a ha).F y ^ (N - 1) =
      x ^ (((N : ℝ) - 1) * a + 1) / (((N : ℝ) - 1) * a + 1) := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ (((N : ℝ) - 1) * a)) fun y hy => by
      rw [Set.uIcc_of_le hx0.le] at hy
      exact hF y ⟨hy.1, hy.2.trans hx.2⟩, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  have hp : 0 < x ^ (((N : ℝ) - 1) * a) := Real.rpow_pos_of_pos hx0 _
  rw [firstPriceBid_eq_sub _ hN hx0, intervalIntegral.integral_div, hI, hF x hx,
    Real.rpow_add_one hx0.ne']
  field_simp
  ring

/-- **Example 2.1** (Krishna, p. 16), the distribution of `Y₁`: with uniform values on `[0, 1]`,
`F(x) = x` and `G(x) = x^{N-1}`. -/
theorem example_2_1_F {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    (uniformDist 1 one_pos).F x = x ∧ (uniformDist 1 one_pos).F x ^ (N - 1) = x ^ (N - 1) := by
  have h := uniformDist_F one_pos hx
  rw [div_one] at h
  exact ⟨h, by rw [h]⟩

/-- **Example 2.1** (Krishna, p. 16), the strategy (2.4) with uniform values on `[0, 1]`:
`β^I(x) = (N-1)/N x`. -/
theorem example_2_1_bid {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (uniformDist 1 one_pos) N x = ((N : ℝ) - 1) / N * x := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, firstPriceBid_of_nonpos _ hN le_rfl, mul_zero]
  have hI : ∫ y in (0 : ℝ)..x, (uniformDist 1 one_pos).F y ^ (N - 1) = x ^ N / N := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ (N - 1)) fun y hy => by
      rw [Set.uIcc_of_le hx0.le] at hy
      exact (example_2_1_F ⟨hy.1, hy.2.trans hx.2⟩ N).2, integral_pow]
    have h1 : N - 1 + 1 = N := by omega
    have h2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast h1
    rw [h1, h2, zero_pow (by omega), sub_zero]
  rw [firstPriceBid_eq_sub _ hN hx0, intervalIntegral.integral_div, hI, (example_2_1_F hx N).2]
  have h3 : x ^ N = x ^ (N - 1) * x := by rw [← pow_succ]; congr 1; omega
  have hp : 0 < x ^ (N - 1) := pow_pos hx0 _
  rw [h3]
  field_simp

/-- **Example 2.1** (Krishna, p. 16). If the values are uniformly distributed on `[0, 1]`, bidding
the constant fraction `(N-1)/N` of one's value is a symmetric equilibrium of the first-price
auction. -/
theorem example_2_1 [Nontrivial ι] :
    (firstPrice ι 0).IsSymmetricEq (uniformDist 1 one_pos)
      fun x => ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine (proposition_2_2 (uniformDist 1 one_pos)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [uniformDist_ω, closedSupport_coe] at hx
  exact example_2_1_bid hN hx

/-- **Figure 2.2**, left panel (Krishna, p. 17): with two bidders and uniform values `β^I(x) = x/2`,
which rises to `1/2` at `x = 1`. -/
theorem example_2_1_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (uniformDist 1 one_pos) 2 x = x / 2 := by
  rw [example_2_1_bid le_rfl hx]; norm_num; ring

/-- Example 2.1 for `F(x) = x^a`, `a > 0`: a symmetric equilibrium with bids proportional to the
values. -/
theorem example_2_1_power [Nontrivial ι] {a : ℝ} (ha : 0 < a) :
    (firstPrice ι 0).IsSymmetricEq (powerDist a ha) fun x =>
      ((Fintype.card ι : ℝ) - 1) * a / (((Fintype.card ι : ℝ) - 1) * a + 1) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine (proposition_2_2 (powerDist a ha)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [powerDist_ω, closedSupport_coe] at hx
  exact firstPriceBid_power ha hN hx

/-- Tirole, Exercise 11.10: in his model of the first-price auction with values distributed as
`x^a` on `[0, 1]`, a measurable strategy is a symmetric equilibrium iff it equals Krishna's
`β^I` on `(0, 1]` and bids at most `0` at the value `0`. So there `β^I` is the only symmetric
equilibrium, increasing or not. -/
theorem example_2_1_tirole {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) {β : ℝ → ℝ}
    (hβ : Measurable β) :
    TIO.GameTheoryManual.IsTSymBayesEq (TIO.GameTheoryManual.fbPayNR a N) (Set.Icc 0 1) β ↔
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, β x = firstPriceBid (powerDist a ha) N x) ∧ β 0 ≤ 0 := by
  rw [TIO.GameTheoryManual.exercise_11_10_unique_general_iff ha hN hβ]
  refine and_congr_left' (forall₂_congr fun x hx => ?_)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [firstPriceBid_power ha hN ⟨hx.1.le, hx.2⟩, TIO.GameTheoryManual.fbBidN, hN1]

/-! ### Example 2.2 -/

/-- **Example 2.2** (Krishna, p. 17), the strategy (2.4) with exponential values and two bidders:
for `x > 0`, `β^I(x) = x - ∫₀ˣ F(y)/F(x) dy = 1/λ - x exp(-λx) / (1 - exp(-λx))`. -/
theorem example_2_2_bid {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    firstPriceBid (expDist r hr) 2 x =
        x - ∫ y in (0 : ℝ)..x, (expDist r hr).F y / (expDist r hr).F x ∧
      firstPriceBid (expDist r hr) 2 x =
        1 / r - x * Real.exp (-(r * x)) / (1 - Real.exp (-(r * x))) := by
  have h1 : firstPriceBid (expDist r hr) 2 x =
      x - ∫ y in (0 : ℝ)..x, (expDist r hr).F y / (expDist r hr).F x := by
    rw [firstPriceBid_eq_sub _ le_rfl hx]; simp only [show 2 - 1 = 1 from rfl, pow_one]
  refine ⟨h1, ?_⟩
  have hI : ∫ y in (0 : ℝ)..x, (expDist r hr).F y = x + (Real.exp (-(r * x)) - 1) / r := by
    have hd : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun y => y + Real.exp (-(r * y)) / r)
        (1 - Real.exp (-(r * y))) y := fun y _ => by
      have h2 := ((hasDerivAt_id y).const_mul r).fun_neg.exp.div_const r
      refine ((hasDerivAt_id y).add h2).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [intervalIntegral.integral_congr (g := fun y => 1 - Real.exp (-(r * y))) fun y hy => by
      rw [Set.uIcc_of_le hx.le] at hy
      exact expDist_F hr hy.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  have he : 0 < 1 - Real.exp (-(r * x)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hr hx)))
  rw [h1, intervalIntegral.integral_div, hI, expDist_F hr hx.le]
  generalize Real.exp (-(r * x)) = e at he
  have he' : 1 - e ≠ 0 := he.ne'
  field_simp
  ring

/-- **Example 2.2** (Krishna, p. 17). If the values are exponentially distributed on `[0, ∞)` and
there are two bidders, bidding `1/λ - x exp(-λx) / (1 - exp(-λx))` at the values `x > 0`, and `0`
at `x = 0`, is a symmetric equilibrium of the first-price auction. -/
theorem example_2_2 (h2 : Fintype.card ι = 2) {r : ℝ} (hr : 0 < r) :
    (firstPrice ι 0).IsSymmetricEq (expDist r hr) fun x =>
      if x ≤ 0 then 0 else 1 / r - x * Real.exp (-(r * x)) / (1 - Real.exp (-(r * x))) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine (proposition_2_2 (expDist r hr)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ (by omega)).measurable.aemeasurable fun x _ => ?_
  rw [h2]
  by_cases hx : x ≤ 0
  · simp only [hx, ↓reduceIte]
    exact firstPriceBid_of_nonpos _ le_rfl hx
  · simp only [hx, ↓reduceIte]
    exact (example_2_2_bid hr (not_le.1 hx)).2

/-- **Example 2.2** (Krishna, p. 17): all bids are below `1/λ = E[X]`, however high the value. With
`λ = 2` nobody bids as much as `1/2`. -/
theorem example_2_2_lt {r : ℝ} (hr : 0 < r) (x : ℝ) :
    firstPriceBid (expDist r hr) 2 x < 1 / r := by
  rcases le_or_gt x 0 with hx | hx
  · rw [firstPriceBid_of_nonpos _ le_rfl hx]; exact one_div_pos.2 hr
  · rw [(example_2_2_bid hr hx).2]
    have he : 0 < 1 - Real.exp (-(r * x)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hr hx)))
    linarith [div_pos (mul_pos hx (Real.exp_pos (-(r * x)))) he]

/-- **Example 2.2** (Krishna, p. 17), `λ = 2`: `E[X] = 1/2`, and a bidder with a value of one
million bids less than 50 cents. -/
theorem example_2_2_million :
    (expDist 2 two_pos).mean = 1 / 2 ∧
      firstPriceBid (expDist 2 two_pos) 2 (10 ^ 6) < 1 / 2 :=
  ⟨expDist_mean two_pos, example_2_2_lt two_pos _⟩

/-- `exp(-5n) < 10^(-n)` for `n ≥ 1`. -/
theorem exp_neg_five_mul_lt {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-(5 * (n : ℝ))) < ((10 : ℝ) ^ n)⁻¹ := by
  have h1 : (10 : ℝ) < Real.exp 5 := by
    have h := Real.exp_one_gt_d9
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (10 : ℝ) < 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  rw [Real.exp_neg]
  refine inv_strictAnti₀ (pow_pos (by norm_num) n) ?_
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h1 (by norm_num) hn

/-- **Example 2.2** (Krishna, p. 17), `λ = 2`: in equilibrium a bidder with a value of one million
loses with a probability below `10^(-400000)`. -/
theorem example_2_2_lose (h2 : Fintype.card ι = 2) (i : ι) :
    1 - winChance 0 (fun _ => (expDist 2 two_pos).law)
        (fun _ => firstPriceBid (expDist 2 two_pos) (Fintype.card ι)) i
        (firstPriceBid (expDist 2 two_pos) (Fintype.card ι) (10 ^ 6)) <
      ((10 : ℝ) ^ 400000)⁻¹ := by
  have hx : (0 : ℝ) ≤ 10 ^ 6 := by positivity
  rw [winChance_symmetric (firstPriceBid_strictMonoOn _ (by omega)) i
    (z := 10 ^ 6) ⟨hx, le_top⟩ (firstPriceBid_nonneg _ (by omega) _), h2,
    show 2 - 1 = 1 from rfl, pow_one, expDist_F two_pos hx, sub_sub_cancel]
  have h3 : (2 : ℝ) * 10 ^ 6 = 5 * ((400000 : ℕ) : ℝ) := by norm_num
  rw [h3]
  exact exp_neg_five_mul_lt (by norm_num)

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategic equivalence; the Dutch auction

Krishna, *Auction Theory*, §1.1 and §1.3 (pp. 2, 4-5).

* `StrategicallyEquivalent G H` (footnote 2, p. 4): the two games have the same normal form except
  for duplicate strategies. That is, the actions of each player in the two games are matched, each
  action having at least one match, and matched profiles give everybody the same payoffs at all
  signals. It is an equivalence relation, and matched strategies are Bayesian-Nash equilibria of
  both games or of neither (`StrategicallyEquivalent.isBNE_iff`).
* The Dutch auction as a clock game. The price falls continuously from `top` to `0`. While nobody
  has claimed the object a bidder learns nothing, so his strategy is the set of prices at which he
  would claim it (`DutchPlan`, a closed set, so that there is a first such price). The auction ends
  at the first price at which somebody claims the object, and it goes to one of those who do, with
  equal probability, at that price.
* `claim_1_a`: the Dutch auction is strategically equivalent to the first-price sealed-bid auction
  with bids up to `top`, in which staying out is allowed. The values may be private or
  interdependent and the signals may have any joint distribution.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

/-! ### Strategic equivalence -/

variable {ι : Type*} [DecidableEq ι] {A B C X : ι → Type*} [∀ i, MeasurableSpace (X i)]

omit [DecidableEq ι] in
variable (G : IncompleteGame A X) (H : IncompleteGame B X) (R : ∀ i, A i → B i → Prop) in
/-- `R i` matches the actions of player `i` in the games `G` and `H`: every action has a match, and
matched profiles give the same payoffs. -/
structure IsMatching : Prop where
  signals : G.signals = H.signals
  left : ∀ i a, ∃ b, R i a b
  right : ∀ i b, ∃ a, R i a b
  payoff : ∀ i a b x, (∀ j, R j (a j) (b j)) → G.payoff i a x = H.payoff i b x

/-- **Strategic equivalence** (Krishna, footnote 2, p. 4): the two games have the same normal form
except for duplicate strategies. -/
def StrategicallyEquivalent (G : IncompleteGame A X) (H : IncompleteGame B X) : Prop :=
  ∃ R : ∀ i, A i → B i → Prop, IsMatching G H R

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.refl (G : IncompleteGame A X) : StrategicallyEquivalent G G :=
  ⟨fun _ a b => a = b, rfl, fun _ a => ⟨a, rfl⟩, fun _ a => ⟨a, rfl⟩,
    fun _ _ _ _ h => by rw [funext h]⟩

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.symm {G : IncompleteGame A X} {H : IncompleteGame B X}
    (h : StrategicallyEquivalent G H) : StrategicallyEquivalent H G := by
  obtain ⟨R, hR⟩ := h
  exact ⟨fun i b a => R i a b, hR.signals.symm, hR.right, hR.left,
    fun i b a x hab => (hR.payoff i a b x hab).symm⟩

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.trans {G : IncompleteGame A X} {H : IncompleteGame B X}
    {K : IncompleteGame C X} (h : StrategicallyEquivalent G H) (h' : StrategicallyEquivalent H K) :
    StrategicallyEquivalent G K := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  refine ⟨fun i a c => ∃ b, R i a b ∧ Q i b c, hR.signals.trans hQ.signals, fun i a => ?_,
    fun i c => ?_, fun i a c x hac => ?_⟩
  · obtain ⟨b, hb⟩ := hR.left i a
    obtain ⟨c, hc⟩ := hQ.left i b
    exact ⟨c, b, hb, hc⟩
  · obtain ⟨b, hb⟩ := hQ.right i c
    obtain ⟨a, ha⟩ := hR.right i b
    exact ⟨a, b, ha, hb⟩
  · choose b hb hc using hac
    rw [hR.payoff i a b x hb, hQ.payoff i b c x hc]

/-- Matched strategies give the same interim payoffs. -/
theorem IsMatching.interim_eq {G : IncompleteGame A X} {H : IncompleteGame B X}
    {R : ∀ i, A i → B i → Prop} (h : IsMatching G H R) {α : ∀ i, X i → A i} {β : ∀ i, X i → B i}
    (hαβ : ∀ i t, R i (α i t) (β i t)) (i : ι) (t : X i) {a : A i} {b : B i} (hab : R i a b) :
    G.interim α i t a = H.interim β i t b := by
  unfold IncompleteGame.interim IncompleteGame.post
  rw [h.signals]
  congr 1
  funext x
  refine h.payoff i _ _ x fun j => ?_
  by_cases hj : j = i
  · subst hj
    rwa [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact hαβ j (x j)

/-- Matched strategies are Bayesian-Nash equilibria of both games or of neither. -/
theorem IsMatching.isBNE_iff {G : IncompleteGame A X} {H : IncompleteGame B X}
    {R : ∀ i, A i → B i → Prop} (h : IsMatching G H R) {α : ∀ i, X i → A i} {β : ∀ i, X i → B i}
    (hαβ : ∀ i t, R i (α i t) (β i t)) : G.IsBNE α ↔ H.IsBNE β := by
  constructor
  · intro hG i t b
    obtain ⟨a, ha⟩ := h.right i b
    rw [← h.interim_eq hαβ i t ha, ← h.interim_eq hαβ i t (hαβ i t)]
    exact hG i t a
  · intro hH i t a
    obtain ⟨b, hb⟩ := h.left i a
    rw [h.interim_eq hαβ i t hb, h.interim_eq hαβ i t (hαβ i t)]
    exact hH i t b

/-- **p. 4** (Krishna): in strategically equivalent games, for every strategy profile in one game
there is one in the other with the same payoffs at all signals. It is an equilibrium if the first
one is. -/
theorem StrategicallyEquivalent.isBNE_iff {G : IncompleteGame A X} {H : IncompleteGame B X}
    (h : StrategicallyEquivalent G H) (α : ∀ i, X i → A i) :
    ∃ β : ∀ i, X i → B i, (∀ i x, G.payoff i (playAt α x) x = H.payoff i (playAt β x) x) ∧
      (G.IsBNE α ↔ H.IsBNE β) := by
  obtain ⟨R, hR⟩ := h
  choose f hf using hR.left
  exact ⟨fun i t => f i (α i t), fun i x => hR.payoff i _ _ x fun j => hf j _,
    hR.isBNE_iff fun i t => hf i _⟩

/-! ### The Dutch auction -/

variable {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ i, MeasurableSpace (Y i)]

/-- A strategy in the Dutch auction with starting price `top`: the set of prices at which the bidder
claims the object if it is still available. The set is closed, so that as the price falls there
is a first price at which he claims it, unless the set is empty and he never does. -/
structure DutchPlan (top : ℝ) where
  stops : Set ℝ
  closed : IsClosed stops
  bounded : stops ⊆ Set.Icc 0 top

omit [Fintype κ] in
/-- The first price, on the way down, at which some bidder claims the object. -/
noncomputable def dutchPrice {top : ℝ} (S : κ → DutchPlan top) : ℝ :=
  sSup {p | ∃ i, p ∈ (S i).stops}

open Classical in
/-- The bidders who claim the object when the clock stops. -/
noncomputable def dutchClaimants {top : ℝ} (S : κ → DutchPlan top) : Finset κ :=
  Finset.univ.filter fun i => dutchPrice S ∈ (S i).stops

open Classical in
/-- The expected profit of bidder `i` in the Dutch auction if the object is worth `v` to him: the
object goes to each of those who claim it first with equal probability, at the price at which the
clock stopped. -/
noncomputable def dutchPayoff {top : ℝ} (S : κ → DutchPlan top) (i : κ) (v : ℝ) : ℝ :=
  if i ∈ dutchClaimants S then ((dutchClaimants S).card : ℝ)⁻¹ * (v - dutchPrice S) else 0

/-- A sealed bid `b` corresponds to the plan `S` if `b` is the first price at which `S` claims the
object, or if `S` never does and `b` is negative, that is, the bidder stays out. -/
def DutchMatch {top : ℝ} (S : DutchPlan top) (b : ℝ) : Prop :=
  (S.stops = ∅ ∧ b < 0) ∨ (0 ≤ b ∧ IsGreatest S.stops b)

/-- Corresponding strategies have the same outcome: the same winners and the same price, and hence
the same payoffs whatever the object is worth. -/
theorem dutchPayoff_eq {top : ℝ} {S : κ → DutchPlan top} {b : κ → ℝ}
    (h : ∀ i, DutchMatch (S i) (b i)) (i : κ) (v : ℝ) :
    dutchPayoff S i v = (firstPrice κ 0).payoff b i v := by
  classical
  rw [firstPrice_payoff]
  -- the clock stops at the highest bid
  have key : dutchClaimants S = winners 0 b ∧ ∀ j ∈ winners 0 b, dutchPrice S = b j := by
    by_cases hall : ∀ j, b j < 0
    · have hempty : ∀ j, (S j).stops = ∅ := fun j =>
        (h j).elim (fun h1 => h1.1) fun h1 => absurd h1.1 (not_le.2 (hall j))
      have hw : winners 0 b = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
        absurd (mem_winners.1 hj).1 (not_le.2 (hall j))
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hw]
        exact Finset.eq_empty_of_forall_notMem fun j hj => by
          simp [dutchClaimants, hempty] at hj
      · rw [hw] at hj; exact absurd hj (Finset.notMem_empty j)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have : Nonempty κ := ⟨j₀⟩
      obtain ⟨k, hk⟩ := Finite.exists_max b
      have hk0 : 0 ≤ b k := hj₀.trans (hk j₀)
      have hgr : ∀ j p, p ∈ (S j).stops → p ≤ b j := fun j p hp =>
        (h j).elim (fun h1 => absurd hp (by rw [h1.1]; exact Set.notMem_empty p))
          fun h1 => h1.2.2 hp
      have hmem : ∀ j, 0 ≤ b j → b j ∈ (S j).stops := fun j hj =>
        (h j).elim (fun h1 => absurd hj (not_le.2 h1.2)) fun h1 => h1.2.1
      have hp : dutchPrice S = b k := by
        have : IsGreatest {p | ∃ i, p ∈ (S i).stops} (b k) :=
          ⟨⟨k, hmem k hk0⟩, fun p ⟨j, hj⟩ => (hgr j p hj).trans (hk j)⟩
        exact this.csSup_eq
      refine ⟨?_, fun j hj => ?_⟩
      · ext j
        rw [mem_winners]
        simp only [dutchClaimants, Finset.mem_filter, Finset.mem_univ, true_and, hp]
        constructor
        · intro hj
          have := hgr j _ hj
          exact ⟨hk0.trans this, fun l => (hk l).trans this⟩
        · rintro ⟨h1, h2⟩
          rw [le_antisymm (h2 k) (hk j)]
          exact hmem j h1
      · rw [hp]; exact le_antisymm ((mem_winners.1 hj).2 k) (hk j)
  unfold dutchPayoff
  rw [key.1]
  by_cases hi : i ∈ winners 0 b
  · simp only [hi, ↓reduceIte]
    rw [winProb_of_mem hi, key.2 i hi]
  · simp only [hi, ↓reduceIte]
    rw [winProb_of_notMem hi, zero_mul]

/-- The Dutch auction as a game of incomplete information. Bidder `i` observes the signal `x_i`, and
the object is worth `v i x` to him at the signals `x`. -/
noncomputable def dutchGame (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    IncompleteGame (fun _ : κ => DutchPlan top) Y where
  signals := S
  payoff i a x := dutchPayoff a i (v i x)

/-- The first-price sealed-bid auction with bids up to `top`, as a game of incomplete information
with values `v i x`. Negative bids stand for staying out. -/
noncomputable def cappedFirstPriceGame (top : ℝ) (S : SignalStructure Y)
    (v : κ → (∀ j, Y j) → ℝ) : IncompleteGame (fun _ : κ => Set.Iic top) Y where
  signals := S
  payoff i b x := (firstPrice κ 0).payoff (fun j => (b j : ℝ)) i (v i x)

/-- **§1.3** (Krishna, p. 4): the Dutch open descending price auction is strategically equivalent to
the first-price sealed-bid auction. Claiming the object as soon as the price reaches `b` is
matched with the sealed bid `b`. Private values are not needed: the object may be worth any
function `v i x` of all signals to bidder `i`. -/
theorem claim_1_a (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    StrategicallyEquivalent (dutchGame top S v) (cappedFirstPriceGame top S v) := by
  refine ⟨fun _ P b => DutchMatch P b, rfl, fun _ P => ?_, fun _ b => ?_, fun i P b x h => ?_⟩
  · rcases Set.eq_empty_or_nonempty P.stops with h | h
    · refine ⟨⟨min top (-1), Set.mem_Iic.2 (min_le_left _ _)⟩, Or.inl ⟨h, ?_⟩⟩
      exact (min_le_right top (-1)).trans_lt (by norm_num)
    · have hbdd : BddAbove P.stops := ⟨top, fun p hp => (P.bounded hp).2⟩
      have hm := P.closed.csSup_mem h hbdd
      exact ⟨⟨sSup P.stops, (P.bounded hm).2⟩,
        Or.inr ⟨(P.bounded hm).1, hm, fun p hp => le_csSup hbdd hp⟩⟩
  · rcases lt_or_ge (b : ℝ) 0 with h | h
    · exact ⟨⟨∅, isClosed_empty, Set.empty_subset _⟩, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨⟨{(b : ℝ)}, isClosed_singleton, Set.singleton_subset_iff.2 ⟨h, b.2⟩⟩,
        Or.inr ⟨h, isGreatest_singleton⟩⟩
  · exact dutchPayoff_eq h i (v i x)

/-- **§1.3** (Krishna, p. 4): for every strategy profile of one of the two auctions there is one of
the other with the same payoffs at all signals, and it is an equilibrium iff the first one is. -/
theorem claim_1_b [DecidableEq κ] (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    (∀ α : ∀ i : κ, Y i → DutchPlan top, ∃ β : ∀ i : κ, Y i → Set.Iic top,
      (∀ i x, (dutchGame top S v).payoff i (playAt α x) x =
        (cappedFirstPriceGame top S v).payoff i (playAt β x) x) ∧
      ((dutchGame top S v).IsBNE α ↔ (cappedFirstPriceGame top S v).IsBNE β)) ∧
    ∀ β : ∀ i : κ, Y i → Set.Iic top, ∃ α : ∀ i : κ, Y i → DutchPlan top,
      (∀ i x, (cappedFirstPriceGame top S v).payoff i (playAt β x) x =
        (dutchGame top S v).payoff i (playAt α x) x) ∧
      ((cappedFirstPriceGame top S v).IsBNE β ↔ (dutchGame top S v).IsBNE α) :=
  ⟨(claim_1_a top S v).isBNE_iff, (claim_1_a top S v).symm.isBNE_iff⟩

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The English auction

Krishna, *Auction Theory*, §1.1 and §1.3 (pp. 1-2, 4-5).

The English auction is a clock game with observed exits. The price rises continuously from `0`. A
state (`ClockState`) records who has dropped out and at what price, and the current price, at which
somebody last dropped out. A strategy (`EnglishStrategy`) gives for every state the price at which
the bidder plans to drop out if nobody else does so first; it can depend on the whole history of
exits. After an exit everybody can revise his plan. The auction ends when only one bidder is
active; he wins and pays the price at which the last rival dropped out. If all remaining bidders
drop out at the same time, each of them gets the object with equal probability at that price.

* `rivalExit σ i`: the price at which the last rival of `i` drops out if `i` stays in throughout. It
  does not depend on `i`'s own strategy.
* `english_payoff_truthful`, `claim_1_c`: with private values, staying in until the price reaches
  one's value yields `max(v - p, 0)`, where `p` is that price, and no strategy does better,
  whatever strategies the others follow. So it is always optimal, and an ex post equilibrium for
  any joint distribution of the values.
* `claim_1_d`: if everybody has a fixed drop-out price, winner and price are those of the
  second-price auction with these prices as bids. In particular the outcomes with truthful
  strategies are the same.
* The equivalence is weaker than for the Dutch auction: with three bidders the two games are not
  strategically equivalent (`claim_1_e`). With two bidders they are (`claim_1_f`), because the first
  exit ends the auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

/-! ### The clock game -/

/-- The public information in an English auction: who has dropped out and at what price, and the
current price. -/
structure ClockState (ι : Type*) where
  exit : ι → Option ℝ
  price : ℝ

/-- A strategy in the English auction: the price at which the bidder plans to drop out, as a
function of the history of exits. A price below the current price means dropping out at once. -/
abbrev EnglishStrategy (ι : Type*) := ClockState ι → ℝ

variable {ι : Type*}

/-- At the start nobody has dropped out and the price is `0`. -/
def englishStart (ι : Type*) : ClockState ι := ⟨fun _ => none, 0⟩

/-- The price at which bidder `i` drops out after the history `s` if nobody else does so first. -/
noncomputable def planned (σ : ι → EnglishStrategy ι) (s : ClockState ι) (i : ι) : ℝ :=
  max s.price (σ i s)

variable [Fintype ι]

open Classical in
/-- The bidders who are still active. -/
noncomputable def active (s : ClockState ι) : Finset ι :=
  Finset.univ.filter fun i => s.exit i = none

theorem mem_active {s : ClockState ι} {i : ι} : i ∈ active s ↔ s.exit i = none := by
  simp [active]

open Classical in
/-- The lowest planned exit price among the bidders in `T`, or the current price if `T` is empty. -/
noncomputable def lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) : ℝ :=
  if h : T.Nonempty then T.inf' h (planned σ s) else s.price

open Classical in
/-- The state after the price has risen to `q` and the bidders in `T` who planned to drop out at `q`
have done so. -/
noncomputable def exitAt (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) (q : ℝ) :
    ClockState ι :=
  ⟨fun i => if i ∈ T ∧ planned σ s i = q then some q else s.exit i, q⟩

open Classical in
/-- The outcome of the English auction from the state `s` on, as winning probabilities and a price,
within `n` rounds of exits. The number of active bidders is always enough rounds. -/
noncomputable def englishRun (σ : ι → EnglishStrategy ι) : ℕ → ClockState ι → (ι → ℝ) × ℝ
  | 0, s => (fun _ => 0, s.price)
  | n + 1, s =>
    if (active s).card ≤ 1 then (fun i => if i ∈ active s then 1 else 0, s.price)
    else if ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s) then
      (fun i => if i ∈ active s then ((active s).card : ℝ)⁻¹ else 0, lowestExit σ s (active s))
    else englishRun σ n (exitAt σ s (active s) (lowestExit σ s (active s)))

/-- The outcome of the English auction: the probability with which each bidder gets the object, and
the price. -/
noncomputable def englishOutcome (σ : ι → EnglishStrategy ι) : (ι → ℝ) × ℝ :=
  englishRun σ (Fintype.card ι) (englishStart ι)

/-- The expected profit of bidder `i` in the English auction if the object is worth `v` to him. -/
noncomputable def englishPayoff (σ : ι → EnglishStrategy ι) (i : ι) (v : ℝ) : ℝ :=
  (englishOutcome σ).1 i * (v - (englishOutcome σ).2)

/-! ### Rounds -/

omit [Fintype ι] in
theorem price_le_planned (σ : ι → EnglishStrategy ι) (s : ClockState ι) (i : ι) :
    s.price ≤ planned σ s i := le_max_left _ _

omit [Fintype ι] in
theorem lowestExit_le (σ : ι → EnglishStrategy ι) (s : ClockState ι) {T : Finset ι} {i : ι}
    (h : i ∈ T) : lowestExit σ s T ≤ planned σ s i := by
  have hT : T.Nonempty := ⟨i, h⟩
  simp only [lowestExit, hT, ↓reduceDIte]
  exact Finset.inf'_le _ h

omit [Fintype ι] in
theorem exists_lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) {T : Finset ι}
    (hT : T.Nonempty) : ∃ i ∈ T, lowestExit σ s T = planned σ s i := by
  simp only [lowestExit, hT, ↓reduceDIte]
  exact Finset.exists_mem_eq_inf' hT _

omit [Fintype ι] in
theorem price_le_lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) :
    s.price ≤ lowestExit σ s T := by
  rcases T.eq_empty_or_nonempty with h | h
  · simp [lowestExit, h]
  · obtain ⟨i, -, hi⟩ := exists_lowestExit σ s h
    exact hi ▸ price_le_planned σ s i

omit [Fintype ι] in
/-- `q` is the lowest planned exit if it is planned by somebody and nobody plans to leave
earlier. -/
theorem lowestExit_eq {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι} {q : ℝ} {i : ι}
    (hi : i ∈ T) (hq : planned σ s i = q) (h : ∀ j ∈ T, q ≤ planned σ s j) :
    lowestExit σ s T = q := by
  obtain ⟨j, hj, hjq⟩ := exists_lowestExit σ s ⟨i, hi⟩
  exact le_antisymm (hq ▸ lowestExit_le σ s hi) (hjq ▸ h j hj)

theorem mem_active_exitAt {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι} {q : ℝ}
    {i : ι} : i ∈ active (exitAt σ s T q) ↔ i ∈ active s ∧ ¬ (i ∈ T ∧ planned σ s i = q) := by
  classical
  rw [mem_active, mem_active]
  by_cases h : i ∈ T ∧ planned σ s i = q
  · simp [exitAt, h]
  · simp only [exitAt, h, ↓reduceIte, not_false_eq_true, and_true]

/-- Every round with an exit leaves fewer active bidders. -/
theorem card_active_exitAt_lt {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι}
    (hT : T ⊆ active s) (hne : T.Nonempty) :
    (active (exitAt σ s T (lowestExit σ s T))).card < (active s).card := by
  obtain ⟨i, hi, hiq⟩ := exists_lowestExit σ s hne
  refine Finset.card_lt_card ⟨fun j hj => (mem_active_exitAt.1 hj).1, fun h => ?_⟩
  exact (mem_active_exitAt.1 (h (hT hi))).2 ⟨hi, hiq.symm⟩

theorem englishRun_of_card_le_one (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι}
    (h : (active s).card ≤ 1) :
    (∀ i ∈ active s, (englishRun σ (n + 1) s).1 i = 1) ∧
      (∀ i, i ∉ active s → (englishRun σ (n + 1) s).1 i = 0) ∧
      (englishRun σ (n + 1) s).2 = s.price := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp [englishRun, h, hi]
  · simp [englishRun, h, hi]
  · simp [englishRun, h]

theorem englishRun_of_all_leave {σ : ι → EnglishStrategy ι} (n : ℕ) {s : ClockState ι}
    (h : 1 < (active s).card) (hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)) :
    (∀ i ∈ active s, (englishRun σ (n + 1) s).1 i = ((active s).card : ℝ)⁻¹) ∧
      (∀ i, i ∉ active s → (englishRun σ (n + 1) s).1 i = 0) ∧
      (englishRun σ (n + 1) s).2 = lowestExit σ s (active s) := by
  have h' : ¬ (active s).card ≤ 1 := not_le.2 h
  have he : englishRun σ (n + 1) s = (fun i => open Classical in
      if i ∈ active s then ((active s).card : ℝ)⁻¹ else 0, lowestExit σ s (active s)) := by
    rw [englishRun]
    split_ifs
    rfl
  rw [he]
  refine ⟨fun i hi => ?_, fun i hi => ?_, rfl⟩ <;> simp [hi]

theorem englishRun_of_some_stay {σ : ι → EnglishStrategy ι} (n : ℕ) {s : ClockState ι}
    (h : 1 < (active s).card)
    (hsome : ¬ ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)) :
    englishRun σ (n + 1) s =
      englishRun σ n (exitAt σ s (active s) (lowestExit σ s (active s))) := by
  have h' : ¬ (active s).card ≤ 1 := not_le.2 h
  rw [englishRun]
  split_ifs
  rfl

/-- Winning probabilities lie between `0` and `1`. -/
theorem englishRun_mem_Icc (σ : ι → EnglishStrategy ι) (n : ℕ) (s : ClockState ι) (i : ι) :
    (englishRun σ n s).1 i ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        by_cases hi : i ∈ active s
        · rw [h1 i hi]
          exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast h.le)⟩
        · rw [h2 i hi]; simp
      · rw [englishRun_of_some_stay n h hall]; exact ih _
    · obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      by_cases hi : i ∈ active s
      · rw [h1 i hi]; simp
      · rw [h2 i hi]; simp

/-- A bidder who has dropped out does not get the object. -/
theorem englishRun_of_not_active (σ : ι → EnglishStrategy ι) (n : ℕ) (s : ClockState ι) {i : ι}
    (hi : i ∉ active s) : (englishRun σ n s).1 i = 0 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · exact (englishRun_of_all_leave n h hall).2.1 i hi
      · rw [englishRun_of_some_stay n h hall]
        exact ih _ fun h' => hi (mem_active_exitAt.1 h').1
    · exact (englishRun_of_card_le_one σ n h).2.1 i hi

/-! ### The last rival's exit -/

variable [DecidableEq ι]

/-- The price at which the last rival of bidder `i` drops out if `i` stays in throughout, starting
from the state `s`, within `n` rounds. -/
noncomputable def rivalExitRun (σ : ι → EnglishStrategy ι) (i : ι) : ℕ → ClockState ι → ℝ
  | 0, s => s.price
  | n + 1, s =>
    if (active s).erase i = ∅ then s.price
    else rivalExitRun σ i n
      (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))

/-- The price at which bidder `i` gets the object if he never drops out. -/
noncomputable def rivalExit (σ : ι → EnglishStrategy ι) (i : ι) : ℝ :=
  rivalExitRun σ i (Fintype.card ι) (englishStart ι)

theorem rivalExitRun_of_empty (σ : ι → EnglishStrategy ι) (i : ι) (n : ℕ) {s : ClockState ι}
    (h : (active s).erase i = ∅) : rivalExitRun σ i n s = s.price := by
  cases n <;> simp [rivalExitRun, h]

theorem price_le_rivalExitRun (σ : ι → EnglishStrategy ι) (i : ι) (n : ℕ) (s : ClockState ι) :
    s.price ≤ rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [rivalExitRun]
    split_ifs with h
    · exact le_rfl
    · exact (price_le_lowestExit σ s _).trans
        (ih (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i))))

omit [Fintype ι] in
/-- The plans of the others do not change when bidder `i` changes his strategy. -/
theorem planned_update_of_ne (σ : ι → EnglishStrategy ι) {i j : ι} (hj : j ≠ i)
    (τ : EnglishStrategy ι) (s : ClockState ι) :
    planned (Function.update σ i τ) s j = planned σ s j := by
  simp [planned, Function.update_of_ne hj]

/-- `rivalExit` does not depend on bidder `i`'s own strategy: while he is active the others learn
nothing about it. -/
theorem rivalExitRun_update (σ : ι → EnglishStrategy ι) (i : ι) (τ : EnglishStrategy ι) (n : ℕ)
    (s : ClockState ι) : rivalExitRun (Function.update σ i τ) i n s = rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h1 : lowestExit (Function.update σ i τ) s ((active s).erase i) =
        lowestExit σ s ((active s).erase i) := by
      rcases ((active s).erase i).eq_empty_or_nonempty with h | h
      · simp [lowestExit, h]
      · obtain ⟨j, hj, hjq⟩ := exists_lowestExit σ s h
        refine lowestExit_eq hj ?_ fun k hk => ?_
        · rw [planned_update_of_ne σ (Finset.ne_of_mem_erase hj), hjq]
        · rw [planned_update_of_ne σ (Finset.ne_of_mem_erase hk)]
          exact lowestExit_le σ s hk
    have h2 : ∀ q, exitAt (Function.update σ i τ) s ((active s).erase i) q =
        exitAt σ s ((active s).erase i) q := by
      intro q
      unfold exitAt
      congr 1
      funext j
      by_cases hj : j = i
      · simp [hj]
      · rw [planned_update_of_ne σ hj]
    rw [rivalExitRun, rivalExitRun, h1, h2, ih]

/-- One round of the auction in which bidder `i` is active and has active rivals. Let `q` be the
lowest exit price planned by a rival. Either `i` stays in beyond `q`, and the round is the same
as if he stayed in throughout; or he leaves at `q` together with all rivals; or he leaves at a
price of at most `q` and does not get the object. -/
theorem english_round (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    (hi : i ∈ active s) (hr : (active s).erase i ≠ ∅) :
    (lowestExit σ s ((active s).erase i) < planned σ s i ∧
        englishRun σ (n + 1) s = englishRun σ n
          (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))) ∨
      (planned σ s i = lowestExit σ s ((active s).erase i) ∧
        (englishRun σ (n + 1) s).2 = rivalExitRun σ i (n + 1) s ∧
        rivalExitRun σ i (n + 1) s = planned σ s i) ∨
      (planned σ s i ≤ lowestExit σ s ((active s).erase i) ∧
        (englishRun σ (n + 1) s).1 i = 0) := by
  have hne : ((active s).erase i).Nonempty := Finset.nonempty_iff_ne_empty.2 hr
  have hcard : 1 < (active s).card := by
    obtain ⟨j, hj⟩ := hne
    exact Finset.one_lt_card.2 ⟨i, hi, j, Finset.mem_of_mem_erase hj,
      (Finset.ne_of_mem_erase hj).symm⟩
  set q := lowestExit σ s ((active s).erase i) with hq
  obtain ⟨k, hk, hkq⟩ := exists_lowestExit σ s hne
  rw [← hq] at hkq
  have hqle : ∀ j ∈ active s, j ≠ i → q ≤ planned σ s j := fun j hj hji =>
    lowestExit_le σ s (Finset.mem_erase.2 ⟨hji, hj⟩)
  rcases lt_or_ge q (planned σ s i) with hlt | hge
  · left
    have hlow : lowestExit σ s (active s) = q := by
      refine lowestExit_eq (Finset.mem_of_mem_erase hk) hkq.symm fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]; exact hlt.le
      · exact hqle j hj hji
    have hsome : ¬ ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s) := fun h =>
      absurd (h i hi) (by rw [hlow]; exact hlt.ne')
    refine ⟨hlt, ?_⟩
    rw [englishRun_of_some_stay n hcard hsome, hlow]
    congr 1
    unfold exitAt
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp [hlt.ne']
    · simp [hji]
  · right
    have hlow : lowestExit σ s (active s) = planned σ s i := by
      refine lowestExit_eq hi rfl fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]
      · exact hge.trans (hqle j hj hji)
    by_cases hall : ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s)
    · left
      have hqi : q = planned σ s i := by
        rw [hkq, hall k (Finset.mem_of_mem_erase hk), hlow]
      have hrun : rivalExitRun σ i (n + 1) s = q := by
        rw [rivalExitRun]
        simp only [hr, ↓reduceIte]
        rw [← hq, rivalExitRun_of_empty]
        · rfl
        · refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
          have hj' := mem_active_exitAt.1 (Finset.mem_of_mem_erase hj)
          refine hj'.2 ⟨Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, hj'.1⟩, ?_⟩
          rw [hall j hj'.1, hlow, hqi]
      refine ⟨hqi.symm, ?_, by rw [hrun, hqi]⟩
      rw [(englishRun_of_all_leave n hcard hall).2.2, hrun, hlow, hqi]
    · right
      refine ⟨hge, ?_⟩
      rw [englishRun_of_some_stay n hcard hall]
      refine englishRun_of_not_active σ n _ fun h => ?_
      exact (mem_active_exitAt.1 h).2 ⟨hi, hlow.symm⟩

/-- Whatever the strategies, a bidder either does not get the object or pays the price at which his
last rival would have dropped out had he stayed in throughout. -/
theorem english_price (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    (hi : i ∈ active s) (hn : (active s).card ≤ n) :
    (englishRun σ n s).1 i = 0 ∨ (englishRun σ n s).2 = rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hi⟩) (by omega)
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem hi
        rw [hr, Finset.card_empty] at this
        omega
      right
      rw [(englishRun_of_card_le_one σ n hcard).2.2, rivalExitRun_of_empty σ i _ hr]
    · rcases english_round σ n hi hr with ⟨hlt, heq⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
      · rw [heq, rivalExitRun]
        simp only [hr, ↓reduceIte]
        refine ih (mem_active_exitAt.2 ⟨hi, fun h => Finset.notMem_erase i _ h.1⟩) ?_
        have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s))
          (Finset.nonempty_iff_ne_empty.2 hr)
        omega
      · exact Or.inr h
      · exact Or.inl h

/-- The profit of a bidder who stays in until the price reaches his value `v`, from a state on in
which the price has not passed `v`. -/
theorem english_truthful_run (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    {v : ℝ} (hσ : σ i = fun _ => v) (hi : i ∈ active s) (hn : (active s).card ≤ n)
    (hv : s.price ≤ v) :
    (englishRun σ n s).1 i * (v - (englishRun σ n s).2) = max (v - rivalExitRun σ i n s) 0 := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hi⟩) (by omega)
  | succ n ih =>
    have hplan : planned σ s i = v := by simp [planned, hσ, hv]
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem hi
        rw [hr, Finset.card_empty] at this
        omega
      obtain ⟨h1, -, h3⟩ := englishRun_of_card_le_one σ n hcard
      rw [h1 i hi, h3, rivalExitRun_of_empty σ i _ hr, one_mul, max_eq_left (sub_nonneg.2 hv)]
    · rcases english_round σ n hi hr with ⟨hlt, heq⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
      · rw [heq, rivalExitRun]
        simp only [hr, ↓reduceIte]
        refine ih (mem_active_exitAt.2 ⟨hi, fun h => Finset.notMem_erase i _ h.1⟩) ?_ ?_
        · have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s))
            (Finset.nonempty_iff_ne_empty.2 hr)
          omega
        · rw [hplan] at hlt; exact hlt.le
      · rw [h1, h2, hplan, sub_self, mul_zero, max_self]
      · rw [h2, zero_mul, max_eq_right]
        rw [hplan] at h1
        have h3 : lowestExit σ s ((active s).erase i) ≤ rivalExitRun σ i (n + 1) s := by
          rw [rivalExitRun]
          simp only [hr, ↓reduceIte]
          exact price_le_rivalExitRun σ i n
            (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))
        linarith

omit [DecidableEq ι] in
theorem active_englishStart : active (englishStart ι) = Finset.univ := by
  ext i; simp [mem_active, englishStart]

/-! ### Private values: staying in until one's value -/

/-- **p. 4** (Krishna): with a private value `v ≥ 0`, staying in until the price reaches `v` yields
`max(v - p, 0)`, where `p` is the price at which the last rival drops out if the bidder stays
in. -/
theorem english_payoff_truthful (σ : ι → EnglishStrategy ι) (i : ι) {v : ℝ} (hv : 0 ≤ v) :
    englishPayoff (Function.update σ i fun _ => v) i v = max (v - rivalExit σ i) 0 := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have h := english_truthful_run (Function.update σ i fun _ => v) (Fintype.card ι)
    (Function.update_self i _ _) hi (by rw [active_englishStart, Finset.card_univ]) hv
  rw [rivalExitRun_update] at h
  exact h

/-- **p. 4** (Krishna): with private values, no strategy in the English auction, however it uses the
information about the others' exits, does better than staying in until the price reaches one's
value. This holds against all strategies of the others. -/
theorem claim_1_c (σ : ι → EnglishStrategy ι) (i : ι) (τ : EnglishStrategy ι) {v : ℝ}
    (hv : 0 ≤ v) : englishPayoff (Function.update σ i τ) i v ≤
      englishPayoff (Function.update σ i fun _ => v) i v := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  rw [english_payoff_truthful σ i hv]
  have h := english_price (Function.update σ i τ) (Fintype.card ι) hi
    (by rw [active_englishStart, Finset.card_univ])
  rw [rivalExitRun_update] at h
  have hw := englishRun_mem_Icc (Function.update σ i τ) (Fintype.card ι) (englishStart ι) i
  unfold englishPayoff englishOutcome
  rcases h with h | h
  · rw [h, zero_mul]; exact le_max_right _ _
  · rw [h]
    change _ * (v - rivalExit σ i) ≤ _
    rcases le_total (v - rivalExit σ i) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h0).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h0 hw.2).trans (le_max_left _ _)

/-! ### Fixed drop-out prices: the second-price outcome -/

/-- If the rivals of `i` have fixed drop-out prices `b_j`, the last of them leaves at the highest of
these. -/
theorem rivalExitRun_const [Nontrivial ι] {σ : ι → EnglishStrategy ι} {b : ι → ℝ} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = fun _ => b j) (n : ℕ) {s : ClockState ι}
    (hn : ((active s).erase i).card ≤ n) (hout : ∀ j, j ≠ i → j ∉ active s → b j ≤ s.price)
    (hin : ∀ j, j ≠ i → j ∈ active s → s.price ≤ b j)
    (hend : (active s).erase i = ∅ → s.price = highestRival b i) :
    rivalExitRun σ i n s = highestRival b i := by
  induction n generalizing s with
  | zero =>
    have h : (active s).erase i = ∅ := Finset.card_eq_zero.1 (by omega)
    exact hend h
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · rw [rivalExitRun_of_empty σ i _ hr]; exact hend hr
    · rw [rivalExitRun]
      simp only [hr, ↓reduceIte]
      have hne := Finset.nonempty_iff_ne_empty.2 hr
      have hplan : ∀ j, j ≠ i → j ∈ active s → planned σ s j = b j := fun j hj hja => by
        simp [planned, hσ j hj, hin j hj hja]
      set q := lowestExit σ s ((active s).erase i) with hq
      obtain ⟨k, hk, hkq⟩ := exists_lowestExit σ s hne
      have hki := Finset.ne_of_mem_erase hk
      have hkb : q = b k := by rw [hq, hkq, hplan k hki (Finset.mem_of_mem_erase hk)]
      have hqle : ∀ j, j ≠ i → j ∈ active s → q ≤ b j := fun j hj hja => by
        rw [← hplan j hj hja]; exact lowestExit_le σ s (Finset.mem_erase.2 ⟨hj, hja⟩)
      have hout' : ∀ j, j ≠ i → j ∉ active (exitAt σ s ((active s).erase i) q) → b j ≤ q := by
        intro j hj hja
        by_cases h : j ∈ active s
        · by_contra hlt
          refine hja (mem_active_exitAt.2 ⟨h, fun h' => hlt ?_⟩)
          rw [← hplan j hj h, h'.2]
        · exact (hout j hj h).trans (price_le_lowestExit σ s _)
      refine ih ?_ hout' (fun j hj hja => hqle j hj (mem_active_exitAt.1 hja).1) fun h => ?_
      · have hsub : (active (exitAt σ s ((active s).erase i) q)).erase i ⊂ (active s).erase i := by
          refine ⟨Finset.erase_subset_erase i fun j hj => (mem_active_exitAt.1 hj).1, fun h => ?_⟩
          exact (mem_active_exitAt.1 (Finset.mem_of_mem_erase (h hk))).2 ⟨hk, hkq.symm⟩
        have := Finset.card_lt_card hsub
        omega
      · refine le_antisymm ?_ ?_
        · change q ≤ _
          rw [hkb]; exact le_highestRival b hki
        · refine (highestRival_le_iff b i _).2 fun j hj => hout' j hj fun hja => ?_
          have : j ∈ (active (exitAt σ s ((active s).erase i) q)).erase i :=
            Finset.mem_erase.2 ⟨hj, hja⟩
          rw [h] at this
          exact Finset.notMem_empty j this

omit [DecidableEq ι] in
/-- If everybody has a fixed drop-out price `b_j ≥ 0`, the object goes to those with the highest
one, with equal probability. -/
theorem englishRun_const {σ : ι → EnglishStrategy ι} {b : ι → ℝ} (hσ : ∀ j, σ j = fun _ => b j)
    (hb : ∀ j, 0 ≤ b j) (n : ℕ) {s : ClockState ι} (hn : (active s).card ≤ n)
    (hne : (active s).Nonempty) (hin : ∀ j ∈ active s, s.price ≤ b j)
    (hout : ∀ j, j ∉ active s → ∀ k ∈ active s, b j < b k) (i : ι) :
    (englishRun σ n s).1 i = winProb 0 b i := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 hne) (by omega)
  | succ n ih =>
    have hplan : ∀ j ∈ active s, planned σ s j = b j := fun j hj => by
      simp [planned, hσ j, hin j hj]
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s)
      · have hw : winners 0 b = active s := by
          ext j
          rw [mem_winners]
          constructor
          · intro hj
            by_contra hja
            obtain ⟨k, hk⟩ := hne
            exact absurd (hj.2 k) (not_le.2 (hout j hja k hk))
          · intro hj
            refine ⟨hb j, fun k => ?_⟩
            by_cases hk : k ∈ active s
            · rw [← hplan k hk, ← hplan j hj, hall k hk, hall j hj]
            · exact (hout k hk j hj).le
        obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        by_cases hi : i ∈ active s
        · rw [h1 i hi, winProb_of_mem (hw ▸ hi), hw]
        · rw [h2 i hi, winProb_of_notMem (hw ▸ hi)]
      · rw [englishRun_of_some_stay n h hall]
        have hlow : ∀ j ∈ active s, lowestExit σ s (active s) ≤ b j := fun j hj =>
          hplan j hj ▸ lowestExit_le σ s hj
        have hstay : ∀ j, j ∈ active (exitAt σ s (active s) (lowestExit σ s (active s))) →
            lowestExit σ s (active s) < b j := fun j hj => by
          obtain ⟨h1, h2⟩ := mem_active_exitAt.1 hj
          refine lt_of_le_of_ne (hlow j h1) fun h3 => h2 ⟨h1, ?_⟩
          rw [hplan j h1, h3]
        refine ih ?_ ?_ (fun j hj => (hstay j hj).le) fun j hj k hk => ?_
        · have := card_active_exitAt_lt (σ := σ) (Finset.Subset.refl (active s)) hne
          omega
        · push Not at hall
          obtain ⟨j, hj, hjq⟩ := hall
          exact ⟨j, mem_active_exitAt.2 ⟨hj, fun h' => hjq h'.2⟩⟩
        · by_cases hja : j ∈ active s
          · have : planned σ s j = lowestExit σ s (active s) := by
              by_contra hne'
              exact hj (mem_active_exitAt.2 ⟨hja, fun h' => hne' h'.2⟩)
            rw [← hplan j hja, this]
            exact hstay k hk
          · exact hout j hja k (mem_active_exitAt.1 hk).1
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (le_antisymm h (Finset.card_pos.2 hne))
      obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      have hka : k ∈ active s := by rw [hk]; exact Finset.mem_singleton_self k
      have hlt : ∀ j, j ≠ k → b j < b k := fun j hj =>
        hout j (by rw [hk]; exact fun h' => hj (Finset.mem_singleton.1 h')) k hka
      by_cases hi : i = k
      · rw [hi, h1 k hka, winProb_of_forall_lt (hb k) hlt]
      · rw [h2 i (by rw [hk]; exact fun h' => hi (Finset.mem_singleton.1 h')),
          winProb_of_lt (hlt i hi)]

/-- **p. 4** (Krishna), and the remark on proxy bidding (p. 8): if every bidder `j` stays in until a
fixed price `b_j ≥ 0`, the English auction has the outcome of the second-price auction with the
bids `b_j`. The object goes to the same bidders with the same probabilities, whoever gets it pays
the same price, the highest of the others' `b_j`, and all payoffs are the same. -/
theorem claim_1_d [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (i : ι) :
    (englishOutcome fun j _ => b j).1 i = winProb 0 b i ∧
      (0 < winProb 0 b i → (englishOutcome fun j _ => b j).2 = highestRival b i) ∧
      ∀ v, englishPayoff (fun j _ => b j) i v = (secondPrice ι 0).payoff b i v := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have hcard : (active (englishStart ι)).card ≤ Fintype.card ι := by
    rw [active_englishStart, Finset.card_univ]
  have hall : ∀ j : ι, j ∈ active (englishStart ι) := fun j => by
    rw [active_englishStart]; exact Finset.mem_univ j
  have h1 : (englishOutcome fun j _ => b j).1 i = winProb 0 b i :=
    englishRun_const (σ := fun j _ => b j) (fun _ => rfl) hb _ hcard ⟨i, hi⟩ (fun j _ => hb j)
      (fun j hj => absurd (hall j) hj) i
  have h2 : 0 < winProb 0 b i → (englishOutcome fun j _ => b j).2 = highestRival b i := by
    intro hpos
    rcases english_price (fun j _ => b j) (Fintype.card ι) hi hcard with h | h
    · exact absurd (h1.symm.trans h) hpos.ne'
    · refine h.trans (rivalExitRun_const (fun _ _ => rfl) _
        ((Finset.card_erase_le).trans hcard) (fun j _ hj => absurd (hall j) hj)
        (fun j _ _ => hb j) fun hempty => ?_)
      obtain ⟨j, hj⟩ := exists_ne i
      have : j ∈ (active (englishStart ι)).erase i := Finset.mem_erase.2 ⟨hj, hall j⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty j)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [secondPrice_payoff, englishPayoff, h1]
  by_cases hpos : 0 < winProb 0 b i
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [h2 hpos, max_eq_right (hj ▸ hb j)]
  · rw [le_antisymm (not_lt.1 hpos) (winProb_nonneg _ _ _), zero_mul, zero_mul]

/-- **p. 4** (Krishna): it cannot be optimal to plan to leave before or after the price reaches the
value `v`. A bidder who stays in until `z ≠ v` does strictly worse than with `v` if the others
leave halfway between `z` and `v`: he forgoes a gain or makes a loss. -/
theorem claim_1_c_strict [Nontrivial ι] {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (hne : z ≠ v)
    (i : ι) :
    englishPayoff (Function.update (fun _ _ => (z + v) / 2) i fun _ => z) i v <
      englishPayoff (Function.update (fun _ _ => (z + v) / 2) i fun _ => v) i v := by
  have h : ∀ c : ℝ, (Function.update (fun (_ : ι) (_ : ClockState ι) => (z + v) / 2) i fun _ => c) =
      fun j _ => Function.update (fun _ => (z + v) / 2) i c j := by
    intro c
    funext j s
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hb : ∀ c : ℝ, 0 ≤ c → ∀ j, 0 ≤ Function.update (fun _ : ι => (z + v) / 2) i c j := by
    intro c hc j
    by_cases hj : j = i
    · subst hj; simpa using hc
    · rw [Function.update_of_ne hj]; linarith
  rw [h, h, (claim_1_d (hb z hz) i).2.2, (claim_1_d (hb v hv) i).2.2]
  exact secondPrice_payoff_lt_self hv hz hne i

/-! ### The English auction as a game of incomplete information -/

omit [DecidableEq ι] in
/-- The English auction with private values in the set `V` (such as `[0, ω]`) and any joint
distribution of the values. The strategies map values to history-dependent exit plans. -/
noncomputable def englishGame {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => EnglishStrategy ι) (fun _ : ι => V) where
  signals := S
  payoff i σ x := englishPayoff σ i (x i)

/-- **p. 4** (Krishna): with private values, "stay in until the price reaches the value" is optimal
for every bidder, whatever the values and whatever strategies the others follow. It is not
dominant in the strict sense of Appendix F, because a strategy that differs from it only after
histories that cannot occur is a duplicate. -/
theorem english_isAlwaysOptimal {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (i : ι) :
    (englishGame S).IsAlwaysOptimal i fun x _ => (x : ℝ) :=
  fun x σ τ => claim_1_c σ i τ (hV (x i).2)

/-- Staying in until the price reaches one's value is an ex post equilibrium of the English auction,
and so a Bayesian-Nash equilibrium, for any joint distribution of the values. -/
theorem english_isExPost [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (englishGame S).IsExPost fun _ x _ => (x : ℝ) := by
  have hreg := IncompleteGame.noRegret_of_isAlwaysOptimal fun i => english_isAlwaysOptimal hV S i
  refine ⟨fun i t τ => ?_, hreg⟩
  have hK := (S.post_spec i).markov
  have : IsProbabilityMeasure (((englishGame S).post i) t) := hK.isProbabilityMeasure t
  -- the truthful payoff is that of the second-price auction
  have hv : ∀ x : ι → V, ∀ j, 0 ≤ ((x j : V) : ℝ) := fun x j => hV (x j).2
  have hc : Measurable fun x : ι → V => fun j => ((x j : V) : ℝ) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hi : Measurable fun x : ι → V => ((x i : V) : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hm := ((secondPrice_isMeasurable (ι := ι) 0).payoff i).comp (hc.prodMk hi)
  have hself : (englishGame S).interim (fun _ x _ => (x : ℝ)) i t (fun _ => (t : ℝ)) =
      ∫ x, (secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i)
        ∂((englishGame S).post i t) :=
    ((englishGame S).interim_self (fun _ x _ => (x : ℝ)) i t).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => (claim_1_d (hv x) i).2.2 _))
  have hnonneg : ∀ x : ι → V, 0 ≤ (secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i) := by
    intro x
    have h := secondPrice_payoff_self 0 (fun j => ((x j : V) : ℝ)) i (x i)
    rw [Function.update_eq_self i (fun j => ((x j : V) : ℝ))] at h
    rw [h]; exact le_max_right _ _
  rw [hself]
  by_cases hint : Integrable ((englishGame S).devPayoff (fun _ x _ => (x : ℝ)) i τ)
      ((englishGame S).post i t)
  · refine integral_mono_ae hint ?_ ?_
    · refine Integrable.of_bound (C := |(t : ℝ)| + (|0| + |(t : ℝ)|)) hm.aestronglyMeasurable ?_
      filter_upwards [(S.post_spec i).own t] with x hx
      have h := abs_secondPrice_payoff_le 0 (fun j => ((x j : V) : ℝ)) i (x i)
      rw [hx] at h
      rw [Real.norm_eq_abs]
      change |(secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i)| ≤ _
      rw [hx]
      exact h
    · refine Filter.Eventually.of_forall fun x => ?_
      have h := hreg i x τ
      exact h.trans_eq ((claim_1_d (hv x) i).2.2 _)
  · rw [IncompleteGame.interim, integral_undef hint]
    exact integral_nonneg hnonneg

/-- **§1.3** (Krishna, p. 4): with private values the English and the second-price auction are
equivalent in the sense that the optimal strategies, staying in until one's value and bidding
one's value, lead to the same winners, the same price and the same payoffs at all values. The
object goes to a bidder with the highest value at the second-highest value. -/
theorem english_second_price_outcome [Nontrivial ι] (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    (englishOutcome fun j _ => x j).1 i = winProb 0 x i ∧
      (0 < winProb 0 x i →
        (∀ j, x j ≤ x i) ∧ (englishOutcome fun j _ => x j).2 = orderStat 2 x) ∧
      englishPayoff (fun j _ => x j) i (x i) = (secondPrice ι 0).payoff x i (x i) := by
  obtain ⟨h1, h2, h3⟩ := claim_1_d hx i
  refine ⟨h1, fun h => ?_, h3 _⟩
  have hmax := (mem_winners.1 (winProb_pos_iff.1 h)).2
  exact ⟨hmax, (h2 h).trans (highestRival_eq_orderStat_two hmax)⟩

/-! ### In what sense the equivalence is weak -/

omit [DecidableEq ι] in
/-- With two bidders the outcome depends only on the initial exit plans, since the first exit ends
the auction. -/
theorem englishOutcome_two (h2 : Fintype.card ι = 2) {σ τ : ι → EnglishStrategy ι}
    (h : ∀ i, planned σ (englishStart ι) i = planned τ (englishStart ι) i) :
    englishOutcome σ = englishOutcome τ := by
  have hcard : (active (englishStart ι)).card = 2 := by
    rw [active_englishStart, Finset.card_univ, h2]
  have hp : planned σ (englishStart ι) = planned τ (englishStart ι) := funext h
  have hlow : lowestExit σ (englishStart ι) (active (englishStart ι)) =
      lowestExit τ (englishStart ι) (active (englishStart ι)) := by
    unfold lowestExit; rw [hp]
  have hne : (active (englishStart ι)).Nonempty := Finset.card_pos.1 (by omega)
  unfold englishOutcome
  rw [h2]
  by_cases hall : ∀ i ∈ active (englishStart ι), planned σ (englishStart ι) i =
      lowestExit σ (englishStart ι) (active (englishStart ι))
  · have hall' : ∀ i ∈ active (englishStart ι), planned τ (englishStart ι) i =
        lowestExit τ (englishStart ι) (active (englishStart ι)) := by rwa [← hp, ← hlow]
    obtain ⟨a1, a2, a3⟩ := englishRun_of_all_leave 1 (by omega) hall
    obtain ⟨b1, b2, b3⟩ := englishRun_of_all_leave 1 (by omega) hall'
    refine Prod.ext (funext fun i => ?_) (by rw [a3, b3, hlow])
    by_cases hi : i ∈ active (englishStart ι)
    · rw [a1 i hi, b1 i hi]
    · rw [a2 i hi, b2 i hi]
  · have hall' : ¬ ∀ i ∈ active (englishStart ι), planned τ (englishStart ι) i =
        lowestExit τ (englishStart ι) (active (englishStart ι)) := by rwa [← hp, ← hlow]
    have hstate : ∀ q, exitAt σ (englishStart ι) (active (englishStart ι)) q =
        exitAt τ (englishStart ι) (active (englishStart ι)) q := by
      intro q; unfold exitAt; rw [hp]
    rw [englishRun_of_some_stay 1 (by omega) hall, englishRun_of_some_stay 1 (by omega) hall',
      hlow, hstate]
    have hlt := card_active_exitAt_lt (σ := τ) (Finset.Subset.refl (active (englishStart ι))) hne
    obtain ⟨a1, a2, a3⟩ := englishRun_of_card_le_one σ 0
      (s := exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι)))) (by omega)
    obtain ⟨b1, b2, b3⟩ := englishRun_of_card_le_one τ 0
      (s := exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι)))) (by omega)
    refine Prod.ext (funext fun i => ?_) (by rw [a3, b3])
    by_cases hi : i ∈ active (exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι))))
    · rw [a1 i hi, b1 i hi]
    · rw [a2 i hi, b2 i hi]

/-- With exactly two bidders the English and the second-price auction are strategically equivalent:
a strategy in the English auction amounts to its initial exit price. So the statement on p. 4 that
they are not strategically equivalent needs at least three bidders. -/
theorem claim_1_f (h2 : Fintype.card ι = 2) {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    StrategicallyEquivalent (englishGame S) (secondPriceGame S) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun i τ b => (b : ℝ) = max 0 (τ (englishStart ι)), rfl, fun i τ => ?_, fun i b => ?_,
    fun i σ b x h => ?_⟩
  · exact ⟨⟨max 0 (τ (englishStart ι)), Set.mem_Ici.2 (le_max_left _ _)⟩, rfl⟩
  · exact ⟨fun _ => (b : ℝ), (max_eq_right b.2).symm⟩
  · have h1 : englishOutcome σ = englishOutcome fun j _ => (b j : ℝ) := by
      refine englishOutcome_two h2 fun j => ?_
      have hj : (b j : ℝ) = max 0 (σ j (englishStart ι)) := h j
      simp [planned, englishStart, hj]
    have h3 := (claim_1_d (b := fun j => (b j : ℝ)) (fun j => (b j).2) i).2.2 (x i)
    change englishPayoff σ i (x i) = (secondPrice ι 0).payoff (fun j => (b j : ℝ)) i (x i)
    rw [← h3, englishPayoff, h1, englishPayoff]

/-- In a second-price auction in which all values are equal, two bidders cannot swap the roles of
winner and loser when a third one changes his bid. -/
theorem secondPrice_no_swap [Nontrivial ι] {b b' : ι → ℝ} {i j : ι} {v : ℝ} (hi : b' i = b i)
    (hj : b' j = b j) (h1 : 0 < (secondPrice ι 0).payoff b j v)
    (h2 : (secondPrice ι 0).payoff b i v = 0) (h3 : 0 < (secondPrice ι 0).payoff b' i v) :
    False := by
  have win : ∀ (c : ι → ℝ) k, 0 < (secondPrice ι 0).payoff c k v → k ∈ winners 0 c := by
    intro c k h
    by_contra hk
    rw [secondPrice_payoff, winProb_of_notMem hk, zero_mul] at h
    exact lt_irrefl _ h
  have hjw := mem_winners.1 (win b j h1)
  have hiw := mem_winners.1 (win b' i h3)
  have hij : b i = b j := le_antisymm (hjw.2 i) (by rw [← hi, ← hj]; exact hiw.2 j)
  have hib : i ∈ winners 0 b := mem_winners.2 ⟨hij ▸ hjw.1, fun k => hij ▸ hjw.2 k⟩
  have hrival : highestRival b i = highestRival b j := by
    rw [highestRival_eq_orderStat_two (mem_winners.1 hib).2, highestRival_eq_orderStat_two hjw.2]
  rw [secondPrice_payoff] at h1 h2
  rw [winProb_of_mem hib, hrival, ← winProb_of_mem (win b j (by rwa [secondPrice_payoff]))] at h2
  exact h1.ne' h2

omit [DecidableEq ι] in
/-- One round in which only bidder `k` drops out, at the price `q`. -/
theorem englishRun_single_exit (σ : ι → EnglishStrategy ι) (n : ℕ) {s t : ClockState ι} {k : ι}
    {q : ℝ} (hk : k ∈ active s) (hq : planned σ s k = q)
    (hstay : ∀ j ∈ active s, j ≠ k → q < planned σ s j) (hother : ∃ j ∈ active s, j ≠ k)
    (hprice : t.price = q) (hexit : t.exit k = some q) (hrest : ∀ j, j ≠ k → t.exit j = s.exit j) :
    englishRun σ (n + 1) s = englishRun σ n t := by
  classical
  obtain ⟨j, hj, hjk⟩ := hother
  have hlow : lowestExit σ s (active s) = q := lowestExit_eq hk hq fun l hl => by
    by_cases hlk : l = k
    · rw [hlk, hq]
    · exact (hstay l hl hlk).le
  rw [englishRun_of_some_stay n (Finset.one_lt_card.2 ⟨j, hj, k, hk, hjk⟩)
    fun h => absurd (h j hj) (by rw [hlow]; exact (hstay j hj hjk).ne'), hlow]
  congr 1
  obtain ⟨e, p⟩ := t
  simp only at hprice hexit hrest
  subst hprice
  unfold exitAt
  congr 1
  funext l
  by_cases hlk : l = k
  · subst hlk; simp [hk, hq, hexit]
  · rw [hrest l hlk]
    by_cases hl : l ∈ active s
    · simp [(hstay l hl hlk).ne']
    · simp [hl]

/-- **§1.3** (Krishna, p. 4): the English and the second-price auction are not strategically
equivalent. With three bidders with the same value `10`, let bidder `0` stay in until `5`, and let
bidder `1` stay in until `7`, except that he leaves at once if bidder `2` leaves at `2`. Then `1`
wins if bidder `2` leaves at `1`, and `0` wins if bidder `2` leaves at `2`. No bids of `0` and `1`
in a second-price auction have this property. -/
theorem claim_1_e {V : Set ℝ} (hV : (10 : ℝ) ∈ V) (S : SignalStructure fun _ : Fin 3 => V) :
    ¬ StrategicallyEquivalent (englishGame S) (secondPriceGame S) := by
  rintro ⟨R, hR⟩
  set τ₀ : EnglishStrategy (Fin 3) := fun _ => 5
  set τ₁ : EnglishStrategy (Fin 3) := fun s => open Classical in
    if s.exit 2 = some 2 then 0 else 7 with hτ₁
  set τ : ℝ → EnglishStrategy (Fin 3) := fun q _ => q
  set σ : ℝ → Fin 3 → EnglishStrategy (Fin 3) := fun q => ![τ₀, τ₁, τ q] with hσ
  -- first round: bidder `2` leaves at `q`
  have first : ∀ q, 0 ≤ q → q < 5 → englishOutcome (σ q) =
      englishRun (σ q) 2 ⟨![none, none, some q], q⟩ := by
    intro q h0 h5
    refine englishRun_single_exit (σ q) 2 (k := 2) (q := q) (by simp [active_englishStart]) ?_ ?_
      ⟨0, by simp [active_englishStart], by decide⟩ rfl rfl ?_
    · simp [planned, englishStart, hσ, τ, h0]
    · intro j _ hj
      fin_cases j
      · simp [planned, englishStart, hσ, τ₀, h5]
      · simp only [planned, englishStart, hσ, hτ₁]
        simp
        linarith
      · exact absurd rfl hj
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj
  -- if `2` leaves at `1`, bidder `0` leaves next, at `5`
  have hA : englishOutcome (σ 1) =
      englishRun (σ 1) 1 ⟨![some 5, none, some 1], 5⟩ := by
    rw [first 1 (by norm_num) (by norm_num)]
    refine englishRun_single_exit (σ 1) 1 (k := 0) (q := 5) (by simp [mem_active]) ?_ ?_
      ⟨1, by simp [mem_active], by decide⟩ rfl rfl ?_
    · simp [planned, hσ, τ₀]
    · intro j hj hj0
      fin_cases j
      · exact absurd rfl hj0
      · simp only [planned, hσ, hτ₁]
        simp
        norm_num
      · simp [mem_active] at hj
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  -- if `2` leaves at `2`, bidder `1` leaves next, at once
  have hB : englishOutcome (σ 2) =
      englishRun (σ 2) 1 ⟨![none, some 2, some 2], 2⟩ := by
    rw [first 2 (by norm_num) (by norm_num)]
    refine englishRun_single_exit (σ 2) 1 (k := 1) (q := 2) (by simp [mem_active]) ?_ ?_
      ⟨0, by simp [mem_active], by decide⟩ rfl rfl ?_
    · simp [planned, hσ, hτ₁]
    · intro j hj hj0
      fin_cases j
      · simp [planned, hσ, τ₀]; norm_num
      · exact absurd rfl hj0
      · simp [mem_active] at hj
    · intro j hj
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  have actA : active (⟨![some 5, none, some 1], 5⟩ : ClockState (Fin 3)) = {1} := by
    ext j; fin_cases j <;> simp [mem_active]
  have actB : active (⟨![none, some 2, some 2], 2⟩ : ClockState (Fin 3)) = {0} := by
    ext j; fin_cases j <;> simp [mem_active]
  obtain ⟨a1, a2, a3⟩ := englishRun_of_card_le_one (σ 1) 0
    (s := ⟨![some 5, none, some 1], 5⟩) (by rw [actA]; simp)
  obtain ⟨b1, b2, b3⟩ := englishRun_of_card_le_one (σ 2) 0
    (s := ⟨![none, some 2, some 2], 2⟩) (by rw [actB]; simp)
  have payA1 : englishPayoff (σ 1) 1 10 = 5 := by
    rw [englishPayoff, hA, a1 1 (by rw [actA]; simp), a3]; norm_num
  have payA0 : englishPayoff (σ 1) 0 10 = 0 := by
    rw [englishPayoff, hA, a2 0 (by rw [actA]; simp), zero_mul]
  have payB0 : englishPayoff (σ 2) 0 10 = 8 := by
    rw [englishPayoff, hB, b1 0 (by rw [actB]; simp), b3]; norm_num
  -- matching bids
  obtain ⟨c₀, hc₀⟩ := hR.left 0 τ₀
  obtain ⟨c₁, hc₁⟩ := hR.left 1 τ₁
  obtain ⟨d, hd⟩ := hR.left 2 (τ 1)
  obtain ⟨d', hd'⟩ := hR.left 2 (τ 2)
  have match1 : ∀ j, R j (σ 1 j) ((![c₀, c₁, d] : Fin 3 → Set.Ici (0 : ℝ)) j) := by
    intro j; fin_cases j
    · exact hc₀
    · exact hc₁
    · exact hd
  have match2 : ∀ j, R j (σ 2 j) ((![c₀, c₁, d'] : Fin 3 → Set.Ici (0 : ℝ)) j) := by
    intro j; fin_cases j
    · exact hc₀
    · exact hc₁
    · exact hd'
  have p1 := fun i => hR.payoff i _ _ (fun _ => ⟨10, hV⟩) match1
  have p2 := fun i => hR.payoff i _ _ (fun _ => ⟨10, hV⟩) match2
  simp only [englishGame, secondPriceGame] at p1 p2
  refine secondPrice_no_swap (i := 0) (j := 1) (v := 10)
    (b := fun j => ((![c₀, c₁, d] : Fin 3 → Set.Ici (0 : ℝ)) j : ℝ))
    (b' := fun j => ((![c₀, c₁, d'] : Fin 3 → Set.Ici (0 : ℝ)) j : ℝ)) rfl rfl ?_ ?_ ?_
  · rw [← p1 1, payA1]; norm_num
  · rw [← p1 0, payA0]
  · rw [← p2 0, payB0]; norm_num

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions in which only bidders with values above a threshold take part

Tools for Krishna, *Auction Theory*, §2.4-§2.5 and Problem 2.4 (pp. 17-25).

With a reserve price or an entry fee, the bidders with values below some `r ≥ 0` stay out. In all
the auctions of §2.4-§2.5 the expected payment of a bidder with value `x ≥ r` is then

`thresholdPayment D N r x = r G(r) + ∫_r^x y g(y) dy`, where `G = F^{N-1}`, `g = G'`.

* `thresholdPayment_eq`: this is `x G(x) - ∫_r^x G`; `threshold_loss`: with these payments nobody
  gains by imitating another value or by coming in at the threshold.
* `isSymmetricEq_of_threshold`: a strictly increasing strategy with these expected payments is a
  symmetric equilibrium of any auction in which higher bids cost more and winning costs at least
  `r` in expectation. All deviations are covered, including bids outside the range of the
  strategy.
* `integral_winProb_mul`: expectations of functions of the highest rival value on the event of
  winning.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The payment function -/

/-- `r G(r) + ∫_r^x y g(y) dy`, the expected payment in (2.9) and (2.10). -/
noncomputable def thresholdPayment (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  r * D.F r ^ (N - 1) + ∫ y in r..x, y * highestPDF D (N - 1) y

theorem intervalIntegrable_id_mul_highestPDF (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    IntervalIntegrable (fun y => y * highestPDF D (N - 1) y) volume a b :=
  (highestDist D (N - 1) (by omega)).intervalIntegrable_id_mul_f a b

/-- Integration by parts: `r G(r) + ∫_r^x y g(y) dy = x G(x) - ∫_r^x G(y) dy`. -/
theorem thresholdPayment_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : 0 ≤ x) :
    thresholdPayment D N r x = x * D.F x ^ (N - 1) - ∫ y in r..x, D.F y ^ (N - 1) := by
  have hm : 1 ≤ N - 1 := by omega
  have h1 := (highestDist D (N - 1) hm).integral_id_mul_f hx
  have h2 := (highestDist D (N - 1) hm).integral_id_mul_f hr
  simp only [highestDist_F] at h1 h2
  have hi := intervalIntegrable_id_mul_highestPDF D hN
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x)
  have hc : ∀ a b, IntervalIntegrable (fun y => D.F y ^ (N - 1)) volume a b :=
    fun a b => (D.F_continuous.pow _).intervalIntegrable a b
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hc 0 r) (hc r x)
  have h1' : ∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y =
      x * D.F x ^ (N - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) := h1
  have h2' : ∫ y in (0 : ℝ)..r, y * highestPDF D (N - 1) y =
      r * D.F r ^ (N - 1) - ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := h2
  unfold thresholdPayment
  linarith

theorem thresholdPayment_self (D : ValueDist) (N : ℕ) (r : ℝ) :
    thresholdPayment D N r r = r * D.F r ^ (N - 1) := by
  rw [thresholdPayment, intervalIntegral.integral_same, add_zero]

/-- Without a threshold the expected payment is `∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]`. -/
theorem thresholdPayment_zero (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    thresholdPayment D N 0 x = D.F x ^ (N - 1) * firstPriceBid D N x := by
  rw [thresholdPayment_eq D hN le_rfl hx, firstPriceBid_F_mul D hN hx]

/-- The profit `x G(x) - T(x) = ∫_r^x G` of a participant is nonnegative. -/
theorem threshold_profit_nonneg (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : 0 ≤ D.F x ^ (N - 1) * x - thresholdPayment D N r x := by
  rw [thresholdPayment_eq D hN hr (hr.trans hx)]
  have := intervalIntegral.integral_nonneg (μ := volume) hx
    fun y _ => pow_nonneg (D.F_nonneg y) (N - 1)
  linarith

/-- A bidder with value `x ≥ r` does not gain by imitating a value `z ≥ r`, and one with value
`x < r` makes a loss by imitating it. -/
theorem threshold_loss (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x z : ℝ} (hr : 0 ≤ r)
    (hz : r ≤ z) :
    (r ≤ x → D.F z ^ (N - 1) * x - thresholdPayment D N r z ≤
        D.F x ^ (N - 1) * x - thresholdPayment D N r x) ∧
      (x ≤ r → D.F z ^ (N - 1) * x - thresholdPayment D N r z ≤
        D.F r ^ (N - 1) * (x - r)) := by
  have hc : ∀ a b, IntervalIntegrable (fun y => D.F y ^ (N - 1)) volume a b :=
    fun a b => (D.F_continuous.pow _).intervalIntegrable a b
  have hm : Monotone fun y => D.F y ^ (N - 1) := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [thresholdPayment_eq D hN hr (hr.trans hz), thresholdPayment_eq D hN hr (hr.trans hx)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hc r x) (hc x z)
    rcases le_total x z with h | h
    · have h2 := intervalIntegral.integral_mono_on h (hc x z)
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      linarith
    · have h2 := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) (hc z x)
        fun t ht => hm ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [intervalIntegral.integral_symm z x] at h1
      linarith
  · rw [thresholdPayment_eq D hN hr (hr.trans hz)]
    have h2 := intervalIntegral.integral_mono_on hz (hc r z)
      (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : D.F r ^ (N - 1) ≤ D.F z ^ (N - 1) := hm hz
    nlinarith

/-- `r G(x) ≤ T(x)`: on average a participant pays at least `r` when he wins. -/
theorem threshold_le_payment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : r * D.F x ^ (N - 1) ≤ thresholdPayment D N r x := by
  have := (threshold_loss D hN hr hx (x := r)).1 le_rfl
  rw [thresholdPayment_self] at this
  linarith

/-- The payment rises by at least `x (G(y) - G(x))` between two values `r ≤ x ≤ y`. -/
theorem threshold_increment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x y : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) (hxy : x ≤ y) :
    x * (D.F y ^ (N - 1) - D.F x ^ (N - 1)) ≤
      thresholdPayment D N r y - thresholdPayment D N r x := by
  have := (threshold_loss D hN hr (hx.trans hxy) (x := x)).1 hx
  linarith

/-- `T(x) = ∫₀ˣ max{y, r} g(y) dy`: the winner pays the highest rival value, or `r` if that is
larger. -/
theorem integral_max_highestPDF (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) :
    ∫ y in (0 : ℝ)..x, max y r * highestPDF D (N - 1) y = thresholdPayment D N r x := by
  have hm : 1 ≤ N - 1 := by omega
  have hi := intervalIntegrable_id_mul_highestPDF D hN
  have hg : ∀ a b, IntervalIntegrable (highestPDF D (N - 1)) volume a b := fun a b =>
    (highestPDF_integrable D hm).1.intervalIntegrable
  have e1 : ∀ y ∈ Set.uIcc 0 r, max y r * highestPDF D (N - 1) y = r * highestPDF D (N - 1) y :=
    fun y hy => by rw [Set.uIcc_of_le hr] at hy; rw [max_eq_right hy.2]
  have e2 : ∀ y ∈ Set.uIcc r x, max y r * highestPDF D (N - 1) y = y * highestPDF D (N - 1) y :=
    fun y hy => by rw [Set.uIcc_of_le hx] at hy; rw [max_eq_left hy.1]
  have i1 : IntervalIntegrable (fun y => max y r * highestPDF D (N - 1) y) volume 0 r :=
    ((hg 0 r).const_mul r).congr fun y hy => (e1 y (Set.uIoc_subset_uIcc hy)).symm
  have i2 : IntervalIntegrable (fun y => max y r * highestPDF D (N - 1) y) volume r x :=
    (hi r x).congr fun y hy => (e2 y (Set.uIoc_subset_uIcc hy)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_const_mul]
  have h := (highestDist D (N - 1) hm).F_eq_integral r
  rw [highestDist_F] at h
  rw [thresholdPayment, h]
  rfl

/-! ### Winning -/

/-- A higher own bid wins with a higher probability at any bids of the others. -/
theorem winProb_mono_own (ρ : ℝ) (b : ι → ℝ) (i : ι) :
    Monotone fun a => winProb ρ (Function.update b i a) i := by
  intro a a' h
  rcases h.eq_or_lt with h | h
  · rw [h]
  by_cases hw : i ∈ winners ρ (Function.update b i a)
  · have hw' := mem_winners.1 hw
    rw [Function.update_self] at hw'
    have : winProb ρ (Function.update b i a') i = 1 := by
      refine winProb_of_forall_lt (by rw [Function.update_self]; exact hw'.1.trans h.le)
        fun j hj => ?_
      have := hw'.2 j
      rw [Function.update_of_ne hj] at this
      rw [Function.update_self, Function.update_of_ne hj]
      exact this.trans_lt h
    simp only [this]
    exact winProb_le_one _ _ _
  · simp only [winProb_of_notMem hw]
    exact winProb_nonneg _ _ _

/-- The highest rival bid is the bid of the highest rival value. -/
theorem highestRival_comp [Nontrivial ι] {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S)
    {y : ι → ℝ} (hy : ∀ j, y j ∈ S) (i : ι) :
    highestRival (fun j => β (y j)) i = β (highestRival y i) := by
  obtain ⟨j, hj, h⟩ := exists_highestRival_eq y i
  rw [h]
  refine le_antisymm ((highestRival_le_iff _ i _).2 fun k hk => ?_)
    (le_highestRival (fun j => β (y j)) hj)
  exact hβ (hy k) (hy j) (h ▸ le_highestRival y hk)

omit [DecidableEq ι] in
/-- Almost surely all values lie in the open support. -/
theorem ae_values_mem (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport

/-- If the others follow the strictly increasing strategy `β`, a bidder who bids `β(z)` wins almost
surely iff `z` exceeds the highest rival value. -/
theorem winProb_ae_eq_highestRival [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hρ : ρ ≤ β z) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      winProb ρ (Function.update (fun j => β (y j)) i (β z)) i =
        (Set.Iio z).indicator (fun _ => 1) (highestRival y i) := by
  have := D.isProbabilityMeasure_law
  filter_upwards [winProb_ae_eq_indicator (β := fun _ => β) (μ := fun _ : ι => D.law) (i := i)
    hρ (fun j _ => law_eq_zero_of_strictMonoOn hβ _), ae_values_mem D] with y hy hy0
  rw [hy]
  have hiff : (∀ j, j ≠ i → β (y j) < β z) ↔ highestRival y i < z := by
    rw [highestRival_lt_iff]
    exact forall₂_congr fun j _ => hβ.lt_iff_lt (openSupport_subset_closedSupport _ (hy0 j)) hz
  by_cases h : highestRival y i < z
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < β z} from hiff.2 h),
      Set.indicator_of_mem (Set.mem_Iio.2 h)]
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < β z} from
        fun h' => h (hiff.1 h')),
      Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio z from h)]

/-- The expectation of `ψ(Y₁)` on the event that the bid `β(z)` wins is `∫₀ᶻ ψ(y) g(y) dy`, where
`g` is the density of the highest rival value `Y₁`. -/
theorem integral_winProb_mul [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hρ : ρ ≤ β z) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ y, winProb ρ (Function.update (fun j => β (y j)) i (β z)) i * ψ (highestRival y i)
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ y in (0 : ℝ)..z, ψ y * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have h1 : (fun y : ι → ℝ => winProb ρ (Function.update (fun j => β (y j)) i (β z)) i *
      ψ (highestRival y i)) =ᵐ[Measure.pi fun _ : ι => D.law]
        fun y => (Set.Iio z).indicator ψ (highestRival y i) := by
    filter_upwards [winProb_ae_eq_highestRival hβ i hz hρ] with y hy
    rw [hy]
    by_cases h : highestRival y i ∈ Set.Iio z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio z).indicator ψ) (measurable_highestRival i).aemeasurable
      (hψ.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival, integral_indicator measurableSet_Iio, ← highestDist_law D hN,
    setIntegral_law_Iio _ ψ hz.1]
  rfl

/-- If the bid `b` wins with positive probability, this probability is approximated by `G(z)` for
values `z` with `β(z) < b`. -/
theorem winChance_approx [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hb : ρ ≤ b) {ε : ℝ} (hε : 0 < ε) :
    winChance ρ (fun _ => D.law) (fun _ => β) i b ≤ ε ∨ ∃ z ∈ closedSupport D.ω, β z < b ∧
      winChance ρ (fun _ => D.law) (fun _ => β) i b < D.F z ^ (Fintype.card ι - 1) + ε := by
  have := D.isProbabilityMeasure_law
  have hm : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  rw [winChance_symmetric' hβ i hb]
  set m := Fintype.card ι - 1
  set p := D.law.real {y | β y < b} with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  -- values with `F ≤ c` have probability at most `c`
  have hle : ∀ c : ℝ, 0 ≤ c → D.law.real {y | D.F y ≤ c} ≤ c := by
    intro c hc
    have h1 : D.law {y | D.F y ≤ c} = volume.restrict (Set.Icc 0 1) (Set.Iic c) := by
      rw [← D.map_F_law, Measure.map_apply D.F_continuous.measurable measurableSet_Iic]
      rfl
    rw [measureReal_def, h1, Measure.restrict_apply measurableSet_Iic]
    have h2 : volume (Set.Iic c ∩ Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) c) :=
      measure_mono fun t ht => ⟨ht.2.1, ht.1⟩
    refine (ENNReal.toReal_mono (by simp) h2).trans ?_
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc]
  by_cases hpε : p ^ m ≤ ε
  · exact Or.inl hpε
  right
  -- otherwise some `c < p` has `c^m > p^m - ε`
  have hppos : 0 < p := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h, zero_pow hm] at hpε; exact absurd hε.le hpε
    · exact h
  obtain ⟨c, hc0, hcp, hc⟩ : ∃ c, 0 ≤ c ∧ c < p ∧ p ^ m - ε < c ^ m := by
    have h1 : Tendsto (fun c : ℝ => c ^ m) (𝓝[<] p) (𝓝 (p ^ m)) :=
      ((continuous_pow m).tendsto p).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually (lt_mem_nhds (show p ^ m - ε < p ^ m by linarith))
    obtain ⟨c, h3, h4⟩ := (h2.and (Ico_mem_nhdsLT hppos)).exists
    exact ⟨c, h4.1, h4.2, h3⟩
  by_contra hno
  push Not at hno
  have hsub : D.law.real {y | β y < b} ≤ D.law.real {y | D.F y ≤ c} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.ae_mem_openSupport] with y hy hyb
    have h3 := hno y (openSupport_subset_closedSupport _ hy) hyb
    by_contra hlt
    have h4 : c ^ m ≤ D.F y ^ m := pow_le_pow_left₀ hc0 (not_le.1 hlt).le _
    linarith
  exact absurd (hsub.trans (hle c hc0)) (not_le.2 hcp)

/-! ### Equilibria with a threshold -/

/-- **Equilibrium with a threshold.** Let `β` be strictly increasing on `[0, ω]`, and suppose that

* bids below the reserve price cost nothing, higher bids cost at least as much, and a bid that wins
  with probability `w ≤ G(r)` costs at least `r w` in expectation,
* bidders with values below `r` bid below the reserve price, and those with values `z > r` have
  the expected payment `r G(r) + ∫_r^z y g(y) dy`,
* a bidder with value `r` stays out or has the expected payment `r G(r)`.

Then `β` is a symmetric equilibrium. -/
theorem isSymmetricEq_of_threshold [Nontrivial ι] {A : Format ι} (hA : A.IsMeasurable)
    {D : ValueDist} {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hpay : ∀ i x b, A.interimPayoff (fun _ => D.law) (fun _ => β) i x b =
      winChance A.reserve (fun _ => D.law) (fun _ => β) i b * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hout : ∀ i, ∀ b < A.reserve, A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0)
    (hmono : ∀ i a b, A.reserve ≤ a → a ≤ b →
      A.interimPayment (fun _ => D.law) (fun _ => β) i a ≤
        A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hmin : ∀ i b, A.reserve ≤ b →
      r * min (winChance A.reserve (fun _ => D.law) (fun _ => β) i b)
        (D.F r ^ (Fintype.card ι - 1)) ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hlow : ∀ z ∈ closedSupport D.ω, z < r → β z < A.reserve)
    (hhigh : ∀ z ∈ closedSupport D.ω, r < z → A.reserve ≤ β z ∧
      ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        thresholdPayment D (Fintype.card ι) r z)
    (hat : r ∈ closedSupport D.ω → β r < A.reserve ∨ (A.reserve ≤ β r ∧
      ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β r) =
        thresholdPayment D (Fintype.card ι) r r)) :
    A.IsSymmetricEq D β := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [Format.isSymmetricEq_iff hA (aemeasurable_of_monotoneOn hβ.monotoneOn)]
  intro i x hx b
  -- the equilibrium payoff
  have hstay : ∀ a, a < A.reserve →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x a = 0 := fun a ha => by
    rw [hpay, hout i a ha, winChance_of_lt_reserve _ _ i ha, zero_mul, sub_zero]
  have hin : ∀ z ∈ closedSupport D.ω, A.reserve ≤ β z →
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        thresholdPayment D (Fintype.card ι) r z →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
        D.F z ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r z := by
    intro z hz h1 h2
    rw [hpay, h2, winChance_symmetric hβ i hz h1]
  have heq : (r ≤ x → A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) =
        D.F x ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r x) ∧
      (x < r → A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) = 0) := by
    refine ⟨fun h => ?_, fun h => hstay _ (hlow x hx h)⟩
    rcases h.eq_or_lt with h | h
    · subst h
      rcases hat hx with h' | h'
      · rw [hstay _ h', thresholdPayment_self]; ring
      · exact hin r hx h'.1 (h'.2 i)
    · exact hin x hx (hhigh x hx h).1 ((hhigh x hx h).2 i)
  have heq0 : 0 ≤ A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]; exact threshold_profit_nonneg D hN hr h
    · rw [heq.2 h]
  rcases lt_or_ge b A.reserve with hb | hb
  · rwa [hstay b hb]
  -- a participating bid `b`: approximate from below
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεx⟩ : ∃ ε > 0, ε * x ≤ δ :=
    ⟨δ / (x + 1), div_pos hδ (by linarith [hx.1]), by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hx.1])]; nlinarith⟩
  -- bids that win with probability at most `G(r) + ε`
  have hlowcase : winChance A.reserve (fun _ => D.law) (fun _ => β) i b ≤
      D.F r ^ (Fintype.card ι - 1) + ε →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) + δ := by
    intro hw
    have h1 := hmin i b hb
    have hw0 : 0 ≤ winChance A.reserve (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    set w := winChance A.reserve (fun _ => D.law) (fun _ => β) i b
    have hG : 0 ≤ D.F r ^ (Fintype.card ι - 1) := pow_nonneg (D.F_nonneg r) _
    have hkey : A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        max 0 (D.F r ^ (Fintype.card ι - 1) * (x - r)) + δ := by
      rw [hpay]
      change w * x - _ ≤ _
      rcases le_total w (D.F r ^ (Fintype.card ι - 1)) with h | h
      · rw [min_eq_left h] at h1
        rcases le_total x r with hxr | hxr
        · have := le_max_left 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
          nlinarith
        · have := le_max_right 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
          nlinarith
      · rw [min_eq_right h] at h1
        have := le_max_right 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
        nlinarith [hx.1]
    refine hkey.trans (add_le_add ?_ le_rfl)
    refine max_le heq0 ?_
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]
      have := (threshold_loss D hN hr le_rfl (x := x) (z := r)).1 h
      rw [thresholdPayment_self] at this
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hG (by linarith)).trans heq0
  rcases winChance_approx (ρ := A.reserve) hβ i hb hε with h | ⟨z, hz, hzb, hw⟩
  · exact hlowcase (h.trans (by linarith [pow_nonneg (D.F_nonneg r) (Fintype.card ι - 1)]))
  rcases le_or_gt z r with hzr | hzr
  · refine hlowcase (hw.le.trans (add_le_add ?_ le_rfl))
    exact pow_le_pow_left₀ (D.F_nonneg z) (D.F_mono hzr) _
  · have h1 := hmono i _ _ (hhigh z hz hzr).1 hzb.le
    rw [(hhigh z hz hzr).2 i] at h1
    have h2 : A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        D.F z ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r z + δ := by
      rw [hpay]
      nlinarith [hx.1]
    refine h2.trans (add_le_add ?_ le_rfl)
    have h3 := threshold_loss D hN hr hzr.le (x := x)
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]; exact h3.1 h
    · rw [heq.2 h]
      refine (h3.2 h.le).trans ?_
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (D.F_nonneg r) _) (by linarith)

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reserve prices

Krishna, *Auction Theory*, §2.5 (pp. 21-22). The seller does not sell at a price below `r ≥ 0`.

* `claim_2_k`: a bidder with a value below `r` cannot make a positive profit.
* `equation_2_9`: in the second-price auction bidding one's value is still optimal
  (`proposition_2_1_reserve`), and the expected payment is `r G(r) + ∫_r^x y g(y) dy`.
* `reserveBid D N r x = E[max{Y₁, r} | Y₁ < x]` for `x > r`, and `x` for `x ≤ r`, so that bidders
  with values below `r` bid too little to win. `firstPrice_reserve_eq`: this is a symmetric
  equilibrium of the first-price auction, on all of `[0, ω]` and against all bids.
* `firstPrice_reserve_unique`: every strictly increasing symmetric equilibrium has these bids at
  the values above `r`. `claim_2_l`: `β(x) → r` as `x ↓ r`. The bid of the value `r` itself is not
  determined (`claim_2_l_printed_false`), because this bidder earns `0` in any case.
* `equation_2_10`: the expected payment is the same as in the second-price auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **p. 21** (Krishna): with a reserve price `r` no bidder with a value `x < r` can make a positive
profit, at any bids in either auction. -/
theorem claim_2_k (r : ℝ) (b : ι → ℝ) (i : ι) {x : ℝ} (hx : x < r) :
    (firstPrice ι r).payoff b i x ≤ 0 ∧ (secondPrice ι r).payoff b i x ≤ 0 := by
  rw [firstPrice_payoff, secondPrice_payoff]
  by_cases h : i ∈ winners r b
  · have h1 := reserve_le_of_mem_winners h
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) (by linarith),
      mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) ?_⟩
    linarith [le_max_left r (highestRival b i)]
  · rw [winProb_of_notMem h, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩

/-! ### The second-price auction -/

/-- **(2.9)** (Krishna, p. 21): in a second-price auction with reserve price `r ≥ 0`, when everybody
bids his value, the expected payment of a bidder with value `x ≥ r` is
`m^II(x, r) = r G(r) + ∫_r^x y g(y) dy`. At `x = r` it is `r G(r)`, and below `r` it is `0`. -/
theorem equation_2_9 [Nontrivial ι] (D : ValueDist) (i : ι) {r : ℝ} (hr : 0 ≤ r) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (r ≤ x → (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x =
        r * D.F r ^ (Fintype.card ι - 1) +
          ∫ y in r..x, y * highestPDF D (Fintype.card ι - 1) y) ∧
      (x < r → (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x = 0) := by
  constructor
  · intro hrx
    have h := integral_winProb_mul (ρ := r) (D := D) (β := fun y => y) (fun _ _ _ _ h => h) i hx
      hrx (ψ := fun t => max t r) (measurable_id.max measurable_const)
    rw [integral_max_highestPDF D Fintype.one_lt_card hr hrx] at h
    change _ = thresholdPayment D (Fintype.card ι) r x
    rw [← h]
    unfold Format.interimPayment
    simp only [secondPrice_payment, highestRival_update, max_comm r]
  · intro hxr
    have h : ∀ y : ι → ℝ,
        (secondPrice ι r).payment (Function.update (fun j => y j) i x) i = 0 := fun y => by
      rw [secondPrice_payment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]

/-! ### The equilibrium of the first-price auction -/

/-- **p. 21** (Krishna): the bidding strategy with a reserve price `r`. For `x > r` it is
`β^I(x) = E[max{Y₁, r} | Y₁ < x]`, where `Y₁` is the highest of `N - 1` independent draws. A bidder
with value `x ≤ r` bids `x`; if `x < r` this bid cannot win. -/
noncomputable def reserveBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  if x ≤ r then x
  else ∫ y, max y r ∂(ProbabilityTheory.cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x))

theorem reserveBid_of_le (D : ValueDist) (N : ℕ) {r x : ℝ} (h : x ≤ r) :
    reserveBid D N r x = x := by simp [reserveBid, h]

/-- `G(x) β(x) = r G(r) + ∫_r^x y g(y) dy`. -/
theorem reserveBid_F_mul (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : D.F x ^ (N - 1) * reserveBid D N r x = thresholdPayment D N r x := by
  have hm : 1 ≤ N - 1 := by omega
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [reserveBid_of_le D N le_rfl, thresholdPayment_self, mul_comm]
  · have hx0 : 0 < x := hr.trans_lt h
    have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
    have h1 := (highestDist D (N - 1) hm).condBelow_eq_cond (fun y => max y r) hx0.le
    rw [highestDist_law] at h1
    simp only [reserveBid, not_le.2 h, ↓reduceIte]
    rw [← h1, ValueDist.condBelow, highestDist_F, ← mul_assoc, mul_one_div_cancel hG.ne', one_mul]
    exact integral_max_highestPDF D hN hr hx

/-- **p. 21** (Krishna): `β^I(x) = r G(r)/G(x) + (1/G(x)) ∫_r^x y g(y) dy` for `x ≥ r`. -/
theorem reserveBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x)
    (hx0 : 0 < x) :
    reserveBid D N r x = r * (D.F r ^ (N - 1) / D.F x ^ (N - 1)) +
      1 / D.F x ^ (N - 1) * ∫ y in r..x, y * highestPDF D (N - 1) y := by
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
  have h := reserveBid_F_mul D hN hr hx
  unfold thresholdPayment at h
  field_simp
  linarith

/-- Without a reserve price this is the strategy of Proposition 2.2. -/
theorem reserveBid_zero (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    reserveBid D N 0 x = firstPriceBid D N x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, reserveBid_of_le D N le_rfl, firstPriceBid_of_nonpos D hN le_rfl]
  · have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos h) _
    have h1 := reserveBid_F_mul D hN le_rfl hx
    rw [thresholdPayment_zero D hN hx] at h1
    exact mul_left_cancel₀ hG.ne' h1

theorem reserveBid_mem (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    r ≤ reserveBid D N r x ∧ reserveBid D N r x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · subst h; rw [reserveBid_of_le D N le_rfl]; exact ⟨le_rfl, le_rfl⟩
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos (hr.trans_lt h)) _
  have h1 := reserveBid_F_mul D hN hr hx
  have h2 := threshold_le_payment D hN hr hx
  have h3 := threshold_profit_nonneg D hN hr hx
  exact ⟨le_of_mul_le_mul_left (by linarith) hG, le_of_mul_le_mul_left (by linarith) hG⟩

/-- The bid is below the value for values above `r`. -/
theorem reserveBid_lt (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r < x) :
    reserveBid D N r x < x := by
  have hx0 := hr.trans_lt hx
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
  have h1 := reserveBid_F_mul D hN hr hx.le
  rw [thresholdPayment_eq D hN hr hx0.le] at h1
  have h2 : 0 < ∫ y in r..x, D.F y ^ (N - 1) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((D.F_continuous.pow _).intervalIntegrable r x)
      (fun y hy => pow_pos (D.F_pos (hr.trans_lt hy.1)) _) hx
  exact lt_of_mul_lt_mul_left (by linarith) hG.le

theorem reserveBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (reserveBid D N r) (closedSupport D.ω) := by
  have key : ∀ x ∈ closedSupport D.ω, ∀ y ∈ closedSupport D.ω, r ≤ x → x < y →
      reserveBid D N r x < reserveBid D N r y := by
    intro x hx y hy hrx hxy
    have hGy : 0 < D.F y ^ (N - 1) := pow_pos (D.F_pos (hx.1.trans_lt hxy)) _
    have hGlt : D.F x ^ (N - 1) < D.F y ^ (N - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hx hy hxy) (D.F_nonneg x) (by omega)
    have h1 := threshold_increment D hN hr hrx hxy.le
    rw [← reserveBid_F_mul D hN hr hrx, ← reserveBid_F_mul D hN hr (hrx.trans hxy.le)] at h1
    refine lt_of_mul_lt_mul_left ?_ hGy.le
    rcases hrx.eq_or_lt with h | h
    · -- `x = r`: use the strict inequality for a value in between
      subst h
      rw [reserveBid_of_le D N le_rfl] at h1 ⊢
      set w := (r + y) / 2
      have hw1 : r < w := by simp only [w]; linarith
      have hw2 : w < y := by simp only [w]; linarith
      have hwS : w ∈ closedSupport D.ω :=
        ⟨hr.trans hw1.le, (EReal.coe_le_coe_iff.2 hw2.le).trans hy.2⟩
      have h2 := threshold_increment D hN hr hw1.le hw2.le
      have h3 := threshold_le_payment D hN hr hw1.le
      have h4 : D.F w ^ (N - 1) < D.F y ^ (N - 1) :=
        pow_lt_pow_left₀ (D.F_strictMonoOn hwS hy hw2) (D.F_nonneg w) (by omega)
      rw [← reserveBid_F_mul D hN hr (hw1.le.trans hw2.le)] at h2
      nlinarith
    · have h2 := reserveBid_lt D hN hr h
      nlinarith
  intro x hx y hy hxy
  rcases le_or_gt r x with h | h
  · exact key x hx y hy h hxy
  · rw [reserveBid_of_le D N h.le]
    rcases le_or_gt y r with h' | h'
    · rwa [reserveBid_of_le D N h']
    · exact h.trans_le (reserveBid_mem D hN hr h'.le).1

/-! ### Equilibrium -/

theorem firstPrice_interimPayment (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    (firstPrice ι r).interimPayment μ β i b = winChance r μ β i b * b := by
  simp only [Format.interimPayment, firstPrice_payment, Function.update_self]
  exact integral_mul_const _ _

/-- **p. 21** (Krishna), in general form. A strategy that is strictly increasing on `[0, ω]`, equals
`E[max{Y₁, r} | Y₁ < x]` for `x > r`, is below `r` for `x < r`, and at most `r` for `x = r`, is a
symmetric equilibrium of the first-price auction with reserve price `r ≥ 0`. -/
theorem firstPrice_reserve_eq_general [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hlow : ∀ x ∈ closedSupport D.ω, x < r → β x < r) (hat : r ∈ closedSupport D.ω → β r ≤ r)
    (hhigh : ∀ x ∈ closedSupport D.ω, r < x → β x = reserveBid D (Fintype.card ι) r x) :
    (firstPrice ι r).IsSymmetricEq D β := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hin : ∀ z ∈ closedSupport D.ω, r ≤ β z → r ≤ z →
      β z = reserveBid D (Fintype.card ι) r z → ∀ i,
        (firstPrice ι r).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
          thresholdPayment D (Fintype.card ι) r z := by
    intro z hz h1 h2 h3 i
    rw [firstPrice_interimPayment, winChance_symmetric hβ i hz h1, h3,
      reserveBid_F_mul D hN hr h2]
  refine isSymmetricEq_of_threshold (firstPrice_isMeasurable r) hr hβ (fun i x b => ?_)
    (fun i b hb => ?_) (fun i a b ha hab => ?_) (fun i b hb => ?_) hlow (fun z hz hrz => ?_)
    fun h => ?_
  · rw [firstPrice_interimPayoff, firstPrice_interimPayment, mul_sub]; rfl
  · have hb' : b < r := hb
    rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i hb', zero_mul]
  · rw [firstPrice_interimPayment, firstPrice_interimPayment]
    exact mul_le_mul (winChance_mono hβ i hab) hab (hr.trans ha)
      (integral_nonneg fun y => winProb_nonneg _ _ _)
  · rw [firstPrice_interimPayment, mul_comm]
    have hw : 0 ≤ winChance r (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    exact mul_le_mul (min_le_left _ _) hb hr hw
  · have h1 : r ≤ β z := by rw [hhigh z hz hrz]; exact (reserveBid_mem D hN hr hrz.le).1
    exact ⟨h1, hin z hz h1 hrz.le (hhigh z hz hrz)⟩
  · rcases (hat h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.ge, hin r h h'.ge le_rfl (by rw [h', reserveBid_of_le D _ le_rfl])⟩

/-- **p. 21** (Krishna): `β^I(x) = E[max{Y₁, r} | Y₁ < x]` for `x ≥ r`, with bidders with values
below `r` not winning at any price, is a symmetric equilibrium of the first-price auction with
reserve price `r ≥ 0`. -/
theorem firstPrice_reserve_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).IsSymmetricEq D (reserveBid D (Fintype.card ι) r) :=
  firstPrice_reserve_eq_general D hr (reserveBid_strictMonoOn D Fintype.one_lt_card hr)
    (fun x _ hx => by rwa [reserveBid_of_le D _ hx.le])
    (fun _ => (reserveBid_of_le D _ le_rfl).le) fun _ _ _ => rfl

/-- **(2.10)** (Krishna, p. 22): in the first-price auction with reserve price `r ≥ 0` the expected
payment of a bidder with value `x ≥ r` is `m^I(x, r) = G(x) β^I(x) = r G(r) + ∫_r^x y g(y) dy`, the
same as (2.9). Below `r` it is `0`. -/
theorem equation_2_10 [Nontrivial ι] (D : ValueDist) (i : ι) {r : ℝ} (hr : 0 ≤ r) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (r ≤ x → (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        D.F x ^ (Fintype.card ι - 1) * reserveBid D (Fintype.card ι) r x ∧
      (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        r * D.F r ^ (Fintype.card ι - 1) +
          ∫ y in r..x, y * highestPDF D (Fintype.card ι - 1) y) ∧
      (x < r → (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        D.F x ^ (Fintype.card ι - 1) * reserveBid D (Fintype.card ι) r x := by
      rw [firstPrice_interimPayment, winChance_symmetric (reserveBid_strictMonoOn D hN hr) i hx
        (reserveBid_mem D hN hr h).1]
    exact ⟨h1, h1.trans (reserveBid_F_mul D hN hr h)⟩
  · rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i
      (by rwa [reserveBid_of_le D _ h.le]), zero_mul]

/-! ### Necessary conditions -/

/-- A function whose increments lie between `K(a) (b - a)` and `K(b) (b - a)`, for a continuous `K`,
is an integral of `K`. -/
theorem eq_integral_of_increments {U K : ℝ → ℝ} {r x : ℝ} (hrx : r ≤ x) (hK : Continuous K)
    (h : ∀ a ∈ Set.Icc r x, ∀ b ∈ Set.Icc r x, a ≤ b →
      K a * (b - a) ≤ U b - U a ∧ U b - U a ≤ K b * (b - a)) :
    U x - U r = ∫ t in r..x, K t := by
  rcases hrx.eq_or_lt with hrx | hrx
  · rw [← hrx, sub_self, intervalIntegral.integral_same]
  have hcont : ContinuousOn U (Set.Icc r x) := by
    intro a ha
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r x) hK.continuousOn
    have hbd : ∀ b ∈ Set.Icc r x, ‖U b - U a‖ ≤ C * ‖b - a‖ := by
      intro b hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      have hCa := abs_le.1 (hC a ha)
      have hCb := abs_le.1 (hC b hb)
      rcases le_total a b with hab | hab
      · have := h a ha b hb hab
        rw [abs_of_nonneg (sub_nonneg.2 hab)]
        constructor <;> nlinarith [this.1, this.2, hCa.1, hCb.2]
      · have := h b hb a ha hab
        rw [abs_of_nonpos (sub_nonpos.2 hab)]
        constructor <;> nlinarith [this.1, this.2, hCa.2, hCb.1]
    have h0 : Tendsto (fun b => C * ‖b - a‖) (𝓝[Set.Icc r x] a) (𝓝 0) := by
      have : Continuous fun b : ℝ => C * ‖b - a‖ := by fun_prop
      simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono hbd) h0
  have hd : ∀ a ∈ Set.Ioo r x, HasDerivAt U (K a) a := by
    intro a ha
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun b => |K b - K a|) (𝓝[≠] a) (𝓝 0) := by
      have : Continuous fun b => |K b - K a| := by fun_prop
      simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha.1 ha.2)]
      with b hne hb
    have hne' : b ≠ a := hne
    rw [slope_def_field, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 := h b ⟨hb.1.le, hb.2.le⟩ a ⟨ha.1.le, ha.2.le⟩ hlt.le
      have h2 : (U b - U a) / (b - a) = (U a - U b) / (a - b) := by
        rw [← neg_sub (U a), ← neg_sub a, neg_div_neg_eq]
      have h3 : K b ≤ (U a - U b) / (a - b) := (le_div_iff₀ (sub_pos.2 hlt)).2 h1.1
      have h4 : (U a - U b) / (a - b) ≤ K a := (div_le_iff₀ (sub_pos.2 hlt)).2 h1.2
      rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := h a ⟨ha.1.le, ha.2.le⟩ b ⟨hb.1.le, hb.2.le⟩ hlt.le
      have h3 : K a ≤ (U b - U a) / (b - a) := (le_div_iff₀ (sub_pos.2 hlt)).2 h1.1
      have h4 : (U b - U a) / (b - a) ≤ K b := (div_le_iff₀ (sub_pos.2 hlt)).2 h1.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrx.le hcont hd
    (hK.intervalIntegrable r x)).symm

/-- **p. 21** (Krishna), necessity. Let `β` be a symmetric equilibrium of the first-price auction
with reserve price `r`, `0 < r < ω`, that is strictly increasing on `[0, ω]`. Then bidders with
values below `r` bid less than `r`, a bidder with value `r` bids at most `r`, and a bidder with
value `x > r` bids `E[max{Y₁, r} | Y₁ < x]`. -/
theorem firstPrice_reserve_unique [Nontrivial ι] {D : ValueDist} {r : ℝ}
    (hr : r ∈ openSupport D.ω) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (heq : (firstPrice ι r).IsSymmetricEq D β) :
    (∀ x ∈ closedSupport D.ω, x < r → β x < r) ∧ β r ≤ r ∧
      ∀ x ∈ closedSupport D.ω, r < x → β x = reserveBid D (Fintype.card ι) r x := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hrS := openSupport_subset_closedSupport _ hr
  rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable r)
    (aemeasurable_of_monotoneOn hβ.monotoneOn)] at heq
  have hopt := heq i
  simp only [firstPrice_interimPayoff] at hopt
  have hG : ∀ z, 0 < z → 0 < D.F z ^ (Fintype.card ι - 1) := fun z hz => pow_pos (D.F_pos hz) _
  have hW := fun z hz h => winChance_symmetric (r := r) hβ i (z := z) hz h
  -- nobody bids more than his value if he can win
  have hle : ∀ x ∈ closedSupport D.ω, 0 < x → r ≤ β x → β x ≤ x := by
    intro x hx hx0 h
    have h1 := hopt x hx (r - 1)
    rw [winChance_of_lt_reserve _ _ i (by linarith), zero_mul, hW x hx h] at h1
    by_contra hlt
    exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (hG x hx0) (by linarith [not_le.1 hlt])))
  have hlow : ∀ x ∈ closedSupport D.ω, x < r → β x < r := by
    intro x hx hxr
    set w := (x + r) / 2
    have hw1 : x < w := by simp only [w]; linarith
    have hw2 : w < r := by simp only [w]; linarith
    have hwS : w ∈ closedSupport D.ω :=
      ⟨hx.1.trans hw1.le, (EReal.coe_le_coe_iff.2 hw2.le).trans hrS.2⟩
    refine (hβ hx hwS hw1).trans ?_
    by_contra h
    exact absurd (hle w hwS (hx.1.trans_lt hw1) (not_lt.1 h)) (by linarith [not_lt.1 h])
  have hatr : β r ≤ r := by
    by_contra h
    exact h (hle r hrS hr.1 (not_le.1 h).le)
  -- the bid `r` wins at least with probability `G(r)`
  have hWr : D.F r ^ (Fintype.card ι - 1) ≤ winChance r (fun _ => D.law) (fun _ => β) i r := by
    rw [winChance_symmetric' hβ i le_rfl]
    refine pow_le_pow_left₀ (D.F_nonneg r) ?_ _
    rw [← D.law_real_Iio r]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.ae_mem_openSupport] with y hy hyr
    exact hlow y (openSupport_subset_closedSupport _ hy) hyr
  have hhigh : ∀ x ∈ closedSupport D.ω, r < x → r ≤ β x := by
    intro x hx hrx
    by_contra h
    have h1 := hopt x hx r
    rw [winChance_of_lt_reserve _ _ i (not_le.1 h), zero_mul] at h1
    exact absurd h1 (not_le.2 (mul_pos ((hG r hr.1).trans_le hWr) (by linarith)))
  refine ⟨hlow, hatr, fun x hx hrx => ?_⟩
  -- the equilibrium profit, set to `0` at `r`
  set U : ℝ → ℝ := fun y => if y ≤ r then 0 else D.F y ^ (Fintype.card ι - 1) * (y - β y) with hU
  have hUr : U r = 0 := by simp [hU]
  have hUgt : ∀ y, r < y → U y = D.F y ^ (Fintype.card ι - 1) * (y - β y) := fun y hy => by
    simp [hU, not_le.2 hy]
  have hmem : ∀ y ∈ Set.Icc r x, y ∈ closedSupport D.ω := fun y hy =>
    ⟨hr.1.le.trans hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩
  have hinc := eq_integral_of_increments (U := U) (K := fun y => D.F y ^ (Fintype.card ι - 1))
    hrx.le (D.F_continuous.pow _) (by
      intro a ha b hb hab
      rcases hab.eq_or_lt with hab | hab
      · subst hab; simp
      have hrb : r < b := ha.1.trans_lt hab
      have hbS := hmem b hb
      have hWb := hW b hbS (hhigh b hbS hrb)
      rcases ha.1.eq_or_lt with har | har
      · -- `a = r`
        subst har
        rw [hUr, hUgt b hrb]
        have h1 := hopt b hbS r
        rw [hWb] at h1
        have h2 := hopt r hrS (β b)
        rw [hWb] at h2
        have h3 : winChance r (fun _ => D.law) (fun _ => β) i (β r) * (r - β r) ≤ 0 := by
          rcases hatr.lt_or_eq with h | h
          · rw [winChance_of_lt_reserve _ _ i h, zero_mul]
          · rw [h, sub_self, mul_zero]
        constructor
        · have : D.F r ^ (Fintype.card ι - 1) * (b - r) ≤
              winChance r (fun _ => D.law) (fun _ => β) i r * (b - r) :=
            mul_le_mul_of_nonneg_right hWr (by linarith)
          linarith
        · linarith [h2.trans h3]
      · have haS := hmem a ha
        have hWa := hW a haS (hhigh a haS har)
        rw [hUgt a har, hUgt b hrb]
        have h1 := hopt b hbS (β a)
        have h2 := hopt a haS (β b)
        rw [hWa, hWb] at h1 h2
        constructor <;> linarith)
  rw [hUr, hUgt x hrx, sub_zero] at hinc
  have h1 := reserveBid_F_mul D hN hr.1.le hrx.le
  rw [thresholdPayment_eq D hN hr.1.le hx.1] at h1
  refine mul_left_cancel₀ (hG x (hr.1.trans hrx)).ne' ?_
  linarith

/-- **p. 21** (Krishna): "it must be that `β^I(r) = r`" holds in the limit. In a strictly increasing
symmetric equilibrium of the first-price auction with reserve price `r`, `0 < r < ω`, the bid of a
bidder with value `x > r` tends to `r` as `x` falls to `r`; and `β(r) = r` if a bidder with value
`r` takes part. -/
theorem claim_2_l [Nontrivial ι] {D : ValueDist} {r : ℝ} (hr : r ∈ openSupport D.ω) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (heq : (firstPrice ι r).IsSymmetricEq D β) :
    Tendsto β (𝓝[>] r) (𝓝 r) ∧ (r ≤ β r → β r = r) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨-, h2, h3⟩ := firstPrice_reserve_unique hr hβ heq
  refine ⟨?_, fun h => le_antisymm h2 h⟩
  have hev : ∀ᶠ x in 𝓝[>] r, r ≤ β x ∧ β x ≤ x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport D.ω).mem_nhds hr)] with x hx hxS
    rw [h3 x (openSupport_subset_closedSupport _ hxS) hx]
    exact reserveBid_mem D hN hr.1.le (le_of_lt hx)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

/-- **p. 21** (Krishna), literally: `β^I(r) = r` is not necessary at the value `r` itself. A bidder
with value `r` earns `0` whether or not he takes part. For every distribution and every
`0 < r < ω` there is a strictly increasing symmetric equilibrium in which he bids less than `r` and
never wins. -/
theorem claim_2_l_printed_false [Nontrivial ι] (D : ValueDist) {r : ℝ}
    (hr : r ∈ openSupport D.ω) :
    ∃ β, StrictMonoOn β (closedSupport D.ω) ∧ (firstPrice ι r).IsSymmetricEq D β ∧ β r ≠ r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set β : ℝ → ℝ := fun x => if x ≤ r then x - 1 else reserveBid D (Fintype.card ι) r x with hβd
  have h1 : ∀ x, x ≤ r → β x = x - 1 := fun x hx => by simp [hβd, hx]
  have h2 : ∀ x, r < x → β x = reserveBid D (Fintype.card ι) r x := fun x hx => by
    simp [hβd, not_le.2 hx]
  have hβ : StrictMonoOn β (closedSupport D.ω) := by
    intro x hx y hy hxy
    rcases le_or_gt y r with h | h
    · rw [h1 x (hxy.le.trans h), h1 y h]; linarith
    · rcases le_or_gt x r with h' | h'
      · rw [h1 x h', h2 y h]
        linarith [(reserveBid_mem D hN hr.1.le h.le).1]
      · rw [h2 x h', h2 y h]
        exact reserveBid_strictMonoOn D hN hr.1.le hx hy hxy
  refine ⟨β, hβ, firstPrice_reserve_eq_general D hr.1.le hβ (fun x _ hx => ?_) (fun _ => ?_)
    fun x _ hx => h2 x hx, ?_⟩
  · rw [h1 x hx.le]; linarith
  · rw [h1 r le_rfl]; linarith
  · rw [h1 r le_rfl]; linarith

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comparing expected revenues

Krishna, *Auction Theory*, §2.4 (pp. 17-19) and the corresponding results with a reserve price in
§2.5 (p. 22).

* `firstPrice_revenueAt_reserve`, `secondPrice_revenueAt_reserve`: the revenue at given bids.
* `equation_2_5`: the expected payments in the two auctions; `figure_2_3`: payments and profits.
* `lintegral_revenue_reserve`: with any reserve price `r ≥ 0` the expected revenue of both
  auctions, in `[0, ∞]`, is `N` times the ex ante expected payment of a bidder.
* `equation_2_6`, `equation_2_7`, `proposition_2_3` and `proposition_2_3_reserve`: the expected
  revenues in the equilibria of the two auctions are equal; without a reserve price they are the
  expectation of the second-highest value. A finite mean of the values is not needed:
  `proposition_2_3_lintegral` is the statement in `[0, ∞]`.
* `claim_2_n_first`, `claim_2_n_second`: each auction yields the higher revenue with positive
  probability, for every distribution and number of bidders.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Revenue at given bids -/

omit [DecidableEq ι] in
/-- With a reserve price `r` the revenue of the first-price auction is the highest bid, if that is
at least `r`. -/
theorem firstPrice_revenueAt_reserve [Nonempty ι] (r : ℝ) (b : ι → ℝ) :
    (firstPrice ι r).revenueAt b = if r ≤ orderStat 1 b then orderStat 1 b else 0 := by
  simp only [Format.revenueAt, firstPrice_payment]
  split_ifs with h
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    have h1 : ∀ i, winProb r b i * b i = winProb r b i * orderStat 1 b := fun i => by
      by_cases hi : i ∈ winners r b
      · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul, sum_winProb ⟨j, hj ▸ h⟩, one_mul]
  · have h1 : ∀ i, b i < r := fun i => (le_orderStat_one b i).trans_lt (not_le.1 h)
    simp only [winProb_eq_zero_of_forall_lt h1, zero_mul, Finset.sum_const_zero]

/-- With a reserve price `r` the revenue of the second-price auction is the second-highest bid, or
`r` if that is larger, provided that the highest bid is at least `r`. -/
theorem secondPrice_revenueAt_reserve [Nontrivial ι] (r : ℝ) (b : ι → ℝ) :
    (secondPrice ι r).revenueAt b =
      if r ≤ orderStat 1 b then max r (orderStat 2 b) else 0 := by
  simp only [Format.revenueAt, secondPrice_payment]
  split_ifs with h
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    have h1 : ∀ i, winProb r b i * max r (highestRival b i) =
        winProb r b i * max r (orderStat 2 b) := fun i => by
      by_cases hi : i ∈ winners r b
      · rw [highestRival_eq_orderStat_two (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    simp only [h1]
    rw [← Finset.sum_mul, sum_winProb ⟨j, hj ▸ h⟩, one_mul]
  · have h1 : ∀ i, b i < r := fun i => (le_orderStat_one b i).trans_lt (not_le.1 h)
    simp only [winProb_eq_zero_of_forall_lt h1, zero_mul, Finset.sum_const_zero]

omit [DecidableEq ι] in
/-- The highest bid is the bid of the highest value. -/
theorem orderStat_one_comp [Nonempty ι] {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ S) : orderStat 1 (fun j => β (y j)) = β (orderStat 1 y) := by
  obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
  rw [hj]
  exact orderStat_one_eq_of_forall_le fun k => hβ (hy k) (hy j) (hj ▸ le_orderStat_one y k)

omit [DecidableEq ι] in
/-- The payment functions of a standard auction with measurable payments give a measurable
revenue. -/
theorem Format.IsMeasurable.revenueAt {A : Format ι} (hA : A.IsMeasurable) :
    Measurable A.revenueAt :=
  Finset.measurable_sum _ fun i _ => hA.payment i

omit [DecidableEq ι] in
theorem aemeasurable_strategy {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    AEMeasurable (fun (y : ι → ℝ) j => β (y j)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  exact aemeasurable_pi_iff.2 fun j => hβ.comp_quasiMeasurePreserving
    (measurePreserving_eval (fun _ : ι => D.law) j).quasiMeasurePreserving

/-! ### Payments and profits in the two auctions -/

/-- **(2.5)** (Krishna, p. 18): in the equilibrium of the first-price auction the expected payment
is `m^I(x) = Prob[Win] × β^I(x) = G(x) E[Y₁ | Y₁ < x]`, the same as in the second-price auction. -/
theorem equation_2_5 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayment (fun _ => D.law)
        (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x ∧
      (firstPrice ι 0).interimPayment (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [equation_2_1_bid D i hx.1, firstPrice_interimPayment,
    winChance_symmetric (firstPriceBid_strictMonoOn D hN) i hx (firstPriceBid_nonneg D hN x)]
  exact ⟨rfl, rfl⟩

/-- **Figure 2.3** (Krishna, p. 18): in either auction the expected payment of a bidder with value
`x` is the area `x G(x) - ∫₀ˣ G = ∫₀ˣ y g(y) dy` to the left of the graph of `G`, and his expected
profit is the area `∫₀ˣ G` below the graph. Together they are `x G(x)`. -/
theorem figure_2_3 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    ((firstPrice ι 0).interimPayment (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) =
        x * D.F x ^ (Fintype.card ι - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) ∧
      (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
        x * D.F x ^ (Fintype.card ι - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1)) ∧
    ((firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) ∧
      (secondPrice ι 0).interimPayoff (fun _ => D.law) (fun _ y => y) i x x =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1)) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h2 := equation_2_1_bid D i hx.1
  rw [firstPriceBid_F_mul D hN hx.1] at h2
  refine ⟨⟨?_, h2⟩, proposition_2_2_profit D i hx, ?_⟩
  · rw [(equation_2_5 D i hx).2, h2]
  · rw [Format.interimPayoff_eq (β := fun _ y => y) (fun _ => aemeasurable_id)
      (Format.integrable_payment (β := fun _ y => y) (secondPrice_isMeasurable 0)
        (fun _ => aemeasurable_id) i x (C := |x|) fun a ha => ?_), h2]
    · have := equation_2_1_winChance D i hx
      change winChance 0 (fun _ => D.law) (fun _ y => y) i x * x - _ = _
      rw [this]; ring
    · rw [secondPrice_payment]
      by_cases h : i ∈ winners 0 a
      · have h1 := highestRival_le_of_mem_winners h
        have h3 := reserve_le_of_mem_winners h
        rw [ha] at h1 h3
        rw [abs_of_nonneg (mul_nonneg (winProb_nonneg _ _ _) (le_max_left _ _)), abs_of_nonneg h3]
        exact (mul_le_of_le_one_left (le_max_left _ _) (winProb_le_one _ _ _)).trans (max_le h3 h1)
      · rw [winProb_of_notMem h, zero_mul, abs_zero]; exact abs_nonneg x

/-! ### Expected revenue as an integral over the value of one bidder -/

/-- The integral of `max{r, z}` over `z < y` against the law of the highest of `N - 1` draws. -/
theorem lintegral_max_Iio (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r y : ℝ} (hr : 0 ≤ r)
    (hy : r ≤ y) :
    ∫⁻ z in Set.Iio y, ENNReal.ofReal (max z r) ∂(orderStatLaw D.law (N - 1) 1) =
      ENNReal.ofReal (thresholdPayment D N r y) := by
  have hm : 1 ≤ N - 1 := by omega
  rw [← highestDist_law D hm]
  have := (highestDist D (N - 1) hm).isProbabilityMeasure_law
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [setIntegral_law_Iio _ (fun z => max z r) (hr.trans hy)]
    exact congrArg _ (integral_max_highestPDF D hN hr hy)
  · refine Integrable.of_bound ((measurable_id.max measurable_const).aestronglyMeasurable) y ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.trans (le_max_right _ _))]
    exact max_le (le_of_lt hz) hy
  · exact Eventually.of_forall fun z => hr.trans (le_max_right _ _)

/-- The ex ante expected payment of a bidder in an auction in which those with values above `r`
take part, as an element of `[0, ∞]`. -/
noncomputable def exAntePaymentENN (D : ValueDist) (N : ℕ) (r : ℝ) : ENNReal :=
  ∫⁻ y in Set.Ici r, ENNReal.ofReal (thresholdPayment D N r y) ∂D.law

theorem measurable_thresholdPayment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    Measurable (thresholdPayment D N r) := by
  have := intervalIntegral.continuous_primitive (intervalIntegrable_id_mul_highestPDF D hN) r
  exact (continuous_const.add this).measurable

/-- **pp. 18, 22** (Krishna): in the equilibria of the first-price and of the second-price auction
with reserve price `r ≥ 0`, the expected revenue is `N` times the ex ante expected payment of a
bidder. Expectations are taken in `[0, ∞]`; no assumption on the mean of the values is needed. -/
theorem lintegral_revenue_reserve [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι r).revenueAt
        fun j => reserveBid D (Fintype.card ι) r (y j)) ∂(Measure.pi fun _ : ι => D.law) =
        Fintype.card ι * exAntePaymentENN D (Fintype.card ι) r ∧
      ∫⁻ y, ENNReal.ofReal ((secondPrice ι r).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) =
        Fintype.card ι * exAntePaymentENN D (Fintype.card ι) r := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := reserveBid_strictMonoOn D hN hr
  have hT := measurable_thresholdPayment D hN r
  constructor
  · set g : ℝ → ENNReal := (Set.Ici r).indicator fun y =>
      ENNReal.ofReal (thresholdPayment D (Fintype.card ι) r y / D.F y ^ (Fintype.card ι - 1))
    have hg : Measurable g :=
      (hT.div (D.F_continuous.measurable.pow_const _)).ennreal_ofReal.indicator measurableSet_Ici
    have h1 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ENNReal.ofReal ((firstPrice ι r).revenueAt
        fun j => reserveBid D (Fintype.card ι) r (y j)) = g (orderStat 1 y) := by
      filter_upwards [ae_values_mem D] with y hy
      have hy' := fun j => openSupport_subset_closedSupport _ (hy j)
      obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
      have hpos : 0 < orderStat 1 y := hj ▸ (hy j).1
      rw [firstPrice_revenueAt_reserve, orderStat_one_comp hβ.monotoneOn hy']
      by_cases h : r ≤ orderStat 1 y
      · have h2 := reserveBid_F_mul D hN hr h
        have h3 : 0 < D.F (orderStat 1 y) ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hpos) _
        simp only [(reserveBid_mem D hN hr h).1, ↓reduceIte, g]
        rw [Set.indicator_of_mem (Set.mem_Ici.2 h), ← h2, mul_div_cancel_left₀ _ h3.ne']
      · have h2 : ¬ r ≤ reserveBid D (Fintype.card ι) r (orderStat 1 y) := by
          rwa [reserveBid_of_le D _ (not_le.1 h).le]
        simp only [h2, ↓reduceIte, g, ENNReal.ofReal_zero]
        rw [Set.indicator_of_notMem (by simpa using h)]
    rw [lintegral_congr_ae h1, lintegral_orderStat_one D.law rfl (by omega) hg, exAntePaymentENN,
      ← lintegral_const_mul _ hT.ennreal_ofReal, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    by_cases h : y ∈ Set.Ici r
    · have h3 : 0 < D.F y ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hy.1) _
      simp only [g, Set.indicator_of_mem h]
      rw [orderStat_law_Iic, ← ENNReal.ofReal_pow (D.F_nonneg y), mul_assoc,
        ← ENNReal.ofReal_mul h3.le, mul_div_cancel₀ _ h3.ne']
    · simp only [g, Set.indicator_of_notMem h, mul_zero]
  · set g : ℝ × ℝ → ENNReal := fun p => (Set.Ici r).indicator (fun _ => (1 : ENNReal)) p.1 *
      ENNReal.ofReal (max p.2 r)
    have hg : Measurable g :=
      ((measurable_const.indicator measurableSet_Ici).comp measurable_fst).mul
        (measurable_snd.max measurable_const).ennreal_ofReal
    have h1 : ∀ y : ι → ℝ, ENNReal.ofReal ((secondPrice ι r).revenueAt y) =
        g (orderStat 1 y, orderStat 2 y) := by
      intro y
      rw [secondPrice_revenueAt_reserve]
      by_cases h : r ≤ orderStat 1 y
      · simp only [h, ↓reduceIte, g, Set.indicator_of_mem (Set.mem_Ici.2 h), one_mul, max_comm]
      · simp only [h, ↓reduceIte, g, ENNReal.ofReal_zero]
        rw [Set.indicator_of_notMem (by simpa using h), zero_mul]
    simp only [h1]
    rw [lintegral_orderStat_one_two D.law rfl hN hg, exAntePaymentENN,
      ← lintegral_indicator measurableSet_Ici]
    congr 1
    refine lintegral_congr fun y => ?_
    by_cases h : y ∈ Set.Ici r
    · simp only [g, Set.indicator_of_mem h, one_mul]
      exact lintegral_max_Iio D hN hr h
    · simp only [g, Set.indicator_of_notMem h, zero_mul, lintegral_zero]

/-! ### The ex ante expected payment -/

/-- The integrand `y (1 - F(y)) g(y)` in (2.6) is integrable. This is equivalent to a finite
expected second-highest value (`hasFiniteRevenue_iff`), and holds if the values have a finite
mean. -/
def HasFiniteRevenue (D : ValueDist) (N : ℕ) : Prop :=
  Integrable fun y => y * (1 - D.F y) * highestPDF D (N - 1) y

theorem hasFiniteRevenue_of_mean {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) : HasFiniteRevenue D N := by
  have h1 := highestDist_integrable D hD (show 1 ≤ N - 1 by omega)
  rw [integrable_law_iff] at h1
  refine h1.mono' (((measurable_id.mul (measurable_const.sub D.F_continuous.measurable)).mul
    (measurable_highestPDF D _)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  change ‖y * (1 - D.F y) * highestPDF D (N - 1) y‖ ≤ y * highestPDF D (N - 1) y
  have h2 := highestPDF_nonneg D (N - 1) y
  rcases le_or_gt y 0 with h | h
  · have : y * (1 - D.F y) * highestPDF D (N - 1) y = 0 ∧ y * highestPDF D (N - 1) y = 0 := by
      rcases h.lt_or_eq with h | h
      · rw [highestPDF, D.f_zero y (Or.inl h)]; simp
      · simp [h]
    rw [this.1, this.2, norm_zero]
  · have h3 := D.F_le_one y
    have h4 := D.F_nonneg y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h.le (by linarith)) h2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.le (by linarith)) h2

/-- The expected second-highest of the `N` values is finite iff `y (1 - F(y)) g(y)` is
integrable. -/
theorem hasFiniteRevenue_iff (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    HasFiniteRevenue D N ↔ Integrable (fun y => y) (orderStatLaw D.law N 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [equation_C_3 D hN, integrable_withDensity_iff (measurable_secondPDF D N).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), HasFiniteRevenue,
    ← integrable_const_mul_iff (IsUnit.mk0 _ hN0)]
  refine integrable_congr (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (secondPDF_nonneg D (show 1 ≤ N by omega) y), equation_C_5 D hN]
  ring

theorem revenueIntegrand_nonneg (D : ValueDist) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y * (1 - D.F y) * highestPDF D (N - 1) y :=
  mul_nonneg (mul_nonneg hy (sub_nonneg.2 (D.F_le_one y))) (highestPDF_nonneg D _ y)

/-- **p. 18** (Krishna), "interchanging the order of integration", with a reserve price: the ex ante
expected payment is `r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, in `[0, ∞]`. -/
theorem exAntePaymentENN_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    exAntePaymentENN D N r = ENNReal.ofReal (r * (1 - D.F r) * D.F r ^ (N - 1)) +
      ∫⁻ y in Set.Ioi r, ENNReal.ofReal (y * (1 - D.F y) * highestPDF D (N - 1) y) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set h : ℝ → ENNReal := fun y => ENNReal.ofReal (y * highestPDF D (N - 1) y) with hh
  have hhm : Measurable h := (measurable_id.mul (measurable_highestPDF D _)).ennreal_ofReal
  have hG : 0 ≤ r * D.F r ^ (N - 1) := mul_nonneg hr (pow_nonneg (D.F_nonneg r) _)
  -- the payment as an integral over the region `r < y < x`
  have h1 : ∀ x ∈ Set.Ioi r, ENNReal.ofReal (thresholdPayment D N r x) =
      ENNReal.ofReal (r * D.F r ^ (N - 1)) +
        ∫⁻ y in Set.Ioi r, (Set.Ici y).indicator (fun _ => h y) x := by
    intro x hx
    have hx' : r ≤ x := le_of_lt hx
    have hnn : 0 ≤ ∫ y in r..x, y * highestPDF D (N - 1) y :=
      intervalIntegral.integral_nonneg hx' fun y hy =>
        mul_nonneg (hr.trans hy.1) (highestPDF_nonneg D _ y)
    rw [thresholdPayment, ENNReal.ofReal_add hG hnn]
    congr 1
    rw [intervalIntegral.integral_of_le hx', ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_id_mul_highestPDF D hN r x).1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
        mul_nonneg (hr.trans hy.1.le) (highestPDF_nonneg D _ y))]
    have h2 : ∀ y, (Set.Ici y).indicator (fun _ => h y) x = (Set.Iic x).indicator h y := by
      intro y
      by_cases hxy : y ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 hxy), Set.indicator_of_mem (Set.mem_Iic.2 hxy)]
      · rw [Set.indicator_of_notMem (by simpa using hxy),
          Set.indicator_of_notMem (by simpa using hxy)]
    simp only [h2]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, Set.Ioi_inter_Iic]
  have hsm : Measurable (Function.uncurry fun x y : ℝ =>
      (Set.Ici y).indicator (fun _ => h y) x) := by
    have : (Function.uncurry fun x y : ℝ => (Set.Ici y).indicator (fun _ => h y) x) =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p => h p.2 := by
      funext p
      by_cases hp : p.2 ≤ p.1
      · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_mem (f := fun _ => h p.2) (show p.1 ∈ Set.Ici p.2 from hp)
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hp)]
        exact Set.indicator_of_notMem (f := fun _ => h p.2) (show p.1 ∉ Set.Ici p.2 from hp)
    rw [this]
    exact (hhm.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [exAntePaymentENN, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := D.law) (a := r)),
    setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_add_left measurable_const,
    setLIntegral_const, law_Ioi, ← ENNReal.ofReal_mul hG,
    lintegral_lintegral_swap hsm.aemeasurable]
  congr 1
  · congr 1; ring
  · refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 ≤ y := hr.trans (le_of_lt hy)
    change ∫⁻ x in Set.Ioi r, (Set.Ici y).indicator (fun _ => h y) x ∂D.law = _
    have hsub : Set.Ici y ∩ Set.Ioi r = Set.Ici y :=
      Set.inter_eq_left.2 fun t ht => (lt_of_lt_of_le hy ht : r < t)
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hsub,
      setLIntegral_const, ← setLIntegral_one, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := D.law)),
      setLIntegral_one, law_Ioi, hh, ← ENNReal.ofReal_mul
        (mul_nonneg hy0 (highestPDF_nonneg D _ y))]
    congr 1; ring

/-- `r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, the ex ante expected payment of a bidder
(Krishna, p. 22). For `r = 0` it is (2.6). -/
noncomputable def exAntePayment (D : ValueDist) (N : ℕ) (r : ℝ) : ℝ :=
  r * (1 - D.F r) * D.F r ^ (N - 1) +
    ∫ y in Set.Ioi r, y * (1 - D.F y) * highestPDF D (N - 1) y

theorem exAntePayment_nonneg (D : ValueDist) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ exAntePayment D N r := by
  refine add_nonneg (mul_nonneg (mul_nonneg hr (sub_nonneg.2 (D.F_le_one r)))
    (pow_nonneg (D.F_nonneg r) _)) (setIntegral_nonneg measurableSet_Ioi fun y hy => ?_)
  exact revenueIntegrand_nonneg D N (hr.trans (le_of_lt hy))

theorem exAntePaymentENN_eq_ofReal {D : ValueDist} {N : ℕ} (hN : 2 ≤ N)
    (hD : HasFiniteRevenue D N) {r : ℝ} (hr : 0 ≤ r) :
    exAntePaymentENN D N r = ENNReal.ofReal (exAntePayment D N r) := by
  have h1 : 0 ≤ r * (1 - D.F r) * D.F r ^ (N - 1) :=
    mul_nonneg (mul_nonneg hr (sub_nonneg.2 (D.F_le_one r))) (pow_nonneg (D.F_nonneg r) _)
  have h2 : ∀ᵐ y ∂(volume.restrict (Set.Ioi r)), 0 ≤ y * (1 - D.F y) * highestPDF D (N - 1) y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      revenueIntegrand_nonneg D N (hr.trans (le_of_lt hy))
  rw [exAntePaymentENN_eq D hN hr, exAntePayment,
    ENNReal.ofReal_add h1 (integral_nonneg_of_ae h2),
    ofReal_integral_eq_lintegral_ofReal hD.integrableOn h2]

/-- **p. 22** (Krishna): `E[m^A(X, r)] = ∫_r^ω m^A(x, r) f(x) dx =
r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`, where `m^A(x, r)` is the expected payment (2.9),
(2.10). -/
theorem integral_thresholdPayment {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Set.Ici r, thresholdPayment D N r x ∂D.law = exAntePayment D N r := by
  have h2 : ∀ᵐ y ∂(D.law.restrict (Set.Ici r)), 0 ≤ thresholdPayment D N r y :=
    (ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      (mul_nonneg hr (pow_nonneg (D.F_nonneg y) _)).trans (threshold_le_payment D hN hr hy)
  rw [integral_eq_lintegral_of_nonneg_ae h2
    (measurable_thresholdPayment D hN r).aestronglyMeasurable]
  change (exAntePaymentENN D N r).toReal = _
  rw [exAntePaymentENN_eq_ofReal hN hD hr, ENNReal.toReal_ofReal (exAntePayment_nonneg D N hr)]

/-! ### Proposition 2.3 -/

omit [DecidableEq ι] in
/-- The expected revenue of an auction with nonnegative revenue, as a real number. -/
theorem expRevenue_eq_toReal {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (h0 : ∀ y : ι → ℝ, 0 ≤ A.revenueAt fun j => β (y j)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) =
      (∫⁻ y, ENNReal.ofReal (A.revenueAt fun j => β (y j))
        ∂(Measure.pi fun _ : ι => D.law)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (hA.revenueAt.comp_aemeasurable (aemeasurable_strategy hβ)).aestronglyMeasurable

/-- **p. 22** (Krishna): "Proposition 2.3 generalizes so as to accommodate reserve prices". In the
equilibria of the two auctions with reserve price `r ≥ 0` the expected revenues are equal. They are
`N E[m^A(X, r)]`, if the latter is finite. -/
theorem proposition_2_3_reserve [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).expRevenue (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) r) =
        (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) ∧
      (HasFiniteRevenue D (Fintype.card ι) →
        (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) =
          Fintype.card ι * exAntePayment D (Fintype.card ι) r) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D hr
  have e1 := expRevenue_eq_toReal (firstPrice_isMeasurable (ι := ι) r)
    (aemeasurable_of_monotoneOn (reserveBid_strictMonoOn D hN hr).monotoneOn) fun y => by
      rw [firstPrice_revenueAt_reserve]
      split_ifs with h
      · exact hr.trans h
      · exact le_rfl
  have e2 := expRevenue_eq_toReal (D := D) (β := fun y => y) (secondPrice_isMeasurable (ι := ι) r)
    aemeasurable_id fun y => by
      rw [secondPrice_revenueAt_reserve]
      split_ifs
      · exact hr.trans (le_max_left _ _)
      · exact le_rfl
  rw [e1, e2, h1, h2]
  refine ⟨rfl, fun hD => ?_⟩
  rw [exAntePaymentENN_eq_ofReal hN hD hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exAntePayment_nonneg D _ hr), ENNReal.toReal_natCast]

omit [DecidableEq ι] in
/-- The expected revenue without a reserve price in terms of the strategy (2.4). -/
theorem firstPrice_expRevenue_zero [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) 0) =
      (firstPrice ι 0).expRevenue (fun _ => D.law) fun _ => firstPriceBid D (Fintype.card ι) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_values_mem (ι := ι) D] with y hy
  simp only [fun j => reserveBid_zero D (N := Fintype.card ι) Fintype.one_lt_card (hy j).1.le]

/-- **(2.6)** (Krishna, p. 18): for `A = I, II` the ex ante expected payment of a bidder is
`E[m^A(X)] = ∫₀^ω y (1 - F(y)) g(y) dy`. The expected second-highest value is assumed to be finite,
for which a finite mean of the values is enough (`hasFiniteRevenue_of_mean`). -/
theorem equation_2_6 [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι))
    (i : ι) :
    ∫ x, (firstPrice ι 0).interimPayment (fun _ => D.law)
        (fun _ => firstPriceBid D (Fintype.card ι)) i (firstPriceBid D (Fintype.card ι) x) ∂D.law =
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y ∧
      ∫ x, (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := integral_thresholdPayment hN hD le_rfl
  have h2 : ∫ x, (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
      ∫ x in Set.Ici 0, thresholdPayment D (Fintype.card ι) 0 x ∂D.law := by
    have hres : D.law.restrict (Set.Ici 0) = D.law :=
      Measure.restrict_eq_self_of_ae_mem (D.ae_mem_openSupport.mono fun x hx => hx.1.le)
    rw [hres]
    refine integral_congr_ae (D.ae_mem_openSupport.mono fun x hx => ?_)
    exact (equation_2_9 D i le_rfl (openSupport_subset_closedSupport _ hx)).1 hx.1.le
  have h3 : exAntePayment D (Fintype.card ι) 0 =
      ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y := by
    simp [exAntePayment]
  refine ⟨?_, h2.trans (h1.trans h3)⟩
  rw [← h3, ← h1, ← h2]
  exact integral_congr_ae (D.ae_mem_openSupport.mono fun x hx =>
    (equation_2_5 D i (openSupport_subset_closedSupport _ hx)).2)

/-- **p. 22** (Krishna): the ex ante expected payment with a reserve price `r ≥ 0`, for `A = I, II`:
`E[m^A(X, r)] = r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy`. -/
theorem equation_2_6_reserve [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, (firstPrice ι r).interimPayment (fun _ => D.law)
        (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) ∂D.law =
        exAntePayment D (Fintype.card ι) r ∧
      ∫ x, (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x ∂D.law =
        exAntePayment D (Fintype.card ι) r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h0 : ∀ {m : ℝ → ℝ}, (∀ x ∈ closedSupport D.ω,
      (r ≤ x → m x = thresholdPayment D (Fintype.card ι) r x) ∧ (x < r → m x = 0)) →
      ∫ x, m x ∂D.law = exAntePayment D (Fintype.card ι) r := by
    intro m hm
    rw [← integral_thresholdPayment hN hD hr, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (D.ae_mem_openSupport.mono fun x hx => ?_)
    have h := hm x (openSupport_subset_closedSupport _ hx)
    by_cases hx : x ∈ Set.Ici r
    · simp only [Set.indicator_of_mem hx]; exact h.1 hx
    · simp only [Set.indicator_of_notMem hx]; exact h.2 (not_le.1 hx)
  exact ⟨h0 fun x hx => ⟨fun h => ((equation_2_10 D i hr hx).1 h).2, (equation_2_10 D i hr hx).2⟩,
    h0 fun x hx => equation_2_9 D i hr hx⟩

/-- **(2.7)** (Krishna, p. 19), in `[0, ∞]`: in both equilibria the expected revenue is the
expectation of the second-highest of the `N` values, whether or not it is finite. -/
theorem proposition_2_3_lintegral [Nontrivial ι] (D : ValueDist) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt
        fun j => firstPriceBid D (Fintype.card ι) (y j)) ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      ∫⁻ y, ENNReal.ofReal ((secondPrice ι 0).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
  have := D.isProbabilityMeasure_law
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D le_rfl
  have h3 : ∫⁻ y, ENNReal.ofReal ((secondPrice ι 0).revenueAt y)
      ∂(Measure.pi fun _ : ι => D.law) =
        ∫⁻ y, ENNReal.ofReal y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
    rw [← map_orderStat_pi (ι := ι) D.law rfl 2,
      lintegral_map ENNReal.measurable_ofReal (measurable_orderStat 2)]
    refine lintegral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
    simp only [secondPrice_revenueAt y fun j => (hy j).1.le]
  refine ⟨?_, h3⟩
  rw [← h3, h2, ← h1]
  refine lintegral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
  simp only [fun j => reserveBid_zero D (N := Fintype.card ι) Fintype.one_lt_card (hy j).1.le]

/-- **(2.7)** (Krishna, p. 19): for `A = I, II` the expected revenue is
`N ∫₀^ω y (1 - F(y)) g(y) dy = ∫₀^ω y f₂(y) dy = E[Y₂]`, where `Y₂` is the second-highest of the `N`
values and `f₂` its density. -/
theorem equation_2_7 [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι)) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) ∧
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) = Fintype.card ι *
        ∫ y in Set.Ioi (0 : ℝ), y * (1 - D.F y) * highestPDF D (Fintype.card ι - 1) y ∧
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) =
        ∫ y in Set.Ioi (0 : ℝ), y * secondPDF D (Fintype.card ι) y := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := proposition_2_3_reserve (ι := ι) D le_rfl
  have h3 : (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
      ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
    rw [← map_orderStat_pi (ι := ι) D.law rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae ((ae_values_mem D).mono fun y hy =>
      secondPrice_revenueAt y fun j => (hy j).1.le)
  have h4 := h2 hD
  rw [h3, exAntePayment, zero_mul, zero_mul, zero_add] at h4
  refine ⟨?_, h3, h4, h4.trans ?_⟩
  · rw [← firstPrice_expRevenue_zero, h1, h3]
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [equation_C_5 D hN]
    ring

/-- **Proposition 2.3** (Krishna, p. 19). If the values are independent draws from the same
distribution, the expected revenue in the symmetric equilibrium of the first-price auction is the
same as in that of the second-price auction. It is the expectation of the second-highest value.

No assumption on the mean is made. If the expected second-highest value is infinite, so is the
expected revenue of both auctions (`proposition_2_3_lintegral`); the real-valued integrals below are
then all `0` by convention. -/
theorem proposition_2_3 [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
        (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) ∧
      (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι) 2) := by
  have := D.isProbabilityMeasure_law
  refine ⟨?_, ?_⟩
  · rw [← firstPrice_expRevenue_zero, (proposition_2_3_reserve (ι := ι) D le_rfl).1]
  · rw [← map_orderStat_pi (ι := ι) D.law rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae ((ae_values_mem D).mono fun y hy =>
      secondPrice_revenueAt y fun j => (hy j).1.le)

/-! ### Comparing revenues at given values -/

/-- The revenues at the values `y`, if all of them are positive and below `ω`: `R^I = β(Y₁)` and
`R^II = Y₂`, where `Y₁` and `Y₂` are the highest and the second-highest value. -/
theorem revenue_at_values [Nontrivial ι] (D : ValueDist) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ openSupport D.ω) :
    (firstPrice ι 0).revenueAt (fun j => firstPriceBid D (Fintype.card ι) (y j)) =
        firstPriceBid D (Fintype.card ι) (orderStat 1 y) ∧
      (secondPrice ι 0).revenueAt y = orderStat 2 y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_revenueAt _ fun j => firstPriceBid_nonneg D hN _,
    secondPrice_revenueAt _ fun j => (hy j).1.le,
    orderStat_one_comp (firstPriceBid_strictMonoOn D hN).monotoneOn
      fun j => openSupport_subset_closedSupport _ (hy j)]
  exact ⟨rfl, rfl⟩

/-- An interval in the support has positive probability. -/
theorem law_Ioo_pos (D : ValueDist) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : (b : EReal) ≤ D.ω) :
    0 < D.law (Set.Ioo a b) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h1 : D.law.real (Set.Ioc a b) = D.F b - D.F a := D.law_real_Ioc hab.le
  have h2 := D.F_strictMonoOn ⟨ha, (EReal.coe_le_coe_iff.2 hab.le).trans hb⟩
    ⟨ha.trans hab.le, hb⟩ hab
  rw [measure_congr Ioo_ae_eq_Ioc]
  exact (ENNReal.toReal_pos_iff.1 (by rw [← measureReal_def, h1]; linarith)).1

omit [DecidableEq ι] in
/-- The probability that the values lie in given intervals is positive. -/
theorem pi_Ioo_pos (D : ValueDist) {a b : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j < b j)
    (hb : ∀ j, (b j : EReal) ≤ D.ω) :
    0 < (Measure.pi fun _ : ι => D.law) {y | ∀ j, y j ∈ Set.Ioo (a j) (b j)} := by
  have := D.isProbabilityMeasure_law
  have h : {y : ι → ℝ | ∀ j, y j ∈ Set.Ioo (a j) (b j)} =
      Set.univ.pi fun j => Set.Ioo (a j) (b j) := by ext y; simp
  rw [h, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ =>
    (law_Ioo_pos D (ha j) (hab j) (hb j)).ne')

/-- **p. 19** (Krishna): with positive probability the revenue `R^I` of the first-price auction
exceeds the revenue `R^II` of the second-price auction. -/
theorem claim_2_n_first [Nontrivial ι] (D : ValueDist) :
    0 < (Measure.pi fun _ : ι => D.law) {y | (secondPrice ι 0).revenueAt y <
      (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)} := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨w', hw1, hw2⟩ := exists_real_between hw.2
  have hβw := firstPriceBid_mem_Ioo D hN hw.1
  refine (pi_Ioo_pos (ι := ι) D (a := fun j => if j = i then w else 0)
    (b := fun j => if j = i then w' else firstPriceBid D (Fintype.card ι) w) (fun j => ?_)
    (fun j => ?_) fun j => ?_).trans_le (measure_mono fun y hy => ?_)
  · by_cases h : j = i <;> simp [h, hw.1.le]
  · by_cases h : j = i <;> simp [h, hw1, hβw.1]
  · by_cases h : j = i
    · simp [h, hw2.le]
    · simp only [h, ↓reduceIte]
      exact (EReal.coe_le_coe_iff.2 hβw.2.le).trans hw.2.le
  · have hyi : y i ∈ Set.Ioo w w' := by simpa using hy i
    have hyj : ∀ j, j ≠ i → y j ∈ Set.Ioo 0 (firstPriceBid D (Fintype.card ι) w) := fun j hj => by
      simpa [hj] using hy j
    have hyS : ∀ j, y j ∈ openSupport D.ω := fun j => by
      by_cases hj : j = i
      · rw [hj]; exact ⟨hw.1.trans hyi.1, (EReal.coe_lt_coe_iff.2 hyi.2).trans hw2⟩
      · exact ⟨(hyj j hj).1,
          (EReal.coe_lt_coe_iff.2 ((hyj j hj).2.trans hβw.2)).trans hw.2⟩
    obtain ⟨h1, h2⟩ := revenue_at_values D hyS
    have hmax : ∀ j, y j ≤ y i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · exact ((hyj j hj).2.trans (hβw.2.trans hyi.1)).le
    change (secondPrice ι 0).revenueAt y < _
    rw [h1, h2, orderStat_one_eq_of_forall_le hmax, ← highestRival_eq_orderStat_two hmax]
    refine ((highestRival_lt_iff y i _).2 fun j hj => (hyj j hj).2).trans ?_
    exact firstPriceBid_strictMonoOn D hN (openSupport_subset_closedSupport _ hw)
      (openSupport_subset_closedSupport _ (hyS i)) hyi.1

/-- **p. 19** (Krishna): with positive probability the revenue `R^II` of the second-price auction
exceeds the revenue `R^I` of the first-price auction. -/
theorem claim_2_n_second [Nontrivial ι] (D : ValueDist) :
    0 < (Measure.pi fun _ : ι => D.law) {y |
      ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)) <
        (secondPrice ι 0).revenueAt y} := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  have hβw := firstPriceBid_mem_Ioo D hN hw.1
  refine (pi_Ioo_pos (ι := ι) D (a := fun _ => firstPriceBid D (Fintype.card ι) w)
    (b := fun _ => w) (fun _ => hβw.1.le) (fun _ => hβw.2) fun _ => hw.2.le).trans_le
    (measure_mono fun y hy => ?_)
  have hyS : ∀ j, y j ∈ openSupport D.ω := fun j =>
    ⟨hβw.1.trans (hy j).1, (EReal.coe_lt_coe_iff.2 (hy j).2).trans hw.2⟩
  obtain ⟨h1, h2⟩ := revenue_at_values D hyS
  change _ < (secondPrice ι 0).revenueAt y
  rw [h1, h2]
  obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
  obtain ⟨k, hk⟩ := exists_orderStat_eq (by norm_num) hN y
  rw [hj, hk]
  exact (firstPriceBid_monotone D hN (hy j).2.le).trans_lt (hy k).1

/-- **p. 19** (Krishna): with uniformly distributed values and two bidders with values
`x₁ > x₂`, the first-price auction yields the higher revenue if `x₁/2 > x₂`, and the second-price
auction does if `x₁/2 < x₂ < x₁`. -/
theorem claim_2_m (h2 : Fintype.card ι = 2) {i j : ι} (hij : i ≠ j) {x : ι → ℝ}
    (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) (hlt : x j < x i) :
    (x j < x i / 2 → (secondPrice ι 0).revenueAt x < (firstPrice ι 0).revenueAt
        fun k => firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x k)) ∧
      (x i / 2 < x j → ((firstPrice ι 0).revenueAt
        fun k => firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x k)) <
          (secondPrice ι 0).revenueAt x) := by
  have : Nontrivial ι := ⟨i, j, hij⟩
  have hall : ∀ k, k = i ∨ k = j := by
    intro k
    by_contra h
    push Not at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := Finset.card_eq_three.2
      ⟨k, i, j, h.1, h.2, hij, rfl⟩
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  have hS : ∀ k, x k ∈ openSupport (uniformDist 1 one_pos).ω := fun k => by
    change x k ∈ openSupport ((1 : ℝ) : EReal)
    rw [openSupport_coe]; exact hx k
  obtain ⟨h3, h4⟩ := revenue_at_values (uniformDist 1 one_pos) hS
  have hmax : ∀ k, x k ≤ x i := fun k => by
    rcases hall k with h | h <;> rw [h]
    exact hlt.le
  have h5 : orderStat 2 x = x j := by
    rw [← highestRival_eq_orderStat_two hmax]
    refine le_antisymm ((highestRival_le_iff x i _).2 fun k hk => ?_) (le_highestRival x hij.symm)
    rw [(hall k).resolve_left hk]
  have h6 : firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) (x i) = x i / 2 := by
    have hN : 2 ≤ 2 := le_rfl
    rw [h2, firstPriceBid_eq_condMean _ (N := 2) le_rfl]
    have hF : (highestDist (uniformDist 1 one_pos) (2 - 1) le_rfl).condMeanBelow (x i) =
        (uniformDist 1 one_pos).condMeanBelow (x i) := by
      rw [condMeanBelow_eq _ (hx i).1, condMeanBelow_eq _ (hx i).1]
      simp only [highestDist_F, show 2 - 1 = 1 from rfl, pow_one]
    rw [hF, uniformDist_condMeanBelow one_pos ⟨(hx i).1, (hx i).2.le⟩]
  rw [h3, h4, h5, orderStat_one_eq_of_forall_le hmax, h6]
  exact ⟨fun h => h, fun h => h⟩

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The distributions of equilibrium prices

Krishna, *Auction Theory*, §2.4 (pp. 19-21).

* `firstPriceLaw`, `secondPriceLaw`: the distributions `L^I`, `L^II` of the revenue (the price) in
  the equilibria of the two auctions without a reserve price.
* `equation_2_8`: `E[R^II | R^I = p] = p`, for the regular conditional distribution of `R^II`.
* `proposition_2_4`: `L^II` is a mean-preserving spread of `L^I`. No finite mean is needed.
* `proposition_2_4_dominance`, `claim_2_w`: `L^I` second-order stochastically dominates `L^II`, so
  a risk-averse seller prefers the first-price auction.
* `claim_2_x`: the ranges of the two prices. `figure_2_4`: uniform values and two bidders.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology ProbabilityTheory Krishna.Foundations
  Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-! ### The laws of the prices -/

variable (ι) in
/-- The distribution `L^I` of the revenue `R^I` in the equilibrium of the first-price auction
(Krishna, p. 19). -/
noncomputable def firstPriceLaw (D : ValueDist) : Measure ℝ :=
  (Measure.pi fun _ : ι => D.law).map fun y =>
    (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j)

variable (ι) in
/-- The distribution `L^II` of the revenue `R^II` in the equilibrium of the second-price auction
(Krishna, p. 19). -/
noncomputable def secondPriceLaw (D : ValueDist) : Measure ℝ :=
  (Measure.pi fun _ : ι => D.law).map fun y => (secondPrice ι 0).revenueAt y

omit [DecidableEq ι] in
theorem measurable_firstRevenue [Nontrivial ι] (D : ValueDist) :
    Measurable fun y : ι → ℝ =>
      (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j) :=
  (firstPrice_isMeasurable 0).revenueAt.comp (Measurable.of_eval fun j =>
    (firstPriceBid_continuous D (N := Fintype.card ι) Fintype.one_lt_card).measurable.comp
      (measurable_pi_apply j))

theorem measurable_secondRevenue : Measurable fun y : ι → ℝ => (secondPrice ι 0).revenueAt y :=
  (secondPrice_isMeasurable 0).revenueAt

/-- The two prices are the equilibrium bid of the highest value, and the second-highest value. -/
theorem revenue_ae [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (firstPrice ι 0).revenueAt (fun j => firstPriceBid D (Fintype.card ι) (y j)) =
          firstPriceBid D (Fintype.card ι) (orderStat 1 y) ∧
        (secondPrice ι 0).revenueAt y = orderStat 2 y :=
  (ae_values_mem D).mono fun _ hy => revenue_at_values D hy

omit [DecidableEq ι] in
/-- `L^I` is the law of `β^I(Y₁)`. -/
theorem firstPriceLaw_eq [Nontrivial ι] (D : ValueDist) :
    firstPriceLaw ι D =
      (orderStatLaw D.law (Fintype.card ι) 1).map (firstPriceBid D (Fintype.card ι)) := by
  classical
  have := D.isProbabilityMeasure_law
  rw [firstPriceLaw, Measure.map_congr ((revenue_ae D).mono fun _ h => h.1),
    ← map_orderStat_pi (ι := ι) D.law rfl 1, Measure.map_map
      (firstPriceBid_continuous D Fintype.one_lt_card).measurable (measurable_orderStat 1)]
  rfl

/-- `L^II` is the law of the second-highest of the `N` values. -/
theorem secondPriceLaw_eq [Nontrivial ι] (D : ValueDist) :
    secondPriceLaw ι D = orderStatLaw D.law (Fintype.card ι) 2 := by
  have := D.isProbabilityMeasure_law
  rw [secondPriceLaw, Measure.map_congr ((revenue_ae D).mono fun _ h => h.2),
    ← map_orderStat_pi (ι := ι) D.law rfl 2]

theorem isProbabilityMeasure_priceLaws [Nontrivial ι] (D : ValueDist) :
    IsProbabilityMeasure (firstPriceLaw ι D) ∧ IsProbabilityMeasure (secondPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  exact ⟨by rw [firstPriceLaw]; infer_instance, by rw [secondPriceLaw]; infer_instance⟩

/-! ### The conditional law of `R^II` given the highest value -/

/-- For `x > 0` the law of the highest of `N - 1` values, conditional on being below `x`, is a
probability measure on `(0, x)`, with mean `β^I(x)`. -/
theorem condBelow_facts (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) ∧
      (∀ᵐ z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x),
        z ∈ Set.Ioo 0 x ∧ z ∈ openSupport D.ω) ∧
      Integrable (fun z => z) (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) ∧
      ∫ z, z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) =
        firstPriceBid D N x := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hm : 1 ≤ N - 1 := by omega
  have := isProbabilityMeasure_orderStatLaw D.law (N - 1) 1
  have h0 : orderStatLaw D.law (N - 1) 1 (Set.Iio x) ≠ 0 := by
    rw [orderStatLaw_one_Iio D.law hm, orderStat_law_Iic]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (D.F_pos hx)).ne'
  have hP : IsProbabilityMeasure
      (Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x) := by
    rw [condBelow_apply]
    exact cond_isProbabilityMeasure h0
  have hae : ∀ᵐ z ∂(Krishna.Foundations.condBelow (orderStatLaw D.law (N - 1) 1) x),
      z ∈ Set.Ioo 0 x ∧ z ∈ openSupport D.ω := by
    rw [condBelow_apply]
    have h1 : ∀ᵐ z ∂(cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x)), z ∈ Set.Iio x :=
      ae_cond_mem measurableSet_Iio
    have h2 : ∀ᵐ z ∂(cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x)), z ∈ openSupport D.ω := by
      refine cond_absolutelyContinuous.ae_le ?_
      rw [← highestDist_law D hm]
      exact (highestDist D (N - 1) hm).ae_mem_openSupport
    filter_upwards [h1, h2] with z h3 h4
    exact ⟨⟨h4.1, h3⟩, h4⟩
  refine ⟨hP, hae, ?_, rfl⟩
  refine Integrable.of_bound measurable_id.aestronglyMeasurable x (hae.mono fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_pos hz.1.1]
  exact hz.1.2.le

/-- A measurable inverse of the equilibrium strategy. -/
theorem exists_measurable_inverse (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    ∃ γ : ℝ → ℝ, Measurable γ ∧ ∀ x ∈ openSupport D.ω, γ (firstPriceBid D N x) = x := by
  have hs : MeasurableSet (openSupport D.ω) := (isOpen_openSupport D.ω).measurableSet
  have hemb := ContinuousOn.measurableEmbedding hs (firstPriceBid_continuous D hN).continuousOn
    ((firstPriceBid_strictMonoOn D hN).injOn.mono (openSupport_subset_closedSupport _))
  obtain ⟨γ, h1, h2⟩ := hemb.exists_measurable_extend measurable_subtype_coe fun _ => ⟨0⟩
  exact ⟨γ, h1, fun x hx => congrFun h2 ⟨x, hx⟩⟩

omit [DecidableEq ι] in
theorem highestLaw_ae_mem [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ x ∂(orderStatLaw D.law (Fintype.card ι) 1), x ∈ openSupport D.ω := by
  rw [← highestDist_law D (show 1 ≤ Fintype.card ι from Fintype.card_pos)]
  exact (highestDist D _ _).ae_mem_openSupport

/-- The joint law of the two prices, given a measurable inverse `γ` of the strategy: given
`R^I = p`, the price `R^II` has the law of the highest of `N - 1` values conditional on being below
`(β^I)⁻¹(p)`. -/
theorem map_prices_eq_compProd [Nontrivial ι] (D : ValueDist) {γ : ℝ → ℝ} (hγ : Measurable γ)
    (hinv : ∀ x ∈ openSupport D.ω, γ (firstPriceBid D (Fintype.card ι) x) = x) :
    (Measure.pi fun _ : ι => D.law).map (fun y =>
        ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
          (secondPrice ι 0).revenueAt y)) =
      firstPriceLaw ι D ⊗ₘ ((Krishna.Foundations.condBelow
        (orderStatLaw D.law (Fintype.card ι - 1) 1)).comap γ hγ) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  have := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  have hβ := (firstPriceBid_continuous D hN).measurable
  have hm : Measurable fun p : ℝ × ℝ => (firstPriceBid D (Fintype.card ι) p.1, p.2) :=
    (hβ.comp measurable_fst).prodMk measurable_snd
  have h1 : (Measure.pi fun _ : ι => D.law).map (fun y =>
      ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
        (secondPrice ι 0).revenueAt y)) =
      ((Measure.pi fun _ : ι => D.law).map fun y => (orderStat 1 y, orderStat 2 y)).map
        fun p => (firstPriceBid D (Fintype.card ι) p.1, p.2) := by
    rw [Measure.map_map hm ((measurable_orderStat 1).prodMk (measurable_orderStat 2))]
    exact Measure.map_congr ((revenue_ae D).mono fun y h => Prod.ext h.1 h.2)
  rw [h1, map_orderStat_one_two_eq_compProd D.law rfl hN, map_orderStat_pi D.law rfl 1,
    firstPriceLaw_eq]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hβ]
  refine lintegral_congr_ae ((highestLaw_ae_mem D).mono fun x hx => ?_)
  simp only [Kernel.comap_apply, hinv x hx]
  rfl

/-- **(2.8)** (Krishna, p. 20): `E[R^II | R^I = p] = p`. For almost every price `p` in the
first-price auction, the conditional law of the price in the second-price auction is that of the
highest of `N - 1` values given that it is below `(β^I)⁻¹(p)`; its mean is
`β^I((β^I)⁻¹(p)) = p`. -/
theorem equation_2_8 [Nontrivial ι] (D : ValueDist) :
    ∀ᵐ p ∂(firstPriceLaw ι D),
      (∃ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x = p ∧
        condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
            (fun y => (firstPrice ι 0).revenueAt
              fun j => firstPriceBid D (Fintype.card ι) (y j))
            (Measure.pi fun _ : ι => D.law) p =
          cond (orderStatLaw D.law (Fintype.card ι - 1) 1) (Set.Iio x)) ∧
      ∫ z, z ∂(condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
          (fun y => (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
          (Measure.pi fun _ : ι => D.law) p) = p := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have : IsProbabilityMeasure (Measure.pi fun _ : ι => D.law) := inferInstance
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  obtain ⟨γ, hγ, hinv⟩ := exists_measurable_inverse D hN
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd (μ := Measure.pi fun _ : ι => D.law)
    (measurable_firstRevenue D).aemeasurable
    (measurable_secondRevenue (ι := ι)).aemeasurable (map_prices_eq_compProd D hγ hinv)
  change ∀ᵐ p ∂(firstPriceLaw ι D), _ = _ at h1
  have h2 : ∀ᵐ p ∂(firstPriceLaw ι D),
      ∃ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x = p := by
    refine (ae_map_iff (measurable_firstRevenue D).aemeasurable ?_).2 ?_
    · exact (isOpen_openSupport D.ω).measurableSet.image_of_continuousOn_injOn
        (firstPriceBid_continuous D hN).continuousOn
        ((firstPriceBid_strictMonoOn D hN).injOn.mono (openSupport_subset_closedSupport _))
    · filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
      obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
      exact ⟨orderStat 1 y, hj ▸ hy' j, hy.1.symm⟩
  filter_upwards [h1, h2] with p h3 ⟨x, hx, hxp⟩
  have h4 : condDistrib (fun y : ι → ℝ => (secondPrice ι 0).revenueAt y)
      (fun y => (firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
      (Measure.pi fun _ : ι => D.law) p =
      cond (orderStatLaw D.law (Fintype.card ι - 1) 1) (Set.Iio x) := by
    rw [h3, Kernel.comap_apply, ← hxp, hinv x hx, condBelow_apply]
  refine ⟨⟨x, hx, hxp, h4⟩, ?_⟩
  rw [h4]
  exact hxp

/-! ### Proposition 2.4 -/

/-- **Proposition 2.4** (Krishna, p. 20). With independent and identically distributed values the
distribution of equilibrium prices in the second-price auction is a mean-preserving spread of the
distribution of equilibrium prices in the first-price auction. The values need not have a finite
mean: the added noise has conditional mean zero in any case. -/
theorem proposition_2_4 [Nontrivial ι] (D : ValueDist) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread (firstPriceLaw ι D) (secondPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have := isFiniteKernel_condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)
  have := (isProbabilityMeasure_priceLaws (ι := ι) D).1
  have := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  obtain ⟨γ, hγ, hinv⟩ := exists_measurable_inverse D hN
  have hβ := (firstPriceBid_continuous D hN).measurable
  set K := (Krishna.Foundations.condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1)).comap γ hγ
    with hK
  -- the prices at which the inverse is correct
  set G : Set ℝ := {p | γ p ∈ openSupport D.ω ∧ firstPriceBid D (Fintype.card ι) (γ p) = p}
    with hG
  have hGm : MeasurableSet G :=
    (hγ (isOpen_openSupport D.ω).measurableSet).inter (measurableSet_eq_fun (hβ.comp hγ)
      measurable_id)
  have hsub : Measurable fun q : ℝ × ℝ => q.2 - q.1 := measurable_snd.sub measurable_fst
  classical
  set κ : Kernel ℝ ℝ := Kernel.piecewise hGm ((Kernel.id ×ₖ K).map fun q => q.2 - q.1)
    (Kernel.const ℝ (Measure.dirac 0)) with hκ
  have hκG : ∀ p ∈ G, κ p = (K p).map fun z => z - p := by
    intro p hp
    rw [hκ, Kernel.piecewise_apply, ite_eq_left hp, Kernel.map_apply _ hsub, Kernel.prod_apply,
      Kernel.id_apply, Measure.dirac_prod, Measure.map_map hsub measurable_prodMk_left]
    rfl
  have hκG' : ∀ p ∉ G, κ p = Measure.dirac 0 := fun p hp => by
    rw [hκ, Kernel.piecewise_apply, ite_eq_right hp, Kernel.const_apply]
  have hKG : ∀ p, K p =
      Krishna.Foundations.condBelow (orderStatLaw D.law (Fintype.card ι - 1) 1) (γ p) :=
    fun p => Kernel.comap_apply _ hγ p
  refine ⟨κ, ⟨fun p => ?_⟩, fun p => ?_, ?_⟩
  · by_cases hp : p ∈ G
    · have := (condBelow_facts D hN hp.1.1).1
      rw [hκG p hp, hKG]
      infer_instance
    · rw [hκG' p hp]; infer_instance
  · by_cases hp : p ∈ G
    · obtain ⟨h1, -, h3, h4⟩ := condBelow_facts D hN hp.1.1
      rw [hκG p hp, hKG]
      constructor
      · rw [integrable_map_measure (g := fun z => z) (f := fun z => z - p)
          measurable_id.aestronglyMeasurable (by fun_prop)]
        exact h3.sub (integrable_const p)
      · rw [integral_map (f := fun z => z) (by fun_prop) measurable_id.aestronglyMeasurable,
          integral_sub h3 (integrable_const p), h4, hp.2]
        simp
    · rw [hκG' p hp]
      exact ⟨integrable_dirac (by simp), by simp⟩
  · have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have hκM : IsMarkovKernel κ := ⟨fun p => by
      by_cases hp : p ∈ G
      · have := (condBelow_facts D hN hp.1.1).1
        rw [hκG p hp, hKG]
        infer_instance
      · rw [hκG' p hp]; infer_instance⟩
    have h1 : secondPriceLaw ι D = ((Measure.pi fun _ : ι => D.law).map (fun y =>
        ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j),
          (secondPrice ι 0).revenueAt y))).map Prod.snd := by
      rw [Measure.map_map measurable_snd
        ((measurable_firstRevenue D).prodMk measurable_secondRevenue)]
      rfl
    rw [h1, map_prices_eq_compProd D hγ hinv]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_snd hs, Measure.map_apply hadd hs,
      Measure.compProd_apply (measurable_snd hs), Measure.compProd_apply (hadd hs),
      firstPriceLaw_eq,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_snd hs)) hβ,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hadd hs)) hβ]
    refine lintegral_congr_ae ((highestLaw_ae_mem D).mono fun x hx => ?_)
    have hxG : firstPriceBid D (Fintype.card ι) x ∈ G := by
      rw [hG, Set.mem_ofPred_eq, hinv x hx]; exact ⟨hx, rfl⟩
    beta_reduce
    rw [hκG _ hxG, Measure.map_apply (by fun_prop) (measurable_prodMk_left (hadd hs))]
    congr 1
    ext z
    simp

/-! ### Second-order stochastic dominance -/

/-- **p. 21** (Krishna): the first-price distribution of prices second-order stochastically
dominates the second-price distribution: `E[U(R^I)] ≥ E[U(R^II)]` for every concave `U` on the
support of the values. The expected second-highest value is assumed to be finite. (The two prices
have different ranges, so the dominance is stated for concave functions on the larger one.) -/
theorem proposition_2_4_dominance [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) {U : ℝ → ℝ} (hU : ConcaveOn ℝ (closedSupport D.ω) U)
    (hi : Integrable U (secondPriceLaw ι D)) :
    Integrable U (firstPriceLaw ι D) ∧
      ∫ p, U p ∂(secondPriceLaw ι D) ≤ ∫ p, U p ∂(firstPriceLaw ι D) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1N : 1 ≤ Fintype.card ι := by omega
  set ν := orderStatLaw D.law (Fintype.card ι - 1) 1 with hν
  set K := Krishna.Foundations.condBelow ν with hK
  set μ := orderStatLaw D.law (Fintype.card ι) 1 with hμ
  have : IsFiniteKernel K := isFiniteKernel_condBelow ν
  have : IsProbabilityMeasure μ := isProbabilityMeasure_orderStatLaw D.law (Fintype.card ι) 1
  have hβc := firstPriceBid_continuous D hN
  have hS := highestLaw_ae_mem (ι := ι) D
  have hII : secondPriceLaw ι D = (μ ⊗ₘ K).map Prod.snd := by
    rw [secondPriceLaw_eq, ← map_orderStat_pi (ι := ι) D.law rfl 2, hμ, hK, hν,
      ← map_orderStat_pi (ι := ι) D.law rfl 1, ← map_orderStat_one_two_eq_compProd D.law rfl hN,
      Measure.map_map measurable_snd ((measurable_orderStat 1).prodMk (measurable_orderStat 2))]
    rfl
  have hUo : ContinuousOn U (openSupport D.ω) :=
    (hU.subset (openSupport_subset_closedSupport _) (openSupport_convex _)).continuousOn
      (isOpen_openSupport _)
  have hβS : ∀ x ∈ openSupport D.ω, firstPriceBid D (Fintype.card ι) x ∈ openSupport D.ω :=
    fun x hx => ⟨(firstPriceBid_mem_Ioo D hN hx.1).1,
      (EReal.coe_lt_coe_iff.2 (firstPriceBid_mem_Ioo D hN hx.1).2).trans hx.2⟩
  have aesm : ∀ {ρ : Measure ℝ} {g : ℝ → ℝ}, (∀ᵐ x ∂ρ, x ∈ openSupport D.ω) →
      ContinuousOn g (openSupport D.ω) → AEStronglyMeasurable g ρ := by
    intro ρ g h1 h2
    have h3 := h2.aestronglyMeasurable (μ := ρ) (isOpen_openSupport D.ω).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h1] at h3
  have hSII : ∀ᵐ x ∂((μ ⊗ₘ K).map Prod.snd), x ∈ openSupport D.ω := by
    rw [← hII, secondPriceLaw]
    refine (ae_map_iff measurable_secondRevenue.aemeasurable
      (isOpen_openSupport D.ω).measurableSet).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  have hUII := aesm hSII hUo
  have hUI : AEStronglyMeasurable (fun x => U (firstPriceBid D (Fintype.card ι) x)) μ :=
    aesm hS (hUo.comp hβc.continuousOn hβS)
  rw [hII] at hi ⊢
  have i2 : Integrable (fun p : ℝ × ℝ => U p.2) (μ ⊗ₘ K) :=
    (integrable_map_measure hUII measurable_snd.aemeasurable).1 hi
  have i3 : ∀ᵐ x ∂μ, Integrable U (K x) :=
    ((Measure.integrable_compProd_iff i2.aestronglyMeasurable).1 i2).1
  have i4 : Integrable (fun x => ∫ z, U z ∂(K x)) μ := by
    have h1 := i2
    rw [Measure.compProd] at h1
    exact h1.integral_compProd
  have i5 : Integrable (firstPriceBid D (Fintype.card ι)) μ := by
    have h1 := (hasFiniteRevenue_iff D hN).1 hD
    rw [← secondPriceLaw_eq, hII] at h1
    have h2 : Integrable (fun p : ℝ × ℝ => p.2) (μ ⊗ₘ K) :=
      (integrable_map_measure (g := fun z => z) measurable_id.aestronglyMeasurable
        measurable_snd.aemeasurable).1 h1
    rw [Measure.compProd] at h2
    exact h2.integral_compProd
  -- Jensen's inequality for almost every `x`
  have hJ : ∀ᵐ x ∂μ, ∫ z, U z ∂(K x) ≤ U (firstPriceBid D (Fintype.card ι) x) := by
    filter_upwards [hS, i3] with x hx h2
    obtain ⟨h3, h4, h5, h6⟩ := condBelow_facts D hN hx.1
    obtain ⟨s, hs⟩ := exists_supergradient hU (hβS x hx)
    have h7 : ∫ z, U z ∂(K x) ≤ ∫ z, (U (firstPriceBid D (Fintype.card ι) x) +
        s * (z - firstPriceBid D (Fintype.card ι) x)) ∂(K x) := by
      refine integral_mono_ae h2 ((integrable_const _).add
        ((h5.sub (integrable_const _)).const_mul s)) ?_
      filter_upwards [h4] with z hz
      exact hs _ (openSupport_subset_closedSupport _ hz.2)
    refine h7.trans_eq ?_
    have h8 : Integrable (fun z => s * (z - firstPriceBid D (Fintype.card ι) x)) (K x) :=
      (h5.sub (integrable_const _)).const_mul s
    have h9 : IsProbabilityMeasure (K x) := h3
    have h10 : ∫ z, z ∂(K x) = firstPriceBid D (Fintype.card ι) x := h6
    have h11 : Integrable (fun z : ℝ => z) (K x) := h5
    rw [integral_add (integrable_const _) h8, integral_const_mul,
      integral_sub h11 (integrable_const _), h10]
    simp
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨s, hs⟩ := exists_supergradient hU hc
  have i6 : Integrable (fun x => U c + s * (firstPriceBid D (Fintype.card ι) x - c)) μ :=
    (integrable_const _).add ((i5.sub (integrable_const c)).const_mul s)
  have i7 : Integrable (fun x => U (firstPriceBid D (Fintype.card ι) x)) μ := by
    refine Integrable.mono' (i4.abs.add i6.abs) hUI ?_
    filter_upwards [hJ, hS] with x h1 h2
    have h3 := hs _ (openSupport_subset_closedSupport _ (hβS x h2))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (∫ z, U z ∂(K x)),
        abs_nonneg (U c + s * (firstPriceBid D (Fintype.card ι) x - c))]
    · linarith [le_abs_self (U c + s * (firstPriceBid D (Fintype.card ι) x - c)),
        abs_nonneg (∫ z, U z ∂(K x))]
  have hSI : ∀ᵐ x ∂(μ.map (firstPriceBid D (Fintype.card ι))), x ∈ openSupport D.ω :=
    (ae_map_iff hβc.measurable.aemeasurable (isOpen_openSupport D.ω).measurableSet).2
      (hS.mono hβS)
  have hUI' := aesm hSI hUo
  rw [firstPriceLaw_eq]
  refine ⟨(integrable_map_measure hUI' hβc.measurable.aemeasurable).2 i7, ?_⟩
  rw [integral_map measurable_snd.aemeasurable hUII, Measure.integral_compProd i2,
    integral_map hβc.measurable.aemeasurable hUI']
  exact integral_mono_ae i4 i7 hJ

/-- **p. 21** (Krishna): a risk-averse seller prefers the first-price auction. If his utility `U` is
concave on the range of prices, his expected utility from the revenue is at least as high in the
equilibrium of the first-price auction as in that of the second-price auction. -/
theorem claim_2_w [Nontrivial ι] {D : ValueDist} (hD : HasFiniteRevenue D (Fintype.card ι))
    {U : ℝ → ℝ} (hU : ConcaveOn ℝ (closedSupport D.ω) U)
    (hi : Integrable (fun y : ι → ℝ => U ((secondPrice ι 0).revenueAt y))
      (Measure.pi fun _ : ι => D.law)) :
    ∫ y, U ((secondPrice ι 0).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) ≤
      ∫ y, U ((firstPrice ι 0).revenueAt fun j => firstPriceBid D (Fintype.card ι) (y j))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hUo : ContinuousOn U (openSupport D.ω) :=
    (hU.subset (openSupport_subset_closedSupport _) (openSupport_convex _)).continuousOn
      (isOpen_openSupport _)
  have aesm : ∀ {ρ : Measure ℝ}, (∀ᵐ x ∂ρ, x ∈ openSupport D.ω) → AEStronglyMeasurable U ρ := by
    intro ρ h1
    have h3 := hUo.aestronglyMeasurable (μ := ρ) (isOpen_openSupport D.ω).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem h1] at h3
  have hm : MeasurableSet {x | x ∈ openSupport D.ω} := (isOpen_openSupport D.ω).measurableSet
  have h1 : AEStronglyMeasurable U (secondPriceLaw ι D) := by
    refine aesm ((ae_map_iff measurable_secondRevenue.aemeasurable hm).2 ?_)
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  have h2 : AEStronglyMeasurable U (firstPriceLaw ι D) := by
    refine aesm ((ae_map_iff (measurable_firstRevenue D).aemeasurable hm).2 ?_)
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    have h3 := hy' j
    have h4 := firstPriceBid_mem_Ioo D hN h3.1
    rw [hy.1, hj]
    exact ⟨h4.1, (EReal.coe_lt_coe_iff.2 h4.2).trans h3.2⟩
  have h3 := (proposition_2_4_dominance (ι := ι) hD hU
    ((integrable_map_measure h1 measurable_secondRevenue.aemeasurable).2 hi)).2
  rw [secondPriceLaw] at h1 h3
  rw [firstPriceLaw] at h2 h3
  rwa [integral_map measurable_secondRevenue.aemeasurable h1,
    integral_map (measurable_firstRevenue D).aemeasurable h2] at h3

/-! ### The ranges of the prices -/

/-- **p. 19** (Krishna): in the second-price auction the revenue ranges between `0` and `ω`, in the
first-price auction only between `0` and `E[Y₁]`: the prices are almost surely in these intervals,
and with positive probability arbitrarily close to the upper ends. -/
theorem claim_2_x [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    (∀ᵐ p ∂(firstPriceLaw ι D),
        p ∈ Set.Ioo 0 (∫ y, y ∂(orderStatLaw D.law (Fintype.card ι - 1) 1))) ∧
      (∀ p < ∫ y, y ∂(orderStatLaw D.law (Fintype.card ι - 1) 1),
        0 < firstPriceLaw ι D (Set.Ioi p)) ∧
      (∀ᵐ p ∂(secondPriceLaw ι D), p ∈ openSupport D.ω) ∧
      ∀ p : ℝ, (p : EReal) < D.ω → 0 < secondPriceLaw ι D (Set.Ioi p) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : MeasurableSet {x | x ∈ openSupport D.ω} := (isOpen_openSupport D.ω).measurableSet
  have hhigh : ∀ w ∈ openSupport D.ω, 0 < (Measure.pi fun _ : ι => D.law)
      {y | (∀ j, y j ∈ openSupport D.ω) ∧ ∀ j, w < y j} := by
    intro w hw
    obtain ⟨w', h1, h2⟩ := exists_real_between hw.2
    refine (pi_Ioo_pos (ι := ι) D (a := fun _ => w) (b := fun _ => w') (fun _ => hw.1.le)
      (fun _ => h1) fun _ => h2.le).trans_le (measure_mono fun y hy => ⟨fun j => ?_, fun j => ?_⟩)
    · exact ⟨hw.1.trans (hy j).1, (EReal.coe_lt_coe_iff.2 (hy j).2).trans h2⟩
    · exact (hy j).1
  refine ⟨?_, fun p hp => ?_, ?_, fun p hp => ?_⟩
  · refine (ae_map_iff (measurable_firstRevenue D).aemeasurable measurableSet_Ioo).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    rw [hy.1, hj]
    exact ⟨(firstPriceBid_mem_Ioo D hN (hy' j).1).1, (claim_2_i D hD hN _).2 (hy' j).2⟩
  · obtain ⟨w, hw, hpw⟩ : ∃ w ∈ openSupport D.ω, p < firstPriceBid D (Fintype.card ι) w := by
      by_contra hno
      push Not at hno
      -- then `β ≤ p` everywhere, by continuity and since `β` is constant beyond `ω`
      have hle : ∀ᵐ x ∂(highestDist D (Fintype.card ι) (by omega)).law,
          firstPriceBid D (Fintype.card ι) x ≤ p :=
        (highestDist D (Fintype.card ι) (by omega)).ae_mem_openSupport.mono hno
      have hcl : ∀ x ∈ closedSupport D.ω, firstPriceBid D (Fintype.card ι) x ≤ p := by
        intro x hx
        by_contra h
        push Not at h
        have hx0 : 0 < x := by
          by_contra h'
          obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
          have h3 := hno w hw
          have h4 := firstPriceBid_monotone D hN ((not_lt.1 h').trans hw.1.le)
          linarith
        have h1 := ((firstPriceBid_continuous D hN).tendsto x).eventually (lt_mem_nhds h)
        have h2 : ∀ᶠ y in 𝓝[<] x, p < firstPriceBid D (Fintype.card ι) y ∧ y ∈ Set.Ioo 0 x :=
          (h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx0)
        obtain ⟨y, hy1, hy2⟩ := h2.exists
        exact absurd (hno y ⟨hy2.1, (EReal.coe_lt_coe_iff.2 hy2.2).trans_le hx.2⟩)
          (not_le.2 hy1)
      have hall : ∀ x, firstPriceBid D (Fintype.card ι) x ≤ p := by
        intro x
        rcases le_or_gt (x : EReal) D.ω with h | h
        · rcases le_or_gt 0 x with h0 | h0
          · exact hcl x ⟨h0, h⟩
          · exact (firstPriceBid_monotone D hN h0.le).trans (hcl 0 ⟨le_rfl, D.ω_pos.le⟩)
        · obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w :=
            ⟨D.ω.toReal, (EReal.coe_toReal (ne_top_of_lt h) (ne_bot_of_gt D.ω_pos)).symm⟩
          have hwx : w < x := by rw [hw] at h; exact_mod_cast h
          have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
          have h1 := hcl w ⟨hw0.le, hw.ge⟩
          have h2 : firstPriceBid D (Fintype.card ι) x = firstPriceBid D (Fintype.card ι) w := by
            have hm1 : 1 ≤ Fintype.card ι - 1 := by omega
            have e1 : (highestDist D _ hm1).F x = 1 := (highestDist D _ hm1).F_eq_one h.le
            have e2 : (highestDist D _ hm1).F w = 1 := (highestDist D _ hm1).F_eq_one hw.le
            have e3 := (highestDist D _ hm1).setIntegral_law_Iio (fun t => t) hw0.le
            have e4 := (highestDist D _ hm1).setIntegral_law_Iio (fun t => t) (hw0.trans hwx).le
            have e5 := condMean_mul_eq_setIntegral (highestDist D _ hm1) hw0
            have e6 := condMean_mul_eq_setIntegral (highestDist D _ hm1) (hw0.trans hwx)
            rw [e2, one_mul] at e5
            rw [e1, one_mul] at e6
            rw [firstPriceBid_eq_condMean D hm1, firstPriceBid_eq_condMean D hm1, e5, e6]
            have := (highestDist D _ hm1).isProbabilityMeasure_law
            refine setIntegral_congr_set ?_
            filter_upwards [(highestDist D _ hm1).ae_mem_openSupport] with t ht
            have ht' : t < w := by
              have := ht.2
              change (t : EReal) < D.ω at this
              rw [hw] at this; exact_mod_cast this
            exact propext ⟨fun _ => ht', fun _ => ht'.trans hwx⟩
          rw [h2]; exact h1
      exact absurd (le_of_tendsto' (firstPriceBid_tendsto D hD hN) hall) (not_le.2 hp)
    rw [firstPriceLaw, Measure.map_apply (measurable_firstRevenue D) measurableSet_Ioi]
    refine (hhigh w hw).trans_le (measure_mono fun y hy => ?_)
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos y
    change p < (firstPrice ι 0).revenueAt _
    rw [(revenue_at_values D hy.1).1, hj]
    exact hpw.trans_le (firstPriceBid_monotone D hN (hy.2 j).le)
  · refine (ae_map_iff measurable_secondRevenue.aemeasurable hm).2 ?_
    filter_upwards [revenue_ae (ι := ι) D, ae_values_mem (ι := ι) D] with y hy hy'
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    rw [hy.2, hj]
    exact hy' j
  · obtain ⟨w, hw, hpw⟩ : ∃ w ∈ openSupport D.ω, p < w := by
      obtain ⟨w, h1, h2⟩ := exists_real_between (max_lt hp D.ω_pos)
      obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
      exact ⟨w, ⟨by exact_mod_cast h4, h2⟩, by exact_mod_cast h3⟩
    rw [secondPriceLaw, Measure.map_apply measurable_secondRevenue measurableSet_Ioi]
    refine (hhigh w hw).trans_le (measure_mono fun y hy => ?_)
    obtain ⟨j, hj⟩ := exists_orderStat_eq (by norm_num) hN y
    change p < (secondPrice ι 0).revenueAt y
    rw [(revenue_at_values D hy.1).2, hj]
    exact hpw.trans (hy.2 j)

/-! ### Figure 2.4 -/

/-- The distribution functions of the two prices: `L^I(β^I(x)) = F(x)^N` and
`L^II(p) = F(p)^N + N F(p)^{N-1} (1 - F(p))`. -/
theorem priceLaw_cdf [Nontrivial ι] (D : ValueDist) :
    (∀ x ∈ openSupport D.ω, (firstPriceLaw ι D).real
        (Set.Iic (firstPriceBid D (Fintype.card ι) x)) = D.F x ^ Fintype.card ι) ∧
      ∀ p, (secondPriceLaw ι D).real (Set.Iic p) = D.F p ^ Fintype.card ι +
        Fintype.card ι * D.F p ^ (Fintype.card ι - 1) * (1 - D.F p) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  constructor
  · intro x hx
    rw [firstPriceLaw_eq, ← highestDist_law D (show 1 ≤ Fintype.card ι by omega),
      map_measureReal_apply (firstPriceBid_continuous D hN).measurable measurableSet_Iic,
      ← highestDist_F D (show 1 ≤ Fintype.card ι by omega), F_eq_measureReal]
    refine measureReal_congr ?_
    filter_upwards [(highestDist D (Fintype.card ι) (by omega)).ae_mem_openSupport] with t ht
    exact propext ((firstPriceBid_strictMonoOn D hN).le_iff_le
      (openSupport_subset_closedSupport _ ht) (openSupport_subset_closedSupport _ hx))
  · intro p
    rw [secondPriceLaw_eq]
    change orderStatCDF D.law (Fintype.card ι) 2 p = _
    rw [(equation_C_2 D hN p).1]

/-- **Figure 2.4** (Krishna, p. 21): the distributions of prices for uniform values on `[0, 1]` and
two bidders: `L^I(p) = 4p²` on `[0, 1/2]` and `1` above, `L^II(p) = 2p - p²` on `[0, 1]`. They
cross once, at `p = 2/5`. The two shaded areas between them are equal (to `4/75`), so the means are
the same. -/
theorem figure_2_4 (h2 : Fintype.card ι = 2) :
    (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (firstPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 4 * p ^ 2) ∧
      (∀ p, 1 / 2 ≤ p → (firstPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        (secondPriceLaw ι (uniformDist 1 one_pos)).real (Set.Iic p) = 2 * p - p ^ 2) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) (2 / 5), 4 * p ^ 2 < 2 * p - p ^ 2) ∧
      (∀ p ∈ Set.Ioc (2 / 5 : ℝ) (1 / 2), 2 * p - p ^ 2 < 4 * p ^ 2) ∧
      (∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, 2 * p - p ^ 2 < 1) ∧
      ∫ p in (0 : ℝ)..(2 / 5), ((2 * p - p ^ 2) - 4 * p ^ 2) = 4 / 75 ∧
      (∫ p in (2 / 5 : ℝ)..(1 / 2), (4 * p ^ 2 - (2 * p - p ^ 2))) +
        ∫ p in (1 / 2 : ℝ)..1, (1 - (2 * p - p ^ 2)) = 4 / 75 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  obtain ⟨h3, h4⟩ := priceLaw_cdf (ι := ι) (uniformDist 1 one_pos)
  have hβ : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      firstPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x = x / 2 := by
    intro x hx
    rw [h2, firstPriceBid_eq_condMean _ (N := 2) le_rfl]
    have hF : (highestDist (uniformDist 1 one_pos) (2 - 1) le_rfl).condMeanBelow x =
        (uniformDist 1 one_pos).condMeanBelow x := by
      rw [condMeanBelow_eq _ hx.1, condMeanBelow_eq _ hx.1]
      simp only [highestDist_F, show 2 - 1 = 1 from rfl, pow_one]
    rw [hF, uniformDist_condMeanBelow one_pos hx]
  have hPr := (isProbabilityMeasure_priceLaws (ι := ι) (uniformDist 1 one_pos)).1
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, ?_, ?_⟩
  · have hx : 2 * p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have h5 := h3 (2 * p) (by
      change _ ∈ openSupport ((1 : ℝ) : EReal)
      rw [openSupport_coe]; exact hx)
    rw [hβ _ ⟨hx.1, hx.2.le⟩, uniformDist_F one_pos ⟨hx.1.le, hx.2.le⟩, h2] at h5
    rw [show 2 * p / 2 = p by ring] at h5
    rw [h5]; ring
  · have h5 : ∀ᵐ q ∂(firstPriceLaw ι (uniformDist 1 one_pos)), q ∈ Set.Iic p := by
      rw [firstPriceLaw_eq]
      refine (ae_map_iff (firstPriceBid_continuous _ hN).measurable.aemeasurable
        measurableSet_Iic).2 ?_
      filter_upwards [highestLaw_ae_mem (ι := ι) (uniformDist 1 one_pos)] with x hx
      have hx' : x ∈ openSupport ((1 : ℝ) : EReal) := hx
      rw [openSupport_coe] at hx'
      rw [hβ x ⟨hx'.1, hx'.2.le⟩]
      exact (show x / 2 ≤ p by linarith [hx'.2])
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 (ae_iff.1 h5),
      ENNReal.toReal_one]
  · rw [h4, uniformDist_F one_pos hp, h2]
    norm_num
    ring
  · nlinarith [hp.1, hp.2, mul_pos hp.1 (sub_pos.2 hp.2)]
  · nlinarith [hp.1, hp.2]
  · nlinarith [hp.1, hp.2, mul_pos (sub_pos.2 hp.2) (sub_pos.2 hp.2)]
  · have : ∀ p : ℝ, HasDerivAt (fun p => p ^ 2 - 5 / 3 * p ^ 3) ((2 * p - p ^ 2) - 4 * p ^ 2) p :=
      fun p => (((hasDerivAt_id p).fun_pow 2).fun_sub
        (((hasDerivAt_id p).fun_pow 3).const_mul (5 / 3))).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => this p)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · have h5 : ∀ p : ℝ, HasDerivAt (fun p => 5 / 3 * p ^ 3 - p ^ 2)
        (4 * p ^ 2 - (2 * p - p ^ 2)) p :=
      fun p => ((((hasDerivAt_id p).fun_pow 3).const_mul (5 / 3)).fun_sub
        ((hasDerivAt_id p).fun_pow 2)).congr_deriv (by simp; ring)
    have h6 : ∀ p : ℝ, HasDerivAt (fun p => p - p ^ 2 + p ^ 3 / 3) (1 - (2 * p - p ^ 2)) p :=
      fun p => (((hasDerivAt_id p).fun_sub ((hasDerivAt_id p).fun_pow 2)).fun_add
        (((hasDerivAt_id p).fun_pow 3).div_const 3)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h5 p)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h6 p)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The optimal reserve price

Krishna, *Auction Theory*, §2.5 (pp. 22-24). The seller values the object at `x₀ ∈ [0, ω)`.

* `Format.sellerPayoff`: the seller's expected payoff in an auction, the expected revenue plus `x₀`
  if the object is not sold. `sellerPayoff_reserve`: in the equilibria of both auctions with
  reserve price `r` it is `sellerProfit D N x₀ r = N E[m^A(X, r)] + F(r)^N x₀`.
* `equation_2_11`: the derivative of the seller's payoff.
* `claim_2_q`, `claim_2_r`, `claim_2_s`: the exclusion principle. The reserve price should exceed
  `x₀`. If `x₀ = 0` this holds without the assumption that the hazard rate is bounded.
* `equation_2_12`: the first-order condition is necessary; `equation_2_12_sufficient`: it is
  sufficient, and determines the optimal reserve price, if the hazard rate is nondecreasing;
  `claim_2_t`: then the optimal reserve price does not depend on the number of bidders.
* `exists_optimal_reserve`: an optimal reserve price exists if the values have a finite mean, and
  `optimal_reserve_needs_mean`: it need not exist otherwise.
* `figure_2_5`: uniform values. `claim_2_v`: a positive reserve price is inefficient.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The seller's payoff -/

omit [DecidableEq ι] in
/-- **p. 22** (Krishna): the seller's expected payoff if the object is worth `x₀` to him when it is
not sold: the expectation of the revenue plus `x₀` times the probability that nobody gets the
object. -/
noncomputable def Format.sellerPayoff (A : Format ι) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (x₀ : ℝ) : ℝ :=
  ∫ y, (A.revenueAt (fun j => β j (y j)) +
    (1 - ∑ i, winProb A.reserve (fun j => β j (y j)) i) * x₀) ∂(Measure.pi μ)

/-- **p. 22** (Krishna): `Π₀ = N E[m^A(X, r)] + F(r)^N x₀`. -/
noncomputable def sellerProfit (D : ValueDist) (N : ℕ) (x₀ r : ℝ) : ℝ :=
  N * exAntePayment D N r + D.F r ^ N * x₀

omit [DecidableEq ι] in
/-- The probability that all values are below `r` is `F(r)^N`. -/
theorem prob_all_lt (D : ValueDist) (r : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {y | ∀ j, y j < r} = D.F r ^ Fintype.card ι := by
  have := D.isProbabilityMeasure_law
  have h : {y : ι → ℝ | ∀ j, y j < r} = Set.univ.pi fun _ => Set.Iio r := by ext y; simp
  rw [h, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
    ← measureReal_def, D.law_real_Iio]

omit [DecidableEq ι] in
theorem integrable_revenue_of_lintegral {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (h0 : ∀ y : ι → ℝ, 0 ≤ A.revenueAt fun j => β (y j))
    (hfin : ∫⁻ y, ENNReal.ofReal (A.revenueAt fun j => β (y j))
      ∂(Measure.pi fun _ : ι => D.law) ≠ ⊤) :
    Integrable (fun y => A.revenueAt fun j => β (y j)) (Measure.pi fun _ : ι => D.law) := by
  refine ⟨(hA.revenueAt.comp_aemeasurable (aemeasurable_strategy hβ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  exact lt_top_iff_ne_top.2 hfin

omit [DecidableEq ι] in
/-- If the bidders with values of at least `r` are those who reach the reserve price, the object
remains unsold with probability `F(r)^N`. -/
theorem sellerPayoff_eq {A : Format ι} [Nonempty ι] {D : ValueDist} {β : ℝ → ℝ} {r : ℝ}
    (hβ : ∀ x ∈ openSupport D.ω, A.reserve ≤ β x ↔ r ≤ x)
    (hint : Integrable (fun y => A.revenueAt fun j => β (y j)) (Measure.pi fun _ : ι => D.law))
    (x₀ : ℝ) :
    A.sellerPayoff (fun _ => D.law) (fun _ => β) x₀ =
      A.expRevenue (fun _ => D.law) (fun _ => β) + D.F r ^ Fintype.card ι * x₀ := by
  have := D.isProbabilityMeasure_law
  have hm : MeasurableSet {y : ι → ℝ | ∀ j, y j < r} := by
    have : {y : ι → ℝ | ∀ j, y j < r} = ⋂ j, (fun y : ι → ℝ => y j) ⁻¹' Set.Iio r := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Iio
  have h1 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (1 - ∑ i, winProb A.reserve (fun j => β (y j)) i) * x₀ =
        {y : ι → ℝ | ∀ j, y j < r}.indicator (fun _ => x₀) y := by
    filter_upwards [ae_values_mem D] with y hy
    by_cases h : ∀ j, y j < r
    · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, y j < r} from h)]
      have h2 : ∀ j, β (y j) < A.reserve := fun j =>
        not_le.1 fun h' => absurd ((hβ _ (hy j)).1 h') (not_le.2 (h j))
      simp only [winProb_eq_zero_of_forall_lt h2, Finset.sum_const_zero, sub_zero, one_mul]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, y j < r} from h)]
      push Not at h
      obtain ⟨j, hj⟩ := h
      rw [sum_winProb ⟨j, (hβ _ (hy j)).2 hj⟩, sub_self, zero_mul]
  have h2 : Integrable ({y : ι → ℝ | ∀ j, y j < r}.indicator fun _ => x₀)
      (Measure.pi fun _ : ι => D.law) := (integrable_const x₀).indicator hm
  unfold Format.sellerPayoff Format.expRevenue
  rw [integral_add hint (h2.congr (h1.mono fun _ h => h.symm)), integral_congr_ae h1,
    integral_indicator hm, setIntegral_const, prob_all_lt, smul_eq_mul]

/-- **p. 22** (Krishna): in the equilibria of the first-price and of the second-price auction with
reserve price `r ≥ 0`, the seller's expected payoff is `Π₀ = N E[m^A(X, r)] + F(r)^N x₀`. -/
theorem sellerPayoff_reserve [Nontrivial ι] {D : ValueDist}
    (hD : HasFiniteRevenue D (Fintype.card ι)) (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).sellerPayoff (fun _ => D.law) (fun _ => reserveBid D (Fintype.card ι) r) x₀ =
        sellerProfit D (Fintype.card ι) x₀ r ∧
      (secondPrice ι r).sellerPayoff (fun _ => D.law) (fun _ y => y) x₀ =
        sellerProfit D (Fintype.card ι) x₀ r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨h1, h2⟩ := lintegral_revenue_reserve (ι := ι) D hr
  obtain ⟨h3, h4⟩ := proposition_2_3_reserve (ι := ι) D hr
  have hfin : (Fintype.card ι : ENNReal) * exAntePaymentENN D (Fintype.card ι) r ≠ ⊤ := by
    rw [exAntePaymentENN_eq_ofReal hN hD hr]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  constructor
  · rw [sellerPayoff_eq (r := r) (fun x hx => ?_) (integrable_revenue_of_lintegral
      (firstPrice_isMeasurable r) (aemeasurable_of_monotoneOn
        (reserveBid_strictMonoOn D hN hr).monotoneOn) (fun y => ?_) (h1 ▸ hfin)) x₀, h3, h4 hD]
    · rfl
    · change r ≤ _ ↔ _
      rcases le_or_gt r x with h | h
      · exact ⟨fun _ => h, fun _ => (reserveBid_mem D hN hr h).1⟩
      · rw [reserveBid_of_le D _ h.le]
    · rw [firstPrice_revenueAt_reserve]
      split_ifs with h
      · exact hr.trans h
      · exact le_rfl
  · rw [sellerPayoff_eq (r := r) (β := fun y => y) (fun x hx => Iff.rfl)
      (integrable_revenue_of_lintegral (β := fun y => y) (secondPrice_isMeasurable r)
        aemeasurable_id (fun y => ?_) (h2 ▸ hfin)) x₀, h4 hD]
    · rfl
    · rw [secondPrice_revenueAt_reserve]
      split_ifs
      · exact hr.trans (le_max_left _ _)
      · exact le_rfl

/-! ### The derivative -/

theorem exAntePayment_eq_sub {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) {r : ℝ}
    (hr : 0 ≤ r) :
    exAntePayment D N r = r * (1 - D.F r) * D.F r ^ (N - 1) +
      (exAntePayment D N 0 - ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hD.integrableOn hr]
  simp only [exAntePayment, zero_mul, zero_add]
  ring

theorem exAntePayment_continuousOn {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) :
    ContinuousOn (exAntePayment D N) (Set.Ici 0) := by
  have h1 : Continuous fun r => ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y :=
    intervalIntegral.continuous_primitive (fun a b => hD.intervalIntegrable) 0
  have h2 : Continuous fun r => r * (1 - D.F r) * D.F r ^ (N - 1) :=
    (continuous_id.mul (continuous_const.sub D.F_continuous)).mul (D.F_continuous.pow _)
  exact (h2.add (continuous_const.sub h1)).continuousOn.congr fun r hr =>
    exAntePayment_eq_sub hD hr

theorem sellerProfit_continuousOn {D : ValueDist} {N : ℕ} (hD : HasFiniteRevenue D N) (x₀ : ℝ) :
    ContinuousOn (sellerProfit D N x₀) (Set.Ici 0) :=
  (continuousOn_const.mul (exAntePayment_continuousOn hD)).add
    ((D.F_continuous.pow _).mul continuous_const).continuousOn

/-- **(2.11)** (Krishna, p. 22): at `0 < r < ω` the derivative of the seller's payoff is
`N [1 - F(r) - r f(r)] G(r) + N G(r) f(r) x₀ = N [1 - (r - x₀) λ(r)] (1 - F(r)) G(r)`, where
`λ = f/(1 - F)` is the hazard rate. -/
theorem equation_2_11 {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) (x₀ : ℝ)
    {r : ℝ} (hr : r ∈ openSupport D.ω) :
    HasDerivAt (sellerProfit D N x₀)
        (N * (1 - D.F r - r * D.f r) * D.F r ^ (N - 1) + N * D.F r ^ (N - 1) * D.f r * x₀) r ∧
      N * (1 - D.F r - r * D.f r) * D.F r ^ (N - 1) + N * D.F r ^ (N - 1) * D.f r * x₀ =
        N * (1 - (r - x₀) * D.hazardRate r) * (1 - D.F r) * D.F r ^ (N - 1) := by
  constructor
  · have hc : ContinuousAt (fun y => y * (1 - D.F y) * highestPDF D (N - 1) y) r := by
      have hf : ContinuousAt D.f r := D.f_continuousOn.continuousAt
        ((isOpen_openSupport D.ω).mem_nhds hr)
      have hF := D.F_continuous.continuousAt (x := r)
      exact (continuousAt_id.mul (continuousAt_const.sub hF)).mul
        ((continuousAt_const.mul (hF.pow _)).mul hf)
    have h1 := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable (a := 0) (b := r))
      (hD.aestronglyMeasurable.stronglyMeasurableAtFilter) hc
    have h2 := ((hasDerivAt_id r).mul ((D.hasDerivAt_F hr).const_sub 1)).mul
      (hasDerivAt_F_pow D (N - 1) hr)
    have h3 := ((h2.add (h1.const_sub (exAntePayment D N 0))).const_mul (N : ℝ)).add
      ((hasDerivAt_F_pow D N hr).mul_const x₀)
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [(isOpen_openSupport D.ω).mem_nhds hr] with y hy
      rw [sellerProfit, exAntePayment_eq_sub hD hy.1.le]
      rfl
    · simp only [highestPDF, id_eq, Pi.mul_apply]
      ring
  · have h := D.one_sub_F_pos hr.2
    rw [hazardRate]
    field_simp
    ring

/-- **p. 23** (Krishna): "a marginal change in the reserve price affects revenues in the same way as
if there were a single bidder". The derivative (2.11) is `N G(r)` times the derivative of
`r (1 - F(r)) + F(r) x₀`, the seller's payoff from offering the object to a single bidder at the
price `r`. -/
theorem claim_2_o (D : ValueDist) (N : ℕ) (x₀ : ℝ) {r : ℝ} (hr : r ∈ openSupport D.ω) :
    HasDerivAt (fun r => r * (1 - D.F r) + D.F r * x₀)
        ((1 - (r - x₀) * D.hazardRate r) * (1 - D.F r)) r ∧
      N * (1 - (r - x₀) * D.hazardRate r) * (1 - D.F r) * D.F r ^ (N - 1) =
        N * D.F r ^ (N - 1) * ((1 - (r - x₀) * D.hazardRate r) * (1 - D.F r)) := by
  refine ⟨?_, by ring⟩
  have h1 := ((hasDerivAt_id r).mul ((D.hasDerivAt_F hr).const_sub 1)).add
    ((D.hasDerivAt_F hr).mul_const x₀)
  refine h1.congr_deriv ?_
  have h := D.one_sub_F_pos hr.2
  rw [hazardRate, id_eq]
  field_simp
  ring

/-- The sign of the derivative (2.11) is that of `1 - (r - x₀) λ(r)`. -/
theorem deriv_sellerProfit {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    (x₀ : ℝ) {r : ℝ} (hr : r ∈ openSupport D.ω) :
    (0 < deriv (sellerProfit D N x₀) r ↔ (r - x₀) * D.hazardRate r < 1) ∧
      (deriv (sellerProfit D N x₀) r < 0 ↔ 1 < (r - x₀) * D.hazardRate r) ∧
      (deriv (sellerProfit D N x₀) r = 0 ↔ (r - x₀) * D.hazardRate r = 1) := by
  obtain ⟨h1, h2⟩ := equation_2_11 hN hD x₀ hr
  have hc : 0 < N * (1 - D.F r) * D.F r ^ (N - 1) := by
    have h3 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact mul_pos (mul_pos h3 (D.one_sub_F_pos hr.2)) (pow_pos (D.F_pos hr.1) _)
  have h4 : deriv (sellerProfit D N x₀) r =
      N * (1 - D.F r) * D.F r ^ (N - 1) * (1 - (r - x₀) * D.hazardRate r) := by
    rw [h1.deriv, h2]; ring
  rw [h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hc, sub_pos]
  · exact ⟨fun h => by
      have := neg_of_mul_neg_right h hc.le
      linarith, fun h => mul_neg_of_pos_of_neg hc (by linarith)⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]

/-! ### The exclusion principle -/

/-- **p. 22** (Krishna): the seller would not set a reserve price below his value `x₀`: his payoff
is strictly increasing in the reserve price on `[0, x₀]`. -/
theorem claim_2_p {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ : ℝ}
    (hx : (x₀ : EReal) < D.ω) : StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
    ((sellerProfit_continuousOn hD x₀).mono fun r hr => hr.1) fun r hr => ?_
  rw [interior_Icc] at hr
  have hrS : r ∈ openSupport D.ω := ⟨hr.1, (EReal.coe_lt_coe_iff.2 hr.2).trans hx⟩
  refine (deriv_sellerProfit hN hD x₀ hrS).1.2 ?_
  have := D.hazardRate_pos hrS
  nlinarith [hr.2]

/-- **The exclusion principle** (Krishna, pp. 22-23) for `x₀ > 0`: the derivative of the seller's
payoff at `r = x₀` is positive, so some reserve price `r > x₀`, arbitrarily close to `x₀`, is better
than `x₀`. -/
theorem claim_2_q {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ : ℝ}
    (hx : x₀ ∈ openSupport D.ω) :
    0 < deriv (sellerProfit D N x₀) x₀ ∧
      ∀ᶠ r in 𝓝[>] x₀, sellerProfit D N x₀ x₀ < sellerProfit D N x₀ r := by
  have h1 : 0 < deriv (sellerProfit D N x₀) x₀ :=
    (deriv_sellerProfit hN hD x₀ hx).1.2 (by rw [sub_self, zero_mul]; exact one_pos)
  refine ⟨h1, ?_⟩
  have h2 := (equation_2_11 hN hD x₀ hx).1.differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h2
  have h3 := h2.eventually (lt_mem_nhds h1)
  have h4 : 𝓝[>] x₀ ≤ 𝓝[≠] x₀ := nhdsWithin_mono _ fun y hy => ne_of_gt hy
  filter_upwards [h4 h3, self_mem_nhdsWithin] with r hr hr'
  rw [slope_def_field] at hr
  have h5 : 0 < r - x₀ := sub_pos.2 hr'
  have := (div_pos_iff_of_pos_right h5).1 hr
  linarith

/-- The change of the seller's payoff from a reserve price if `x₀ = 0`. -/
theorem sellerProfit_zero_sub {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {r : ℝ} (hr : 0 ≤ r) :
    sellerProfit D N 0 r - sellerProfit D N 0 0 = N * (r * (1 - D.F r) * D.F r ^ (N - 1) -
        ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y) ∧
      0 ≤ ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y ∧
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y ≤
        r * D.F r ^ (N - 1) - ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := by
  refine ⟨?_, intervalIntegral.integral_nonneg hr fun y hy => revenueIntegrand_nonneg D N hy.1, ?_⟩
  · simp only [sellerProfit, mul_zero, add_zero]
    rw [exAntePayment_eq_sub hD hr]
    ring
  · have h1 := (highestDist D (N - 1) (by omega)).integral_id_mul_f hr
    simp only [highestDist_F] at h1
    rw [← h1]
    refine intervalIntegral.integral_mono_on hr hD.intervalIntegrable
      (intervalIntegrable_id_mul_highestPDF D hN 0 r) fun y hy => ?_
    change _ ≤ y * highestPDF D (N - 1) y
    refine mul_le_mul_of_nonneg_right ?_ (highestPDF_nonneg D _ y)
    exact mul_le_of_le_one_right hy.1 (by linarith [D.F_nonneg y])

/-- **p. 22** (Krishna): if `x₀ = 0` the (right) derivative of the seller's payoff at `r = 0` is
`0`. -/
theorem claim_2_r_deriv {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) :
    HasDerivWithinAt (sellerProfit D N 0) 0 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun r => N * D.F r ^ (N - 1)) (𝓝[Set.Ici 0 \ {0}] 0) (𝓝 0) := by
    have h : Continuous fun r => (N : ℝ) * D.F r ^ (N - 1) :=
      continuous_const.mul (D.F_continuous.pow _)
    have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0 \ {0}))
    rwa [D.F_zero, zero_pow (by omega), mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr.2)
  obtain ⟨h1, h2, h3⟩ := sellerProfit_zero_sub hN hD hr0.le
  have hG : 0 ≤ D.F r ^ (N - 1) := pow_nonneg (D.F_nonneg r) _
  have h4 : 0 ≤ ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) :=
    intervalIntegral.integral_nonneg hr0.le fun y _ => pow_nonneg (D.F_nonneg y) _
  have h5 : 0 ≤ r * (1 - D.F r) * D.F r ^ (N - 1) :=
    mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 (D.F_le_one r))) hG
  have h6 : r * (1 - D.F r) * D.F r ^ (N - 1) ≤ r * D.F r ^ (N - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le (by linarith [D.F_nonneg r])) hG
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [slope_def_field, sub_zero, h1, Real.norm_eq_abs, abs_div, abs_of_pos hr0,
    div_le_iff₀ hr0, abs_mul, abs_of_nonneg hN0]
  have h7 : |r * (1 - D.F r) * D.F r ^ (N - 1) -
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y| ≤ r * D.F r ^ (N - 1) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc (N : ℝ) * _ ≤ N * (r * D.F r ^ (N - 1)) := mul_le_mul_of_nonneg_left h7 hN0
    _ = _ := by ring

/-- **p. 22** (Krishna): if `x₀ = 0` and the hazard rate is bounded near `0`, the seller's payoff
has a strict local minimum at `r = 0`: it is strictly increasing in the reserve price near `0`. -/
theorem claim_2_r {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {C δ : ℝ}
    (hδ : 0 < δ) (hC : ∀ r ∈ openSupport D.ω, r < δ → D.hazardRate r ≤ C) :
    ∃ ε > 0, StrictMonoOn (sellerProfit D N 0) (Set.Icc 0 ε) := by
  obtain ⟨w, hw⟩ := openSupport_nonempty D.ω_pos
  set ε := min (min w (δ / 2)) (1 / (|C| + 1)) with hε
  have hCpos : 0 < |C| + 1 := by positivity
  have hε0 : 0 < ε := lt_min (lt_min hw.1 (by linarith)) (by positivity)
  refine ⟨ε, hε0, strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    ((sellerProfit_continuousOn hD 0).mono fun r hr => hr.1) fun r hr => ?_⟩
  rw [interior_Icc] at hr
  have h1 : r < w := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : r < δ / 2 := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : r < 1 / (|C| + 1) := hr.2.trans_le (min_le_right _ _)
  have hrS : r ∈ openSupport D.ω := ⟨hr.1, (EReal.coe_lt_coe_iff.2 h1).trans hw.2⟩
  refine (deriv_sellerProfit hN hD 0 hrS).1.2 ?_
  rw [sub_zero]
  have h4 := hC r hrS (by linarith)
  rw [lt_div_iff₀ hCpos] at h3
  have h5 : r * D.hazardRate r ≤ r * |C| :=
    mul_le_mul_of_nonneg_left (h4.trans (le_abs_self C)) hr.1.le
  nlinarith [hr.1]

/-- For every distribution there are arbitrarily small `r > 0` with `∫₀ʳ G > r F(r) G(r)`. -/
theorem exists_small_reserve (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Ioo 0 δ, r * D.F r ^ N < ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := by
  by_contra hno
  push Not at hno
  -- work on `(0, δ')`, where `F ≤ 1/2`
  obtain ⟨δ', hδ'0, hδ'δ, hδ'F⟩ : ∃ δ' > 0, δ' < δ ∧ D.F δ' ≤ 1 / 2 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), D.F x < 1 / 2 :=
      D.F_tendsto_zero.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨x, hx1, hx2⟩ := (h1.and (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨x, hx2.1, hx2.2, hx1.le⟩
  set I : ℝ → ℝ := fun r => ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) with hI
  have hcont : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hIpos : ∀ r, 0 < r → 0 < I r := fun r hr =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 r)
      (fun y hy => pow_pos (D.F_pos hy.1) _) hr
  have hId : ∀ r, HasDerivAt I (D.F r ^ (N - 1)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set p : ℝ := 1 / N with hp
  have hp0 : 0 < p := by positivity
  set c : ℝ := p / 2 with hc
  have hc0 : 0 < c := by positivity
  -- `h(r) = (I(r)/r)^{1/N}` grows at least like `c log r`
  set H : ℝ → ℝ := fun r => (I r / r) ^ p - c * Real.log r with hH
  have hAle : ∀ r ∈ Set.Ioc 0 δ', I r / r ≤ D.F r ^ N := fun r hr => by
    rw [div_le_iff₀ hr.1, mul_comm]
    exact hno r ⟨hr.1, hr.2.trans_lt hδ'δ⟩
  have hd : ∀ r ∈ Set.Ioc 0 δ', ∃ d, 0 ≤ d ∧ HasDerivAt H d r := by
    intro r hr
    have hApos : 0 < I r / r := div_pos (hIpos r hr.1) hr.1
    have h1 : HasDerivAt (fun r => I r / r) ((D.F r ^ (N - 1) * r - I r * 1) / r ^ 2) r :=
      (hId r).div (hasDerivAt_id r) hr.1.ne'
    have h2 := (h1.rpow_const (p := p) (Or.inl hApos.ne')).sub
      ((Real.hasDerivAt_log hr.1.ne').const_mul c)
    refine ⟨_, ?_, h2⟩
    -- `A' r = F^{N-1} - A ≥ F^{N-1}/2` and `A^{1/N - 1} F^{N-1} ≥ 1`
    set A := I r / r with hA
    have hF0 := D.F_pos hr.1
    have hFh : D.F r ≤ 1 / 2 := (D.F_mono hr.2).trans hδ'F
    have hAF := hAle r hr
    have hsplit : D.F r ^ N = D.F r ^ (N - 1) * D.F r := by
      rw [← pow_succ]; congr 1; omega
    have hGpos : 0 < D.F r ^ (N - 1) := pow_pos hF0 _
    have h3 : (D.F r ^ (N - 1) * r - I r * 1) / r ^ 2 = (D.F r ^ (N - 1) - A) / r := by
      have := hr.1.ne'
      rw [hA]; field_simp
    have h4 : D.F r ^ (N - 1) / 2 ≤ D.F r ^ (N - 1) - A := by nlinarith
    have h5 : (D.F r ^ (N - 1))⁻¹ ≤ A ^ (p - 1) := by
      have h6 : (D.F r ^ N) ^ (p - 1) ≤ A ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hApos hAF (by
          have : p ≤ 1 := by
            rw [hp, div_le_one hN0]; exact_mod_cast (by omega : 1 ≤ N)
          linarith)
      have h7 : (D.F r ^ N) ^ (p - 1) = (D.F r ^ (N - 1))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hF0.le, ← Real.rpow_natCast,
          ← Real.rpow_neg hF0.le]
        congr 1
        rw [hp, Nat.cast_sub (by omega), Nat.cast_one]
        field_simp
        ring
      rwa [h7] at h6
    have h8 : 1 / 2 ≤ (D.F r ^ (N - 1) - A) * A ^ (p - 1) := by
      calc (1 : ℝ) / 2 = D.F r ^ (N - 1) / 2 * (D.F r ^ (N - 1))⁻¹ := by field_simp
        _ ≤ (D.F r ^ (N - 1) - A) * A ^ (p - 1) :=
          mul_le_mul h4 h5 (inv_nonneg.2 hGpos.le) (by linarith)
    rw [h3]
    have h9 : (D.F r ^ (N - 1) - A) / r * p * A ^ (p - 1) - c * r⁻¹ =
        p / r * ((D.F r ^ (N - 1) - A) * A ^ (p - 1) - 1 / 2) := by
      rw [hc]; field_simp
    rw [h9]
    exact mul_nonneg (div_nonneg hp0.le hr.1.le) (by linarith)
  have hmono : MonotoneOn H (Set.Ioc 0 δ') := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ') (fun r hr => ?_) (fun r hr => ?_)
      fun r hr => ?_
    · obtain ⟨d, -, h⟩ := hd r hr
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, -, h⟩ := hd r (interior_subset hr)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h0, h⟩ := hd r (interior_subset hr)
      rwa [h.deriv]
  -- but `-c log r` is unbounded near `0`
  have hlim : Tendsto (fun r => -(c * Real.log r)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc0)
  obtain ⟨r, hr1, hr2⟩ :=
    ((hlim.eventually_gt_atTop (H δ')).and (Ioo_mem_nhdsGT hδ'0)).exists
  have h1 := hmono ⟨hr2.1, hr2.2.le⟩ ⟨hδ'0, le_rfl⟩ hr2.2.le
  have h2 : 0 ≤ (I r / r) ^ p := Real.rpow_nonneg (div_pos (hIpos r hr2.1) hr2.1).le _
  simp only [hH] at h1 hr1
  linarith

/-- **The exclusion principle** (Krishna, pp. 22-23) for `x₀ = 0`: some arbitrarily small reserve
price `r > 0` is better than none. The hazard rate need not be bounded near `0`. -/
theorem claim_2_s {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {δ : ℝ}
    (hδ : 0 < δ) : ∃ r ∈ Set.Ioo 0 δ, sellerProfit D N 0 0 < sellerProfit D N 0 r := by
  obtain ⟨r, hr, h⟩ := exists_small_reserve D hN hδ
  obtain ⟨h1, -, h3⟩ := sellerProfit_zero_sub hN hD hr.1.le
  refine ⟨r, hr, ?_⟩
  have hsplit : D.F r ^ N = D.F r * D.F r ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4 : 0 < r * (1 - D.F r) * D.F r ^ (N - 1) -
      ∫ y in (0 : ℝ)..r, y * (1 - D.F y) * highestPDF D (N - 1) y := by
    rw [hsplit] at h
    nlinarith
  have := mul_pos hN0 h4
  linarith

/-! ### Optimal reserve prices -/

/-- `r` is an optimal reserve price: it maximizes the seller's payoff over all `r ≥ 0`. -/
def IsOptimalReserve (D : ValueDist) (N : ℕ) (x₀ r : ℝ) : Prop :=
  0 ≤ r ∧ IsMaxOn (sellerProfit D N x₀) (Set.Ici 0) r

/-- With a reserve price of `ω` or more the object is almost surely not sold. -/
theorem sellerProfit_of_ge (D : ValueDist) (N : ℕ) (x₀ : ℝ) {r : ℝ} (hr : D.ω ≤ r) :
    sellerProfit D N x₀ r = x₀ := by
  have h1 : ∫ y in Set.Ioi r, y * (1 - D.F y) * highestPDF D (N - 1) y = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans
        (integral_zero ℝ ℝ)
    have hy' : D.ω ≤ y := hr.trans (EReal.coe_le_coe_iff.2 (le_of_lt hy))
    simp [D.F_eq_one hy']
  rw [sellerProfit, exAntePayment, h1, D.F_eq_one hr]
  simp

/-- If the object is sold it is sold at a price of at least `r`: `Π₀(r) ≥ r + F(r)^N (x₀ - r)`. -/
theorem sellerProfit_ge {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) (x₀ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : r * (1 - D.F r ^ N) + D.F r ^ N * x₀ ≤ sellerProfit D N x₀ r := by
  have := D.isProbabilityMeasure_law
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : IntegrableOn (thresholdPayment D N r) (Set.Ici r) D.law := by
    refine ⟨(measurable_thresholdPayment D hN r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      (mul_nonneg hr (pow_nonneg (D.F_nonneg y) _)).trans (threshold_le_payment D hN hr hy))]
    change exAntePaymentENN D N r < ⊤
    rw [exAntePaymentENN_eq_ofReal hN hD hr]
    exact ENNReal.ofReal_lt_top
  have hG : IntegrableOn (fun y => r * D.F y ^ (N - 1)) (Set.Ici r) D.law := by
    refine (Integrable.of_bound ((continuous_const.mul
      (D.F_continuous.pow _)).aestronglyMeasurable) |r| (Eventually.of_forall fun y => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg y) _)]
    exact mul_le_of_le_one_right (abs_nonneg r) (pow_le_one₀ (D.F_nonneg y) (D.F_le_one y))
  have h1 := setIntegral_mono_on hG hT measurableSet_Ici
    fun y hy => threshold_le_payment D hN hr hy
  rw [integral_thresholdPayment hN hD hr, integral_const_mul] at h1
  have h2 : N * ∫ y in Set.Ici r, D.F y ^ (N - 1) ∂D.law = 1 - D.F r ^ N := by
    have h3 := (highestDist D N (by omega)).law_real_Ici r
    rw [law_real_apply _ measurableSet_Ici, highestDist_F] at h3
    rw [← h3, D.setIntegral_law _ measurableSet_Ici, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (N : ℝ) * (D.F y ^ (N - 1) * D.f y) = N * D.F y ^ (N - 1) * D.f y
    ring
  have h4 := mul_le_mul_of_nonneg_left h1 hN0.le
  have h5 : (N : ℝ) * (r * ∫ y in Set.Ici r, D.F y ^ (N - 1) ∂D.law) = r * (1 - D.F r ^ N) := by
    rw [← h2]; ring
  rw [sellerProfit]
  linarith

/-- Some reserve price in `(x₀, ω)` yields the seller more than keeping the object. -/
theorem exists_sellerProfit_gt {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    {x₀ : ℝ} (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) :
    ∃ r ∈ openSupport D.ω, x₀ < r ∧ x₀ < sellerProfit D N x₀ r := by
  obtain ⟨r, hr1, hr2⟩ := exists_real_between hx
  have hrS : r ∈ openSupport D.ω := ⟨h0.trans_lt hr1, hr2⟩
  refine ⟨r, hrS, hr1, lt_of_lt_of_le ?_ (sellerProfit_ge hN hD x₀ hrS.1.le)⟩
  have h1 : D.F r ^ N < 1 := pow_lt_one₀ (D.F_nonneg r) (D.F_lt_one hr2) (by omega)
  nlinarith

/-- **(2.12)** (Krishna, p. 23), necessity, and the exclusion principle in full: an optimal reserve
price `r*` satisfies `x₀ < r* < ω` and `(r* - x₀) λ(r*) = 1`, or equivalently
`r* - 1/λ(r*) = x₀`. -/
theorem equation_2_12 {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N) {x₀ r : ℝ}
    (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) (hr : IsOptimalReserve D N x₀ r) :
    x₀ < r ∧ (r : EReal) < D.ω ∧ (r - x₀) * D.hazardRate r = 1 ∧ r - 1 / D.hazardRate r = x₀ := by
  obtain ⟨hr0, hmax⟩ := hr
  have hrω : (r : EReal) < D.ω := by
    by_contra h
    obtain ⟨s, hs, -, h1⟩ := exists_sellerProfit_gt hN hD h0 hx
    have h2 : sellerProfit D N x₀ s ≤ sellerProfit D N x₀ r := hmax hs.1.le
    rw [sellerProfit_of_ge D N x₀ (not_lt.1 h)] at h2
    linarith
  have hrx : x₀ < r := by
    by_contra h
    push Not at h
    have h1 : sellerProfit D N x₀ r ≤ sellerProfit D N x₀ x₀ :=
      (claim_2_p hN hD hx).monotoneOn ⟨hr0, h⟩ ⟨h0, le_rfl⟩ h
    have h2 : ∃ s, 0 ≤ s ∧ sellerProfit D N x₀ x₀ < sellerProfit D N x₀ s := by
      rcases h0.eq_or_lt with h3 | h3
      · subst h3
        obtain ⟨s, hs, h4⟩ := claim_2_s hN hD one_pos
        exact ⟨s, hs.1.le, h4⟩
      · obtain ⟨s, h4, h5⟩ := ((claim_2_q hN hD ⟨h3, hx⟩).2.and self_mem_nhdsWithin).exists
        exact ⟨s, h0.trans (le_of_lt h5), h4⟩
    obtain ⟨s, hs, h3⟩ := h2
    have h4 : sellerProfit D N x₀ s ≤ sellerProfit D N x₀ r := hmax hs
    linarith
  have hrS : r ∈ openSupport D.ω := ⟨h0.trans_lt hrx, hrω⟩
  have hloc : IsLocalMax (sellerProfit D N x₀) r := hmax.isLocalMax (Ici_mem_nhds hrS.1)
  have h1 := (deriv_sellerProfit hN hD x₀ hrS).2.2.1 hloc.deriv_eq_zero
  refine ⟨hrx, hrω, h1, ?_⟩
  have h2 := D.hazardRate_pos hrS
  rw [← h1]
  field_simp
  linarith

/-- **(2.12)** (Krishna, p. 23), sufficiency. If the hazard rate is nondecreasing, a reserve price
`r* ∈ (0, ω)` with `(r* - x₀) λ(r*) = 1` maximizes the seller's payoff over all reserve prices, and
it is the only optimal one: the payoff is strictly increasing on `[0, r*]` and strictly decreasing
between `r*` and `ω`. -/
theorem equation_2_12_sufficient {D : ValueDist} {N : ℕ} (hN : 2 ≤ N) (hD : HasFiniteRevenue D N)
    (hinc : MonotoneOn D.hazardRate (openSupport D.ω)) {x₀ r : ℝ} (hr : r ∈ openSupport D.ω)
    (hfoc : (r - x₀) * D.hazardRate r = 1) :
    IsOptimalReserve D N x₀ r ∧ (∀ s, IsOptimalReserve D N x₀ s → s = r) ∧
      StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 r) ∧
      StrictAntiOn (sellerProfit D N x₀) (Set.Ici r ∩ closedSupport D.ω) := by
  have hlam := D.hazardRate_pos hr
  have hrx : x₀ < r := by
    by_contra h
    push Not at h
    nlinarith
  have hup : StrictMonoOn (sellerProfit D N x₀) (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((sellerProfit_continuousOn hD x₀).mono fun s hs => hs.1) fun s hs => ?_
    rw [interior_Icc] at hs
    have hsS : s ∈ openSupport D.ω := ⟨hs.1, (EReal.coe_lt_coe_iff.2 hs.2).trans hr.2⟩
    refine (deriv_sellerProfit hN hD x₀ hsS).1.2 ?_
    have h1 := D.hazardRate_pos hsS
    have h2 := hinc hsS hr hs.2.le
    rcases le_or_gt s x₀ with h | h
    · nlinarith
    · nlinarith [hs.2]
  have hdown : StrictAntiOn (sellerProfit D N x₀) (Set.Ici r ∩ closedSupport D.ω) := by
    refine strictAntiOn_of_deriv_neg ((convex_Ici r).inter (closedSupport_convex _))
      ((sellerProfit_continuousOn hD x₀).mono fun s hs => hs.2.1) fun s hs => ?_
    rw [interior_inter, interior_Ici] at hs
    have hsS : s ∈ openSupport D.ω := by
      refine ⟨hr.1.trans hs.1, ?_⟩
      obtain ⟨u, hu1, hu2⟩ := ((mem_nhdsWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.1 hs.2) : closedSupport D.ω ∈ 𝓝[>] s) |>
          fun h => (Filter.inter_mem h self_mem_nhdsWithin : _ ∈ 𝓝[>] s) |>
            Filter.nonempty_of_mem)
      exact (EReal.coe_lt_coe_iff.2 hu2).trans_le hu1.2
    refine (deriv_sellerProfit hN hD x₀ hsS).2.1.2 ?_
    have h2 := hinc hr hsS (le_of_lt hs.1)
    have h3 : r < s := hs.1
    nlinarith
  -- strict comparison with every other reserve price
  have hstrict : ∀ s, 0 ≤ s → s ≠ r → sellerProfit D N x₀ s < sellerProfit D N x₀ r := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hup ⟨hs, h.le⟩ ⟨hr.1.le, le_rfl⟩ h
    · have hrm : r ∈ Set.Ici r ∩ closedSupport D.ω :=
        ⟨Set.mem_Ici.2 le_rfl, openSupport_subset_closedSupport _ hr⟩
      rcases le_or_gt (s : EReal) D.ω with h' | h'
      · exact hdown hrm ⟨le_of_lt h, hs, h'⟩ h
      · -- `s > ω`: compare with `ω`
        have hωtop : D.ω ≠ ⊤ := ne_top_of_lt h'
        have hωbot : D.ω ≠ ⊥ := ne_bot_of_gt D.ω_pos
        obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := ⟨D.ω.toReal, (EReal.coe_toReal hωtop hωbot).symm⟩
        have hrw : r < w := by have := hr.2; rw [hw] at this; exact_mod_cast this
        have h1 := hdown hrm ⟨le_of_lt hrw, hr.1.le.trans hrw.le, hw.ge⟩ hrw
        rw [sellerProfit_of_ge D N x₀ hw.le] at h1
        rwa [sellerProfit_of_ge D N x₀ h'.le]
  refine ⟨⟨hr.1.le, fun s hs => ?_⟩, fun s hs => ?_, hup, hdown⟩
  · by_cases h : s = r
    · subst h; exact le_refl (sellerProfit D N x₀ s)
    · exact (hstrict s hs h).le
  · by_contra h
    have h1 : sellerProfit D N x₀ r ≤ sellerProfit D N x₀ s := hs.2 hr.1.le
    exact absurd (hstrict s hs.1 h) (not_lt.2 h1)

/-- **p. 23** (Krishna): if the hazard rate is nondecreasing, the optimal reserve price does not
depend on the number of bidders. -/
theorem claim_2_t {D : ValueDist} {N N' : ℕ} (hN : 2 ≤ N) (hN' : 2 ≤ N')
    (hD : HasFiniteRevenue D N) (hD' : HasFiniteRevenue D N')
    (hinc : MonotoneOn D.hazardRate (openSupport D.ω)) {x₀ r : ℝ} (h0 : 0 ≤ x₀)
    (hx : (x₀ : EReal) < D.ω) : IsOptimalReserve D N x₀ r ↔ IsOptimalReserve D N' x₀ r := by
  have key : ∀ {M M' : ℕ}, 2 ≤ M → 2 ≤ M' → HasFiniteRevenue D M → HasFiniteRevenue D M' →
      IsOptimalReserve D M x₀ r → IsOptimalReserve D M' x₀ r := by
    intro M M' hM hM' h1 h2 h
    obtain ⟨h3, h4, h5, -⟩ := equation_2_12 hM h1 h0 hx h
    exact (equation_2_12_sufficient hM' h2 hinc ⟨h0.trans_lt h3, h4⟩ h5).1
  exact ⟨key hN hN' hD hD', key hN' hN hD' hD⟩

/-- As the reserve price grows, the seller's payoff tends to `x₀` if the mean is finite. -/
theorem sellerProfit_tendsto {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (x₀ : ℝ) : Tendsto (sellerProfit D N x₀) atTop (𝓝 x₀) := by
  have := D.isProbabilityMeasure_law
  have hR := hasFiniteRevenue_of_mean hD hN
  have tail : ∀ {μ : Measure ℝ} {h : ℝ → ℝ}, Integrable h μ →
      Tendsto (fun r : ℝ => ∫ y in Set.Ioi r, h y ∂μ) atTop (𝓝 0) := by
    intro μ h hh
    have h1 : Tendsto (fun r : ℝ => ∫ y in Set.Iic r, h y ∂μ) atTop (𝓝 (∫ y, h y ∂μ)) :=
      (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated hh
    have h2 : (fun r : ℝ => ∫ y in Set.Ioi r, h y ∂μ) =
        fun r => (∫ y, h y ∂μ) - ∫ y in Set.Iic r, h y ∂μ := by
      funext r
      rw [← integral_add_compl measurableSet_Iic hh, Set.compl_Iic]
      ring
    rw [h2]
    simpa using h1.const_sub (∫ y, h y ∂μ)
  have h1 : Tendsto (fun r => r * (1 - D.F r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tail hD) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r hr
      exact mul_nonneg hr (sub_nonneg.2 (D.F_le_one r))
    · refine Eventually.of_forall fun r => ?_
      have h2 : ∫ _ in Set.Ioi r, r ∂D.law ≤ ∫ t in Set.Ioi r, t ∂D.law :=
        setIntegral_mono_on (integrable_const r).integrableOn hD.integrableOn
          measurableSet_Ioi fun t ht => le_of_lt ht
      rwa [setIntegral_const, law_real_Ioi, smul_eq_mul, mul_comm] at h2
  have hF := D.F_tendsto_atTop
  have h3 := (((h1.mul (hF.pow (N - 1))).add (tail (μ := volume) hR)).const_mul (N : ℝ)).add
    ((hF.pow N).mul_const x₀)
  have h4 : (N : ℝ) * (0 * 1 ^ (N - 1) + 0) + 1 ^ N * x₀ = x₀ := by simp
  rw [h4] at h3
  exact h3

/-- An optimal reserve price exists if the values have a finite mean, as assumed in §2.1. -/
theorem exists_optimal_reserve {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) {x₀ : ℝ} (h0 : 0 ≤ x₀) (hx : (x₀ : EReal) < D.ω) :
    ∃ r, IsOptimalReserve D N x₀ r := by
  have hR := hasFiniteRevenue_of_mean hD hN
  obtain ⟨s, hs, -, h1⟩ := exists_sellerProfit_gt hN hR h0 hx
  obtain ⟨R, hR1⟩ := eventually_atTop.1
    ((sellerProfit_tendsto hD hN x₀).eventually (gt_mem_nhds h1))
  have hsR : s < R := by
    by_contra h
    exact lt_irrefl _ (hR1 s (not_lt.1 h))
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (hs.1.le.trans hsR.le))
    ((sellerProfit_continuousOn hR x₀).mono fun t ht => ht.1)
  refine ⟨r, hr.1, fun t ht => ?_⟩
  rcases le_or_gt t R with h | h
  · exact hmax ⟨ht, h⟩
  · exact (hR1 t h.le).le.trans (hmax ⟨hs.1.le, hsR.le⟩)

/-- The distribution function `F(x) = 1 - 1/(1 + x)` on `[0, ∞)`, which has an infinite mean. -/
theorem heavyTail_exists : ∃ D : ValueDist, D.ω = ⊤ ∧
    (∀ x : ℝ, 0 < x → D.F x = 1 - 1 / (1 + x)) ∧ ∀ x : ℝ, 0 < x → D.f x = 1 / (1 + x) ^ 2 := by
  have hd : ∀ x ∈ openSupport ⊤, HasDerivAt (fun x : ℝ => 1 - 1 / (1 + x)) (1 / (1 + x) ^ 2) x := by
    intro x hx
    have h0 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1 := ((hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).const_add 1) h0).const_sub 1
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hlim0 : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => 1 - 1 / (1 + x)) 0 :=
      continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) (upperEnd ⊤) (𝓝 1) := by
    rw [upperEnd_top]
    have h : Tendsto (fun x : ℝ => 1 / (1 + x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using h.const_sub 1
  have hpos : ∀ x ∈ openSupport ⊤, 0 < 1 / (1 + x) ^ 2 := fun x hx => by
    have := hx.1; positivity
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 + x) ^ 2) (openSupport ⊤) :=
    continuousOn_const.div (by fun_prop) fun x hx => by
      have := hx.1; positivity
  refine ⟨ofCDF ⊤ (by simp) _ _ hd hpos hcont hlim0 hlim1, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · exact ofCDF_F hd hpos hcont hlim0 hlim1 ⟨hx, EReal.coe_lt_top x⟩
  · exact ofCDF_f hd hpos hcont hlim0 hlim1 ⟨hx, EReal.coe_lt_top x⟩

/-- With an infinite mean there may be no optimal reserve price, even though the expected revenue is
finite: with two bidders, `F(x) = 1 - 1/(1 + x)` and `x₀ = 0`, the seller's payoff is strictly
increasing in the reserve price on `[0, ∞)`. -/
theorem optimal_reserve_needs_mean : ∃ D : ValueDist, HasFiniteRevenue D 2 ∧
    StrictMonoOn (sellerProfit D 2 0) (Set.Ici 0) ∧ ¬ ∃ r, IsOptimalReserve D 2 0 r := by
  obtain ⟨D, hω, hF, hf⟩ := heavyTail_exists
  have hR : HasFiniteRevenue D 2 := by
    refine D.f_int.mono' (((measurable_id.mul (measurable_const.sub
      D.F_continuous.measurable)).mul (measurable_highestPDF D _)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have h1 : highestPDF D (2 - 1) y = D.f y := by simp [highestPDF]
    change ‖y * (1 - D.F y) * highestPDF D (2 - 1) y‖ ≤ D.f y
    rw [h1, norm_mul, Real.norm_eq_abs (D.f y), abs_of_nonneg (D.f_nonneg y)]
    rcases lt_trichotomy y 0 with h | h | h
    · rw [D.f_zero y (Or.inl h), mul_zero]
    · rw [h, zero_mul, norm_zero, zero_mul]; exact D.f_nonneg 0
    · refine mul_le_of_le_one_left (D.f_nonneg y) ?_
      have h2 : y * (1 - D.F y) = y / (1 + y) := by rw [hF y h]; ring
      rw [h2, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
  have hmono : StrictMonoOn (sellerProfit D 2 0) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (sellerProfit_continuousOn hR 0)
      fun r hr => ?_
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    have hrS : r ∈ openSupport D.ω := ⟨hr0, by rw [hω]; exact EReal.coe_lt_top r⟩
    refine (deriv_sellerProfit le_rfl hR 0 hrS).1.2 ?_
    have h1 : (r - 0) * D.hazardRate r = r / (1 + r) := by
      rw [hazardRate, hF r hr0, hf r hr0]
      field_simp
      ring
    rw [h1, div_lt_one (by linarith)]
    linarith
  refine ⟨D, hR, hmono, ?_⟩
  rintro ⟨r, hr0, hmax⟩
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  have h1 : sellerProfit D 2 0 (r + 1) ≤ sellerProfit D 2 0 r := hmax hr1
  exact absurd (hmono hr0 hr1 (by linarith : r < r + 1)) (not_lt.2 h1)

/-! ### The gain and the loss from a small reserve price -/

/-- **p. 23** (Krishna): the effect of a reserve price `r > 0` on the revenue of the second-price
auction at given values. If the highest value is below `r` the revenue `Y₂` is lost. If `Y₂ < r ≤
Y₁` the object is sold at `r` instead of `Y₂`. In all other cases there is no effect. -/
theorem claim_2_u [Nontrivial ι] {r : ℝ} {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) :
    (orderStat 1 y < r → (secondPrice ι r).revenueAt y - (secondPrice ι 0).revenueAt y =
        -orderStat 2 y ∧ orderStat 2 y ≤ r) ∧
      (orderStat 2 y < r → r ≤ orderStat 1 y → (secondPrice ι r).revenueAt y -
        (secondPrice ι 0).revenueAt y = r - orderStat 2 y) ∧
      (r ≤ orderStat 2 y → (secondPrice ι r).revenueAt y = (secondPrice ι 0).revenueAt y) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h12 : orderStat 2 y ≤ orderStat 1 y := orderStat_anti le_rfl (by norm_num) hN y
  rw [secondPrice_revenueAt y hy, secondPrice_revenueAt_reserve]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · simp only [not_le.2 h, ↓reduceIte, zero_sub, true_and]
    exact h12.trans h.le
  · simp only [h', ↓reduceIte, max_eq_left h.le]
  · simp only [h.trans h12, ↓reduceIte, max_eq_right h]

omit [DecidableEq ι] in
/-- **p. 23** (Krishna): with two bidders the highest value is below `r` with probability `F(r)²`,
and only the second-highest is below `r` with probability `2 F(r) (1 - F(r))`. -/
theorem claim_2_u_prob (h2 : Fintype.card ι = 2) (D : ValueDist) (r : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {y | orderStat 1 y ≤ r} = D.F r ^ 2 ∧
      (Measure.pi fun _ : ι => D.law).real {y | orderStat 2 y ≤ r ∧ r < orderStat 1 y} =
        2 * D.F r * (1 - D.F r) := by
  have := D.isProbabilityMeasure_law
  have h1 : (Measure.pi fun _ : ι => D.law).real {y | orderStat 1 y ≤ r} = D.F r ^ 2 := by
    rw [← orderStatCDF_eq D.law h2, equation_C_1 D (by norm_num)]
  have h3 : (Measure.pi fun _ : ι => D.law).real {y | orderStat 2 y ≤ r} =
      D.F r ^ 2 + 2 * D.F r * (1 - D.F r) := by
    rw [← orderStatCDF_eq D.law h2, (equation_C_2 D le_rfl r).1]
    norm_num
  refine ⟨h1, ?_⟩
  have hsub : {y : ι → ℝ | orderStat 1 y ≤ r} ⊆ {y | orderStat 2 y ≤ r} := fun y hy =>
    (orderStat_anti le_rfl (by norm_num) h2.ge y).trans hy
  have hset : {y : ι → ℝ | orderStat 2 y ≤ r ∧ r < orderStat 1 y} =
      {y | orderStat 2 y ≤ r} \ {y | orderStat 1 y ≤ r} := by
    ext y; simp
  rw [hset, measureReal_sdiff hsub (measurable_orderStat 1 measurableSet_Iic), h1, h3]
  ring

/-! ### Figure 2.5 -/

theorem uniformDist_hazardRate {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (uniformDist 1 one_pos).hazardRate r = 1 / (1 - r) := by
  rw [hazardRate, uniformDist_f one_pos hr, uniformDist_F one_pos ⟨hr.1.le, hr.2.le⟩]
  norm_num

theorem uniformDist_openSupport : openSupport (uniformDist 1 one_pos).ω = Set.Ioo 0 1 :=
  openSupport_coe 1

theorem uniformDist_hasFiniteRevenue {N : ℕ} (hN : 2 ≤ N) :
    HasFiniteRevenue (uniformDist 1 one_pos) N :=
  hasFiniteRevenue_of_mean (integrable_id_of_finite _ (EReal.coe_lt_top 1)) hN

/-- **p. 23** (Krishna): with uniform values on `[0, 1]` and `x₀ = 0` the optimal reserve price is
`1/2`, for every number of bidders `N ≥ 2`, and it is the only one. -/
theorem uniform_optimal_reserve {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    IsOptimalReserve (uniformDist 1 one_pos) N 0 r ↔ r = 1 / 2 := by
  have hinc : MonotoneOn (uniformDist 1 one_pos).hazardRate
      (openSupport (uniformDist 1 one_pos).ω) := by
    rw [uniformDist_openSupport]
    intro a ha b hb hab
    rw [uniformDist_hazardRate ha, uniformDist_hazardRate hb]
    exact one_div_le_one_div_of_le (by linarith [hb.2]) (by linarith)
  have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h1, h2, -⟩ := equation_2_12_sufficient hN (uniformDist_hasFiniteRevenue hN) hinc
    (x₀ := 0) (r := 1 / 2) (by rw [uniformDist_openSupport]; exact hm)
    (by rw [uniformDist_hazardRate hm]; norm_num)
  exact ⟨h2 r, fun h => h ▸ h1⟩

/-- **Figure 2.5** (Krishna, pp. 23-24): with uniform values on `[0, 1]`, two bidders and `x₀ = 0`,
the expected revenue with the reserve price `r ∈ [0, 1]` is `1/3 + r² - (4/3) r³`. It is `1/3`
without a reserve price, `5/12` at the optimal reserve price `1/2`, and `0` at `r = 1`. -/
theorem figure_2_5 :
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      sellerProfit (uniformDist 1 one_pos) 2 0 r = 1 / 3 + r ^ 2 - 4 / 3 * r ^ 3) ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 0 = 1 / 3 ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 (1 / 2) = 5 / 12 ∧
    sellerProfit (uniformDist 1 one_pos) 2 0 1 = 0 ∧
    IsOptimalReserve (uniformDist 1 one_pos) 2 0 (1 / 2) := by
  have key : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      sellerProfit (uniformDist 1 one_pos) 2 0 r = 1 / 3 + r ^ 2 - 4 / 3 * r ^ 3 := by
    intro r hr
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
      (uniformDist_hasFiniteRevenue le_rfl).integrableOn (a := r) (b := 1) hr.2
    have h1 : ∫ y in Set.Ioi (1 : ℝ), y * (1 - (uniformDist 1 one_pos).F y) *
        highestPDF (uniformDist 1 one_pos) (2 - 1) y = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans
        (integral_zero ℝ ℝ)
      have hy' : (uniformDist 1 one_pos).ω ≤ y := EReal.coe_le_coe_iff.2 (le_of_lt hy)
      simp [ValueDist.F_eq_one _ hy']
    have h2 : ∫ y in r..1, y * (1 - (uniformDist 1 one_pos).F y) *
        highestPDF (uniformDist 1 one_pos) (2 - 1) y = ∫ y in r..1, (y - y ^ 2) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hr.2 fun y hy => ?_
      have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.trans_lt hy.1, hy.2⟩
      simp only [highestPDF, uniformDist_F one_pos ⟨hy'.1.le, hy'.2.le⟩,
        uniformDist_f one_pos hy']
      norm_num
      ring
    have h3 : ∫ y in r..1, (y - y ^ 2) = 1 / 6 - r ^ 2 / 2 + r ^ 3 / 3 := by
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        (intervalIntegral.intervalIntegrable_pow 2), integral_id, integral_pow]
      norm_num
      ring
    rw [h1, h2, h3, sub_zero] at hsplit
    rw [sellerProfit, exAntePayment, hsplit, uniformDist_F one_pos hr]
    norm_num
    ring
  refine ⟨key, ?_, ?_, ?_, (uniform_optimal_reserve le_rfl _).2 rfl⟩
  · rw [key 0 (by norm_num)]; norm_num
  · rw [key _ (by norm_num)]; norm_num
  · rw [key 1 (by norm_num)]; norm_num

/-- Figure 2.5 as a statement about the two auctions: with two bidders with uniform values and the
reserve price `1/2`, the expected revenue in both equilibria is `5/12`. -/
theorem figure_2_5_revenue (h2 : Fintype.card ι = 2) :
    (firstPrice ι (1 / 2)).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ => reserveBid (uniformDist 1 one_pos) (Fintype.card ι) (1 / 2)) = 5 / 12 ∧
      (secondPrice ι (1 / 2)).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ y => y) =
        5 / 12 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨h1, h3⟩ := proposition_2_3_reserve (ι := ι) (uniformDist 1 one_pos)
    (r := 1 / 2) (by norm_num)
  have h4 := h3 (uniformDist_hasFiniteRevenue h2.ge)
  have h5 := figure_2_5.2.2.1
  rw [sellerProfit, mul_zero, add_zero] at h5
  rw [h1, h4, h2]
  exact ⟨h5, h5⟩

/-! ### Efficiency versus revenue -/

/-- **p. 24** (Krishna): with a reserve price `0 < r` the object remains unsold with the positive
probability `F(r)^N`, in both equilibria, and neither auction is efficient. Without a reserve price
both are (`firstPrice_isEfficient`, `secondPrice_isEfficient`). -/
theorem claim_2_v [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 < r) :
    0 < D.F r ^ Fintype.card ι ∧
      (Measure.pi fun _ : ι => D.law).real {y | ∀ i, winProb r y i = 0} =
        D.F r ^ Fintype.card ι ∧
      (Measure.pi fun _ : ι => D.law).real {y | ∀ i,
        winProb r (fun j => reserveBid D (Fintype.card ι) r (y j)) i = 0} =
        D.F r ^ Fintype.card ι ∧
      ¬ (secondPrice ι r).IsEfficient (fun _ => D.law) (fun _ y => y) ∧
      ¬ (firstPrice ι r).IsEfficient (fun _ => D.law)
        fun _ => reserveBid D (Fintype.card ι) r := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hpos : 0 < D.F r ^ Fintype.card ι := pow_pos (D.F_pos hr) _
  have hiff : ∀ b : ι → ℝ, (∀ i, winProb r b i = 0) ↔ ∀ i, b i < r := by
    refine fun b => ⟨fun h i => ?_, fun h i => winProb_eq_zero_of_forall_lt h i⟩
    by_contra hi
    have := sum_winProb ⟨i, not_lt.1 hi⟩
    simp only [h, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have hbid : ∀ x, reserveBid D (Fintype.card ι) r x < r ↔ x < r := by
    intro x
    rcases lt_or_ge x r with h | h
    · rw [reserveBid_of_le D _ h.le]
    · exact ⟨fun h' => absurd (reserveBid_mem D hN hr.le h).1 (not_le.2 h'),
        fun h' => absurd h (not_le.2 h')⟩
  have hprob := prob_all_lt (ι := ι) D r
  have hne : ∀ β : ℝ → ℝ, (∀ x, β x < r ↔ x < r) →
      ¬ ∀ᵐ x ∂(Measure.pi fun _ : ι => D.law), IsEfficientAt r (fun j => β (x j)) x := by
    intro β hβ h
    have h0 : (Measure.pi fun _ : ι => D.law) {y | ∀ j, y j < r} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h)
      intro y hy h'
      obtain ⟨⟨i, hi⟩, -⟩ := h'
      exact absurd ((hβ _).2 (hy i)) (not_lt.2 hi)
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hprob
    exact hpos.ne hprob
  refine ⟨hpos, ?_, ?_, hne (fun y => y) fun _ => Iff.rfl, hne _ hbid⟩
  · simp only [hiff]; exact hprob
  · simp only [hiff, hbid]; exact hprob

omit [DecidableEq ι] in
/-- **pp. 23-24** (Krishna): with an optimal reserve price `r` some bidders with values above the
seller's value `x₀` are excluded. With the positive probability `F(r)^N - F(x₀)^N` the object
remains with the seller although a bidder values it more. -/
theorem claim_2_v_excluded [Nonempty ι] (D : ValueDist) {x₀ r : ℝ} (h0 : 0 ≤ x₀) (hr : x₀ < r)
    (hω : (r : EReal) ≤ D.ω) :
    (Measure.pi fun _ : ι => D.law).real
        {y | (∀ i, winProb r y i = 0) ∧ ∃ i, x₀ ≤ y i} =
        D.F r ^ Fintype.card ι - D.F x₀ ^ Fintype.card ι ∧
      0 < D.F r ^ Fintype.card ι - D.F x₀ ^ Fintype.card ι := by
  have := D.isProbabilityMeasure_law
  have hiff : ∀ b : ι → ℝ, (∀ i, winProb r b i = 0) ↔ ∀ i, b i < r := by
    refine fun b => ⟨fun h i => ?_, fun h i => winProb_eq_zero_of_forall_lt h i⟩
    by_contra hi
    have := sum_winProb ⟨i, not_lt.1 hi⟩
    simp only [h, Finset.sum_const_zero] at this
    exact zero_ne_one this
  constructor
  · have hset : {y : ι → ℝ | (∀ i, winProb r y i = 0) ∧ ∃ i, x₀ ≤ y i} =
        {y | ∀ i, y i < r} \ {y | ∀ i, y i < x₀} := by
      ext y
      simp [hiff]
    have hm : MeasurableSet {y : ι → ℝ | ∀ j, y j < x₀} := by
      have : {y : ι → ℝ | ∀ j, y j < x₀} = ⋂ j, (fun y : ι → ℝ => y j) ⁻¹' Set.Iio x₀ := by
        ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Iio
    have hsub : {y : ι → ℝ | ∀ i, y i < x₀} ⊆ {y | ∀ i, y i < r} :=
      fun y hy i => (hy i).trans hr
    rw [hset, measureReal_sdiff hsub hm, prob_all_lt, prob_all_lt]
  · refine sub_pos.2 (pow_lt_pow_left₀ (D.F_strictMonoOn ⟨h0, ?_⟩ ⟨h0.trans hr.le, hω⟩ hr)
      (D.F_nonneg x₀) Fintype.card_ne_zero)
    exact (EReal.coe_le_coe_iff.2 hr.le).trans hω

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Entry fees

Krishna, *Auction Theory*, §2.5 (pp. 23-24). An entry fee is an amount `e` that a bidder must pay in
order to submit a bid. In the auctions here a negative bid means that the bidder stays out. The
decision to enter and the bid are made together, so nobody observes who else has entered.

* `Format.withEntryFee`: an auction with an entry fee.
* `secondPrice_entryFee_eq`, `firstPrice_entryFee_eq`: the equilibria of the two auctions with the
  entry fee `e = r G(r)`. Exactly the bidders with values of at least `r` enter.
* `claim_2_y`: the expected payments, for every value, and the expected revenue are the same as
  with the reserve price `r`. `claim_2_y_loss`: a bidder with a value below `r` loses by entering.
* `claim_2_z`: every entry fee `e ≥ 0` is `r G(r)` for exactly one `r ≥ 0`, so every entry fee can
  be replaced by a reserve price as well.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Auctions with an entry fee -/

/-- The entry fee paid by a bidder with the bid `b`; a negative bid stands for staying out. -/
noncomputable def entryCost (e b : ℝ) : ℝ := if b < 0 then 0 else e

omit [Fintype ι] [DecidableEq ι] in
/-- **p. 23** (Krishna): the auction `A` with the entry fee `e`. All bidders who enter pay `e`,
whether or not they win. -/
noncomputable def Format.withEntryFee (A : Format ι) (e : ℝ) : Format ι where
  reserve := A.reserve
  payWin b i := A.payWin b i + entryCost e (b i)
  payLose b i := A.payLose b i + entryCost e (b i)

omit [DecidableEq ι] in
theorem withEntryFee_payment (A : Format ι) (e : ℝ) (b : ι → ℝ) (i : ι) :
    (A.withEntryFee e).payment b i = A.payment b i + entryCost e (b i) := by
  simp only [Format.payment, Format.withEntryFee]
  ring

theorem measurable_entryCost (e : ℝ) : Measurable (entryCost e) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

omit [Fintype ι] [DecidableEq ι] in
theorem withEntryFee_isMeasurable {A : Format ι} (hA : A.IsMeasurable) (e : ℝ) :
    (A.withEntryFee e).IsMeasurable :=
  ⟨fun i => (hA.win i).add ((measurable_entryCost e).comp (measurable_pi_apply i)),
    fun i => (hA.lose i).add ((measurable_entryCost e).comp (measurable_pi_apply i))⟩

/-- The payments in the two auctions without a reserve price are nonnegative and at most the
bidder's own bid. -/
theorem payment_bounds [Nontrivial ι] (b : ι → ℝ) (i : ι) :
    (0 ≤ (firstPrice ι 0).payment b i ∧ (firstPrice ι 0).payment b i ≤ |b i|) ∧
      0 ≤ (secondPrice ι 0).payment b i ∧ (secondPrice ι 0).payment b i ≤ |b i| := by
  rw [firstPrice_payment, secondPrice_payment]
  by_cases h : i ∈ winners 0 b
  · have h1 := highestRival_le_of_mem_winners h
    have h3 := reserve_le_of_mem_winners h
    have hw := winProb_nonneg 0 b i
    have hw' := winProb_le_one 0 b i
    have hm : 0 ≤ max 0 (highestRival b i) := le_max_left _ _
    rw [abs_of_nonneg h3]
    exact ⟨⟨mul_nonneg hw h3, mul_le_of_le_one_left h3 hw'⟩, mul_nonneg hw hm,
      (mul_le_of_le_one_left hm hw').trans (max_le h3 h1)⟩
  · rw [winProb_of_notMem h, zero_mul, zero_mul]
    exact ⟨⟨le_rfl, abs_nonneg _⟩, le_rfl, abs_nonneg _⟩

theorem withEntryFee_interimPayment {A : Format ι} (hA : A.IsMeasurable)
    (hb : ∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) (e : ℝ) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (i : ι) (b : ℝ) :
    (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i b =
      A.interimPayment (fun _ => D.law) (fun _ => β) i b + entryCost e b := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i b) i)
      (Measure.pi fun _ : ι => D.law) :=
    Format.integrable_payment hA (fun _ => hβ) i b (C := |b|) fun a ha => by
      rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
  unfold Format.interimPayment
  simp only [withEntryFee_payment, Function.update_self]
  rw [integral_add h1 (integrable_const _)]
  simp

/-- An auction with an entry fee `e = r G(r)`, no reserve price and increasing payments, in which
those with values `x ≥ r` enter and pay `∫_r^x y g(y) dy` in addition to the fee, is in
equilibrium. -/
theorem entryFee_isSymmetricEq [Nontrivial ι] {A : Format ι} (hA : A.IsMeasurable)
    (hres : A.reserve = 0) (hb : ∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|)
    {D : ValueDist} {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hlow : ∀ z ∈ closedSupport D.ω, z < r → β z < 0)
    (hin : ∀ z ∈ closedSupport D.ω, r ≤ z → 0 ≤ β z)
    (hout : ∀ i, ∀ b < 0, A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0)
    (hmono : ∀ i a b, 0 ≤ a → a ≤ b → A.interimPayment (fun _ => D.law) (fun _ => β) i a ≤
      A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hpay : ∀ z ∈ closedSupport D.ω, r ≤ z → ∀ i,
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        ∫ y in r..z, y * highestPDF D (Fintype.card ι - 1) y) :
    (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D β ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => β) i (β z) = 0) := by
  have := D.isProbabilityMeasure_law
  have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
  set e := r * D.F r ^ (Fintype.card ι - 1) with he
  have hA' := withEntryFee_isMeasurable hA e
  have hres' : (A.withEntryFee e).reserve = 0 := hres
  have hP := withEntryFee_interimPayment hA hb e hβm
  have hin' : ∀ z ∈ closedSupport D.ω, r ≤ z → ∀ i, (A.withEntryFee e).interimPayment
      (fun _ => D.law) (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) r z := by
    intro z hz hrz i
    rw [hP, hpay z hz hrz i, entryCost, ite_eq_right (not_lt.2 (hin z hz hrz)), thresholdPayment]
    ring
  refine ⟨isSymmetricEq_of_threshold hA' hr hβ (fun i x b => ?_) (fun i b h => ?_)
    (fun i a b ha hab => ?_) (fun i b h => ?_) (by rw [hres']; exact hlow)
    (fun z hz hrz => ⟨by rw [hres']; exact hin z hz hrz.le, hin' z hz hrz.le⟩)
    fun h => Or.inr ⟨by rw [hres']; exact hin r h le_rfl, hin' r h le_rfl⟩,
    fun i z hz => ⟨fun h => hin' z hz h i, fun h => ?_⟩⟩
  · refine Format.interimPayoff_eq (fun _ => hβm) (Format.integrable_payment hA'
      (fun _ => hβm) i b (C := |b| + |e|) fun a ha => ?_) x
    rw [withEntryFee_payment]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
    · rw [entryCost]; split_ifs
      · rw [abs_zero]; exact abs_nonneg e
      · exact le_rfl
  · rw [hres'] at h
    rw [hP, hout i b h, entryCost, ite_eq_left h, add_zero]
  · rw [hres'] at ha
    rw [hP, hP, entryCost, entryCost, ite_eq_right (not_lt.2 ha),
      ite_eq_right (not_lt.2 (ha.trans hab))]
    exact add_le_add (hmono i a b ha hab) le_rfl
  · rw [hres'] at h
    rw [hP, entryCost, ite_eq_right (not_lt.2 h)]
    have h1 : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => (hb _ i).1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (winChance (A.withEntryFee e).reserve
      (fun _ => D.law) (fun _ => β) i b) (D.F r ^ (Fintype.card ι - 1))) hr
    linarith
  · rw [hP, hout i _ (hlow z hz h), entryCost, ite_eq_left (hlow z hz h), add_zero]

/-! ### The second-price auction with an entry fee -/

/-- The strategy in the second-price auction with an entry fee: enter and bid the value if it is at
least `r`, and stay out otherwise. -/
noncomputable def entryValueBid (r x : ℝ) : ℝ := if x < r then x - r else x

theorem entryValueBid_strictMono {r : ℝ} (hr : 0 ≤ r) : StrictMono (entryValueBid r) := by
  intro x y hxy
  rw [entryValueBid, entryValueBid]
  split_ifs <;> linarith

/-- The payments in the second-price auction if the rivals use `entryValueBid`. -/
theorem entryValueBid_payment [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) (i : ι) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) (hrz : r ≤ z) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ => entryValueBid r) i
      (entryValueBid r z) = ∫ y in r..z, y * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hσ := entryValueBid_strictMono hr
  have hz' : entryValueBid r z = z := by rw [entryValueBid, ite_eq_right (not_lt.2 hrz)]
  set ψ : ℝ → ℝ := fun t => if t < r then 0 else t with hψ
  have hψm : Measurable ψ := Measurable.ite measurableSet_Iio measurable_const measurable_id
  have h := integral_winProb_mul (ρ := 0) (D := D) (hσ.strictMonoOn _) i hz
    (by rw [hz']; exact hz.1) hψm
  have h1 : (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ => entryValueBid r) i
      (entryValueBid r z) = ∫ y, winProb 0 (Function.update (fun j => entryValueBid r (y j)) i
        (entryValueBid r z)) i * ψ (highestRival y i) ∂(Measure.pi fun _ : ι => D.law) := by
    refine integral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
    beta_reduce
    rw [secondPrice_payment, highestRival_update,
      highestRival_comp (S := Set.univ) (hσ.monotone.monotoneOn _) (fun _ => trivial) i]
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    congr 1
    rw [hψ, entryValueBid]
    beta_reduce
    split_ifs with h2
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by rw [hj]; exact (hy j).1.le)
  have hii : ∀ a b, IntervalIntegrable (fun y => ψ y * highestPDF D (Fintype.card ι - 1) y)
      volume a b := by
    intro a b
    have h3 : (fun y => ψ y * highestPDF D (Fintype.card ι - 1) y) =
        (Set.Ici r).indicator fun y => y * highestPDF D (Fintype.card ι - 1) y := by
      funext y
      by_cases hy : y < r
      · rw [Set.indicator_of_notMem (by simpa using hy), hψ]
        simp [hy]
      · rw [Set.indicator_of_mem (by simpa using hy), hψ]
        simp [hy]
    have h4 := intervalIntegrable_id_mul_highestPDF D hN a b
    rw [h3]
    exact ⟨h4.1.indicator measurableSet_Ici, h4.2.indicator measurableSet_Ici⟩
  rw [h1, h, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 r) (hii r z)]
  have h5 : ∫ y in (0 : ℝ)..r, ψ y * highestPDF D (Fintype.card ι - 1) y = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hr fun y hy => by
      simp only [hψ, hy.2, ↓reduceIte, zero_mul]]
    simp
  rw [h5, zero_add]
  refine intervalIntegral.integral_congr_Ioo_of_le hrz fun y hy => ?_
  simp only [hψ, not_lt.2 hy.1.le, ↓reduceIte]

/-- **p. 23** (Krishna): the second-price auction with the entry fee `e = r G(r)`. It is an
equilibrium that exactly the bidders with values `x ≥ r` enter, and bid their values. A bidder with
value `x ≥ r` has the expected payment (2.9), all others pay nothing. -/
theorem secondPrice_entryFee_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D
        (entryValueBid r) ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → ((secondPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryValueBid r) i (entryValueBid r z) =
                thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → ((secondPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryValueBid r) i (entryValueBid r z) = 0) := by
  have := D.isProbabilityMeasure_law
  have hσ := entryValueBid_strictMono hr
  have hσm : AEMeasurable (entryValueBid r) D.law := hσ.monotone.measurable.aemeasurable
  refine entryFee_isSymmetricEq (secondPrice_isMeasurable 0) rfl
    (fun b i => (payment_bounds b i).2) hr (hσ.strictMonoOn _) (fun z _ h => ?_)
    (fun z hz h => ?_) (fun i b hb => ?_) (fun i a b ha hab => ?_)
    fun z hz h i => entryValueBid_payment D hr i hz h
  · rw [entryValueBid, ite_eq_left h]; linarith
  · rw [entryValueBid, ite_eq_right (not_lt.2 h)]; exact hz.1
  · have h : ∀ y : ι → ℝ, (secondPrice ι 0).payment
        (Function.update (fun j => entryValueBid r (y j)) i b) i = 0 := fun y => by
      rw [secondPrice_payment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]
  · have hi : ∀ c : ℝ, Integrable (fun y : ι → ℝ => (secondPrice ι 0).payment
        (Function.update (fun j => entryValueBid r (y j)) i c) i)
        (Measure.pi fun _ : ι => D.law) := fun c =>
      Format.integrable_payment (secondPrice_isMeasurable 0) (fun _ => hσm) i c (C := |c|)
        fun a ha => by
          rw [abs_of_nonneg (payment_bounds a i).2.1, ← ha]; exact (payment_bounds a i).2.2
    refine integral_mono (hi a) (hi b) fun y => ?_
    beta_reduce
    rw [secondPrice_payment, secondPrice_payment, highestRival_update, highestRival_update]
    exact mul_le_mul_of_nonneg_right (winProb_mono_own 0 _ i hab) (le_max_left _ _)

/-! ### The first-price auction with an entry fee -/

/-- The strategy in the first-price auction with the entry fee `r G(r)`: enter if the value is at
least `r`, and bid `(1/G(x)) ∫_r^x y g(y) dy`, the bid with the reserve price `r` less
`r G(r)/G(x)`. Stay out otherwise. -/
noncomputable def entryFeeBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  if x < r then x - r else 1 / D.F x ^ (N - 1) * ∫ y in r..x, y * highestPDF D (N - 1) y

theorem entryFeeBid_nonneg (D : ValueDist) {N : ℕ} {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    0 ≤ entryFeeBid D N r x := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx)]
  exact mul_nonneg (one_div_nonneg.2 (pow_nonneg (D.F_nonneg x) _))
    (intervalIntegral.integral_nonneg hx fun y hy =>
      mul_nonneg (hr.trans hy.1) (highestPDF_nonneg D _ y))

theorem entryFeeBid_F_mul (D : ValueDist) {N : ℕ} {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    D.F x ^ (N - 1) * entryFeeBid D N r x = ∫ y in r..x, y * highestPDF D (N - 1) y := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx)]
  rcases (hr.trans hx).eq_or_lt with h | h
  · have hr0 : r = x := le_antisymm hx (h ▸ hr)
    rw [hr0, intervalIntegral.integral_same, mul_zero, mul_zero]
  · have := (pow_pos (D.F_pos h) (N - 1)).ne'
    field_simp

/-- The bid is lower than with the reserve price `r`, by `r G(r)/G(x)`. -/
theorem entryFeeBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x)
    (hx0 : 0 < x) :
    entryFeeBid D N r x = reserveBid D N r x - r * D.F r ^ (N - 1) / D.F x ^ (N - 1) := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx), reserveBid_eq D hN hr hx hx0]
  ring

theorem entryFeeBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (entryFeeBid D N r) (closedSupport D.ω) := by
  intro x hx y hy hxy
  rcases lt_or_ge x r with hxr | hxr
  · have h1 : entryFeeBid D N r x < 0 := by rw [entryFeeBid, ite_eq_left hxr]; linarith
    rcases lt_or_ge y r with hyr | hyr
    · rw [entryFeeBid, entryFeeBid, ite_eq_left hxr, ite_eq_left hyr]; linarith
    · exact h1.trans_le (entryFeeBid_nonneg D hr hyr)
  have hyr := hxr.trans hxy.le
  have hy0 : 0 < y := hx.1.trans_lt hxy
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    have h1 := reserveBid_strictMonoOn D hN le_rfl hx hy hxy
    rw [entryFeeBid_eq D hN le_rfl hyr hy0, zero_mul, zero_div, sub_zero]
    rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1 ⊢
      have h3 : entryFeeBid D N 0 0 = 0 := by simp [entryFeeBid]
      rw [h3]
      rwa [reserveBid_of_le D N (le_refl (0 : ℝ))] at h1
    · rwa [entryFeeBid_eq D hN le_rfl hxr h2, zero_mul, zero_div, sub_zero]
  · have hx0 : 0 < x := h0.trans_le hxr
    have hGx : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
    have hGy : 0 < D.F y ^ (N - 1) := pow_pos (D.F_pos hy0) _
    have hG : D.F x ^ (N - 1) < D.F y ^ (N - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hx hy hxy) (D.F_nonneg x) (by omega)
    have h1 := threshold_increment D hN hr hxr hxy.le
    have h2 := threshold_profit_nonneg D hN hr hxr
    have h3 := entryFeeBid_F_mul D (N := N) hr hxr
    have h4 := entryFeeBid_F_mul D (N := N) hr hyr
    simp only [thresholdPayment] at h1 h2
    rw [← h3] at h1 h2
    rw [← h4] at h1
    have h5 : 0 < r * D.F r ^ (N - 1) := mul_pos h0 (pow_pos (D.F_pos h0) _)
    -- the bid of `x` is below `x`
    have h6 : entryFeeBid D N r x < x := by nlinarith
    nlinarith

/-- **p. 23** (Krishna): the first-price auction with the entry fee `e = r G(r)`. It is an
equilibrium that exactly the bidders with values `x ≥ r` enter, and bid
`(1/G(x)) ∫_r^x y g(y) dy`. The expected payments, the fee included, are those of the first-price
auction with the reserve price `r`. -/
theorem firstPrice_entryFee_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D
        (entryFeeBid D (Fintype.card ι) r) ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → ((firstPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryFeeBid D (Fintype.card ι) r) i (entryFeeBid D (Fintype.card ι) r z) =
                thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → ((firstPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryFeeBid D (Fintype.card ι) r) i (entryFeeBid D (Fintype.card ι) r z) =
                0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := entryFeeBid_strictMonoOn D hN hr
  refine entryFee_isSymmetricEq (firstPrice_isMeasurable 0) rfl
    (fun b i => (payment_bounds b i).1) hr hβ (fun z _ h => ?_)
    (fun z hz h => entryFeeBid_nonneg D hr h) (fun i b hb => ?_) (fun i a b ha hab => ?_)
    fun z hz h i => ?_
  · rw [entryFeeBid, ite_eq_left h]; linarith
  · rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i hb, zero_mul]
  · rw [firstPrice_interimPayment, firstPrice_interimPayment]
    exact mul_le_mul (winChance_mono hβ i hab) hab ha
      (integral_nonneg fun y => winProb_nonneg _ _ _)
  · rw [firstPrice_interimPayment, winChance_symmetric hβ i hz (entryFeeBid_nonneg D hr h),
      entryFeeBid_F_mul D hr h]

/-! ### Entry fees and reserve prices -/

/-- **p. 23** (Krishna): "a reserve price of `r` excludes all bidders with value `x < r`. The same
set of bidders can be excluded by asking each bidder to pay an entry fee `e = G(r) × r`". In the
equilibria with this fee a bidder with value `x` enters iff `x ≥ r`. For every value the expected
payment is the same as with the reserve price `r`, and if the values have a finite mean so is the
expected revenue. -/
theorem claim_2_y [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (∀ z ∈ closedSupport D.ω, (0 ≤ entryValueBid r z ↔ r ≤ z) ∧
      (0 ≤ entryFeeBid D (Fintype.card ι) r z ↔ r ≤ z)) ∧
      (∀ i, ∀ z ∈ closedSupport D.ω,
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => entryValueBid r) i (entryValueBid r z) =
          (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i z ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i
              (entryFeeBid D (Fintype.card ι) r z) =
          (firstPrice ι r).interimPayment (fun _ => D.law)
            (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r z)) ∧
      (Integrable (fun x => x) D.law →
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).expRevenue
            (fun _ => D.law) (fun _ => entryValueBid r) =
          (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).expRevenue
            (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) =
          (firstPrice ι r).expRevenue (fun _ => D.law)
            (fun _ => reserveBid D (Fintype.card ι) r)) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hσ := entryValueBid_strictMono hr
  have hβ := entryFeeBid_strictMonoOn D hN hr
  have hPII : ∀ i, ∀ z ∈ closedSupport D.ω,
      ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
        (fun _ => D.law) (fun _ => entryValueBid r) i (entryValueBid r z) =
          (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i z := by
    intro i z hz
    obtain ⟨h1, h2⟩ := (secondPrice_entryFee_eq (ι := ι) D hr).2 i z hz
    obtain ⟨h3, h4⟩ := equation_2_9 D i hr hz
    rcases le_or_gt r z with h | h
    · rw [h1 h, h3 h]; rfl
    · rw [h2 h, h4 h]
  have hPI : ∀ i, ∀ z ∈ closedSupport D.ω,
      ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
        (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i
          (entryFeeBid D (Fintype.card ι) r z) =
        (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r z) := by
    intro i z hz
    obtain ⟨h1, h2⟩ := (firstPrice_entryFee_eq (ι := ι) D hr).2 i z hz
    obtain ⟨h3, h4⟩ := equation_2_10 D i hr hz
    rcases le_or_gt r z with h | h
    · rw [h1 h, (h3 h).2]; rfl
    · rw [h2 h, h4 h]
  refine ⟨fun z hz => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, entryFeeBid_nonneg D hr⟩⟩,
    fun i z hz => ⟨hPII i z hz, hPI i z hz⟩, fun hD => ?_⟩
  · by_contra h'
    rw [entryValueBid, ite_eq_left (not_le.1 h')] at h
    linarith [not_le.1 h']
  · rw [entryValueBid, ite_eq_right (not_lt.2 h)]; exact hz.1
  · by_contra h'
    rw [entryFeeBid, ite_eq_left (not_le.1 h')] at h
    linarith [not_le.1 h']
  · have hR := hasFiniteRevenue_of_mean hD hN
    set e := r * D.F r ^ (Fintype.card ι - 1) with he
    have he0 : 0 ≤ e := mul_nonneg hr (pow_nonneg (D.F_nonneg r) _)
    -- the expected revenue from the interim payments
    have key : ∀ {A : Format ι} {β : ℝ → ℝ} {m : ι → ℝ → ℝ}, A.IsMeasurable →
        (∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) → AEMeasurable β D.law →
        (∀ z ∈ closedSupport D.ω, |β z| ≤ z + r) →
        (∀ i, ∀ z ∈ closedSupport D.ω,
          (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i (β z) = m i z) →
        (∀ i, ∫ z, m i z ∂D.law = exAntePayment D (Fintype.card ι) r) →
        (A.withEntryFee e).expRevenue (fun _ => D.law) (fun _ => β) =
          Fintype.card ι * exAntePayment D (Fintype.card ι) r := by
      intro A β m hA hb hβm hbd hm hint
      have hA' := withEntryFee_isMeasurable hA e
      rw [Format.expRevenue_eq_sum hA' (fun _ => hβm) fun i => ?_]
      · have h1 : ∀ i, ∫ z, (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i
            (β z) ∂D.law = exAntePayment D (Fintype.card ι) r := fun i => by
          rw [← hint i]
          exact integral_congr_ae (D.ae_mem_openSupport.mono fun z hz =>
            hm i z (openSupport_subset_closedSupport _ hz))
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · have h2 : Integrable (fun y : ι → ℝ => (y i + r) + e) (Measure.pi fun _ : ι => D.law) :=
          (((measurePreserving_eval (fun _ : ι => D.law) i).integrable_comp_of_integrable
            hD).add (integrable_const r)).add (integrable_const e)
        refine h2.mono' ((hA'.payment i).comp_aemeasurable
          (aemeasurable_strategy hβm)).aestronglyMeasurable ?_
        filter_upwards [ae_values_mem (ι := ι) D] with y hy
        rw [withEntryFee_payment]
        have h3 := hb (fun j => β (y j)) i
        have h4 := hbd _ (openSupport_subset_closedSupport _ (hy i))
        have h5 : 0 ≤ entryCost e (β (y i)) ∧ entryCost e (β (y i)) ≤ e := by
          rw [entryCost]; split_ifs
          · exact ⟨le_rfl, he0⟩
          · exact ⟨he0, le_rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg h3.1 h5.1)]
        exact add_le_add (h3.2.trans h4) h5.2
    obtain ⟨h1, h2⟩ := proposition_2_3_reserve (ι := ι) D hr
    constructor
    · rw [h2 hR]
      refine key (secondPrice_isMeasurable 0) (fun b i => (payment_bounds b i).2)
        hσ.monotone.measurable.aemeasurable (fun z hz => ?_) hPII
        fun i => (equation_2_6_reserve hR i hr).2
      rw [entryValueBid]
      split_ifs with h
      · rw [abs_of_neg (by linarith)]; linarith [hz.1]
      · rw [abs_of_nonneg hz.1]; linarith
    · rw [h1, h2 hR]
      refine key (firstPrice_isMeasurable 0) (fun b i => (payment_bounds b i).1)
        (aemeasurable_of_monotoneOn hβ.monotoneOn) (fun z hz => ?_) hPI
        fun i => (equation_2_6_reserve hR i hr).1
      rcases lt_or_ge z r with h | h
      · rw [entryFeeBid, ite_eq_left h, abs_of_neg (by linarith)]; linarith [hz.1]
      · rw [abs_of_nonneg (entryFeeBid_nonneg D hr h)]
        rcases hz.1.eq_or_lt with h0 | h0
        · have hr0 : r = 0 := le_antisymm (h.trans h0.ge) hr
          rw [← h0, hr0]; simp [entryFeeBid]
        · rw [entryFeeBid_eq D hN hr h h0]
          have h6 := (reserveBid_mem D hN hr h).2
          have h7 : 0 ≤ r * D.F r ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) :=
            div_nonneg he0 (pow_nonneg (D.F_nonneg z) _)
          linarith

/-- **p. 23** (Krishna): with the entry fee `r G(r)`, `0 < r ≤ ω`, a bidder with value `r` has
expected payoff `0`. If a bidder with a value `x < r` enters he makes a loss, whatever he bids. -/
theorem claim_2_y_loss [Nontrivial ι] {D : ValueDist} {r : ℝ} (hr : 0 < r)
    (hω : (r : EReal) ≤ D.ω) (i : ι) :
    ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
        (fun _ => D.law) (fun _ => entryValueBid r) i r (entryValueBid r r) = 0 ∧
      ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
        (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i r
          (entryFeeBid D (Fintype.card ι) r r) = 0 ∧
      ∀ x < r, ∀ b, 0 ≤ b →
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
          (fun _ => D.law) (fun _ => entryValueBid r) i x b < 0 ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
          (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i x b < 0 := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hrS : r ∈ closedSupport D.ω := ⟨hr.le, hω⟩
  set e := r * D.F r ^ (Fintype.card ι - 1) with he
  have he0 : 0 < e := mul_pos hr (pow_pos (D.F_pos hr) _)
  have key : ∀ {A : Format ι} {β : ℝ → ℝ}, A.IsMeasurable → A.reserve = 0 →
      (∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) →
      StrictMonoOn β (closedSupport D.ω) → 0 ≤ β r → (A.withEntryFee e).IsSymmetricEq D β →
      (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i (β r) =
        thresholdPayment D (Fintype.card ι) r r →
      (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i r (β r) = 0 ∧
        ∀ x < r, ∀ b, 0 ≤ b →
          (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i x b < 0 := by
    intro A β hA hres hb hβ hβr heq hpay
    have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
    have hA' := withEntryFee_isMeasurable hA e
    have hres' : (A.withEntryFee e).reserve = 0 := hres
    have hP : ∀ x b, (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i x b =
        winChance (A.withEntryFee e).reserve (fun _ => D.law) (fun _ => β) i b * x -
          (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i b := by
      intro x b
      refine Format.interimPayoff_eq (fun _ => hβm) (Format.integrable_payment hA'
        (fun _ => hβm) i b (C := |b| + |e|) fun a ha => ?_) x
      rw [withEntryFee_payment]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
      · rw [entryCost]; split_ifs
        · rw [abs_zero]; exact abs_nonneg e
        · exact le_rfl
    have h0 : (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i r (β r) = 0 := by
      rw [hP, hpay, thresholdPayment_self, winChance_symmetric hβ i hrS (by rwa [hres'])]
      ring
    refine ⟨h0, fun x hx b hb0 => ?_⟩
    have h1 := (Format.isSymmetricEq_iff hA' hβm).1 heq i r hrS b
    rw [h0, hP] at h1
    rw [hP]
    have h2 : 0 ≤ winChance (A.withEntryFee e).reserve (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, withEntryFee_interimPayment hA hb e hβm, entryCost,
        ite_eq_right (not_lt.2 hb0)]
      have h4 : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
        integral_nonneg fun y => (hb _ i).1
      linarith
    · nlinarith
  obtain ⟨h1, h2⟩ := secondPrice_entryFee_eq (ι := ι) D hr.le
  obtain ⟨h3, h4⟩ := firstPrice_entryFee_eq (ι := ι) D hr.le
  obtain ⟨h5, h6⟩ := key (secondPrice_isMeasurable 0) rfl (fun b i => (payment_bounds b i).2)
    ((entryValueBid_strictMono hr.le).strictMonoOn _)
    (by rw [entryValueBid, ite_eq_right (lt_irrefl r)]; exact hr.le) h1 ((h2 i r hrS).1 le_rfl)
  obtain ⟨h7, h8⟩ := key (firstPrice_isMeasurable 0) rfl (fun b i => (payment_bounds b i).1)
    (entryFeeBid_strictMonoOn D hN hr.le) (entryFeeBid_nonneg D hr.le le_rfl) h3
    ((h4 i r hrS).1 le_rfl)
  exact ⟨h5, h7, fun x hx b hb => ⟨h6 x hx b hb, h8 x hx b hb⟩⟩

/-- **p. 24** (Krishna): "the exclusion effect of a reserve price can be replicated with an entry
fee, or vice versa". For every `e ≥ 0` there is exactly one `r ≥ 0` with `r G(r) = e`, so the
auctions with the entry fee `e` are those of `claim_2_y` for this `r`. If `e ≥ ω` this is `r = e`,
and almost surely nobody enters; if `e < ω` then `r < ω`. -/
theorem claim_2_z (D : ValueDist) (N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (∃! r, 0 ≤ r ∧ r * D.F r ^ (N - 1) = e) ∧
      (D.ω ≤ e → e * D.F e ^ (N - 1) = e) ∧
      ∀ r, 0 ≤ r → r * D.F r ^ (N - 1) = e → (e : EReal) < D.ω → (r : EReal) < D.ω := by
  have hmono : StrictMonoOn (fun r => r * D.F r ^ (N - 1)) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 < b := ha0.trans_lt hab
    have h1 : D.F a ^ (N - 1) ≤ D.F b ^ (N - 1) :=
      pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab.le) _
    have h2 : 0 < D.F b ^ (N - 1) := pow_pos (D.F_pos hb0) _
    change a * D.F a ^ (N - 1) < b * D.F b ^ (N - 1)
    calc a * D.F a ^ (N - 1) ≤ a * D.F b ^ (N - 1) := mul_le_mul_of_nonneg_left h1 ha0
      _ < b * D.F b ^ (N - 1) := mul_lt_mul_of_pos_right hab h2
  have hcont : Continuous fun r => r * D.F r ^ (N - 1) := continuous_id.mul (D.F_continuous.pow _)
  have htop : Tendsto (fun r => r * D.F r ^ (N - 1)) atTop atTop :=
    tendsto_id.atTop_mul_pos one_pos (by simpa using D.F_tendsto_atTop.pow (N - 1))
  refine ⟨?_, fun h => by rw [D.F_eq_one h, one_pow, mul_one], fun r hr hre h => ?_⟩
  · obtain ⟨R, hR1, hR2⟩ := ((htop.eventually_ge_atTop e).and (eventually_ge_atTop 0)).exists
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hR2 hcont.continuousOn
      (show e ∈ Set.Icc _ _ from ⟨by simpa using he, hR1⟩)
    exact ⟨r, ⟨hr.1, hre⟩, fun s hs => hmono.injOn hs.1 hr.1 (hs.2.trans hre.symm)⟩
  · by_contra h'
    rw [D.F_eq_one (not_lt.1 h'), one_pow, mul_one] at hre
    rw [hre] at h'
    exact h' h

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems 2.1-2.4

Krishna, *Auction Theory*, p. 25. Problem 2.5 is in `ResaleProblem`.

* `problem_2_1`: the power distribution. `problem_2_2`, `problem_2_2_revenue`: a Pareto
  distribution, with the expected revenues of both auctions computed directly.
* `problem_2_3_a`: reverse hazard rate dominance implies higher bids. `problem_2_3_b`: first-order
  stochastic dominance does not; in the example of the book the bids are lower for all values.
* `problem_2_4`: the mixture of a first-price and a second-price auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Problem 2.1 -/

/-- **Problem 2.1** (Krishna, p. 25): two bidders with values distributed as `F(x) = x^a` on
`[0, 1]`. The symmetric equilibrium of the first-price auction is `β(x) = a x / (1 + a)`, and it is
the only one in strictly increasing strategies with nonnegative bids. -/
theorem problem_2_1 (h2 : Fintype.card ι = 2) {a : ℝ} (ha : 0 < a) :
    (firstPrice ι 0).IsSymmetricEq (powerDist a ha) (fun x => a / (1 + a) * x) ∧
      ∀ β : ℝ → ℝ, StrictMonoOn β (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) →
        (firstPrice ι 0).IsSymmetricEq (powerDist a ha) β →
          ∀ x ∈ Set.Icc (0 : ℝ) 1, β x = a / (1 + a) * x := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hS : closedSupport (powerDist a ha).ω = Set.Icc 0 1 := closedSupport_coe 1
  have h1 : (firstPrice ι 0).IsSymmetricEq (powerDist a ha) (fun x => a / (1 + a) * x) := by
    have h := example_2_1_power (ι := ι) ha
    rw [h2] at h
    convert h using 3
    norm_num
    ring
  refine ⟨h1, fun β hβ h0 heq x hx => ?_⟩
  have hc : 0 < a / (1 + a) := by positivity
  rw [← hS] at hβ h0 hx
  rw [proposition_2_2_unique hβ h0 heq hx, ← proposition_2_2_unique (β := fun x => a / (1 + a) * x)
    (fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy hc)
    (fun x hx => mul_nonneg hc.le hx.1) h1 hx]

/-! ### Problem 2.2 -/

theorem pareto_hasDerivAt (x : ℝ) (hx : x ∈ openSupport ⊤) :
    HasDerivAt (fun x : ℝ => 1 - 1 / (x + 1) ^ 2) (2 / (x + 1) ^ 3) x := by
  have h0 : x + 1 ≠ 0 := by linarith [hx.1]
  have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_div (((hasDerivAt_id' x).add_const 1).fun_pow 2)
    (pow_ne_zero 2 h0)).const_sub 1
  refine h1.congr_deriv ?_
  field_simp
  ring

/-- The Pareto distribution `F(x) = 1 - (x + 1)^{-2}` on `[0, ∞)` of Problem 2.2. -/
noncomputable def paretoDist : ValueDist :=
  ofCDF ⊤ (by simp) (fun x => 1 - 1 / (x + 1) ^ 2) (fun x => 2 / (x + 1) ^ 3) pareto_hasDerivAt
    (fun x hx => by have := hx.1; positivity)
    (continuousOn_const.div (by fun_prop) fun x hx => by have := hx.1; positivity)
    (by
      have h : ContinuousAt (fun x : ℝ => 1 - 1 / (x + 1) ^ 2) 0 :=
        continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Tendsto (fun x : ℝ => 1 / (x + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_atTop_add_const_right _ _ tendsto_id))
      simpa using h.const_sub 1)

theorem paretoDist_ω : paretoDist.ω = ⊤ := rfl

theorem paretoDist_F {x : ℝ} (hx : 0 ≤ x) : paretoDist.F x = 1 - 1 / (x + 1) ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, paretoDist.F_zero]; norm_num
  · exact ofCDF_F _ _ _ _ _ ⟨h, EReal.coe_lt_top x⟩

theorem paretoDist_f {x : ℝ} (hx : 0 < x) : paretoDist.f x = 2 / (x + 1) ^ 3 :=
  ofCDF_f _ _ _ _ _ ⟨hx, EReal.coe_lt_top x⟩

theorem paretoDist_bid {x : ℝ} (hx : 0 ≤ x) : firstPriceBid paretoDist 2 x = x / (x + 2) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_nonpos _ le_rfl le_rfl, zero_div]
  have h1 : ∫ t in (0 : ℝ)..x, paretoDist.F t = x + 1 / (x + 1) - 1 := by
    have h2 : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => t + 1 / (t + 1)) (paretoDist.F t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have h0 : t + 1 ≠ 0 := by linarith [ht.1]
      refine ((hasDerivAt_id' t).fun_add ((hasDerivAt_const t (1 : ℝ)).fun_div
        ((hasDerivAt_id' t).add_const 1) h0)).congr_deriv ?_
      rw [paretoDist_F ht.1]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
      (paretoDist.F_continuous.intervalIntegrable _ _)]
    norm_num
  have h3 := firstPriceBid_F_mul paretoDist (N := 2) le_rfl hx
  simp only [show 2 - 1 = 1 from rfl, pow_one] at h3
  rw [h1] at h3
  have hF := paretoDist.F_pos h
  refine mul_left_cancel₀ hF.ne' ?_
  rw [h3, paretoDist_F hx]
  field_simp
  ring

/-- **Problem 2.2** (Krishna, p. 25), the equilibrium: with two bidders and the Pareto distribution
`F(x) = 1 - (x + 1)^{-2}` on `[0, ∞)`, the symmetric equilibrium of the first-price auction is
`β(x) = x / (x + 2)`. -/
theorem problem_2_2 (h2 : Fintype.card ι = 2) :
    (firstPrice ι 0).IsSymmetricEq paretoDist fun x => x / (x + 2) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  refine (proposition_2_2 (ι := ι) paretoDist).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [h2]
  exact paretoDist_bid hx.1

/-- The integrals in Problem 2.2: both have the value `1/3`. -/
theorem pareto_integrals :
    ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 = 1 / 3 ∧
      ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 = 1 / 3 := by
  have hinv : ∀ n : ℕ, n ≠ 0 → Tendsto (fun y : ℝ => 1 / (y + 1) ^ n) atTop (𝓝 0) := fun n hn =>
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hd : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (fun y : ℝ => 1 / (y + 1) ^ n) (-(n : ℝ) / (y + 1) ^ (n + 1)) y := by
    intro n y hy
    have h0 : y + 1 ≠ 0 := by linarith
    refine ((hasDerivAt_const y (1 : ℝ)).fun_div (((hasDerivAt_id' y).add_const 1).fun_pow n)
      (pow_ne_zero n h0)).congr_deriv ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  constructor
  · have h1 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -2 * (1 / (y + 1) ^ 2) +
        8 / 3 * (1 / (y + 1) ^ 3) - 1 * (1 / (y + 1) ^ 4)) (4 * y ^ 2 / (y + 1) ^ 5) y := by
      intro y hy
      have hy' : (0 : ℝ) ≤ y := hy
      have h0 : y + 1 ≠ 0 := by linarith
      refine ((((hd 2 y hy).const_mul (-2)).fun_add ((hd 3 y hy).const_mul (8 / 3))).fun_sub
        ((hd 4 y hy).const_mul 1)).congr_deriv ?_
      norm_num
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (l := -2 * 0 + 8 / 3 * 0 - 1 * 0)
      (fun y hy => by have : (0 : ℝ) < y := hy; positivity)
      ((((hinv 2 (by norm_num)).const_mul (-2)).add ((hinv 3 (by norm_num)).const_mul (8 / 3))).sub
        ((hinv 4 (by norm_num)).const_mul 1))]
    norm_num
  · have h1 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(4 / 3) * (1 / (y + 1) ^ 3) +
        1 * (1 / (y + 1) ^ 4)) (4 * y / (y + 1) ^ 5) y := by
      intro y hy
      have hy' : (0 : ℝ) ≤ y := hy
      have h0 : y + 1 ≠ 0 := by linarith
      refine (((hd 3 y hy).const_mul (-(4 / 3))).fun_add
        ((hd 4 y hy).const_mul 1)).congr_deriv ?_
      norm_num
      field_simp
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (l := -(4 / 3) * 0 + 1 * 0)
      (fun y hy => by have : (0 : ℝ) < y := hy; positivity)
      (((hinv 3 (by norm_num)).const_mul (-(4 / 3))).add
        ((hinv 4 (by norm_num)).const_mul 1))]
    norm_num

/-- **Problem 2.2** (Krishna, p. 25), "by direct computation": the expected revenue of the
first-price auction is `∫ β(y) f₁(y) dy = ∫ 4y²/(1 + y)⁵ dy`, that of the second-price auction is
`∫ y f₂(y) dy = ∫ 4y/(1 + y)⁵ dy`, and both are `1/3`. -/
theorem problem_2_2_revenue (h2 : Fintype.card ι = 2) :
    ((firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
        ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 ∧
      (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) = 1 / 3) ∧
    ((secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) =
        ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 ∧
      (secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) = 1 / 3) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN : 2 ≤ Fintype.card ι := h2.ge
  have := paretoDist.isProbabilityMeasure_law
  have hSet : openSupport paretoDist.ω = Set.Ioi 0 := by
    rw [paretoDist_ω]
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, EReal.coe_lt_top x⟩⟩
  have h1 : (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
      ∫ y in Set.Ioi (0 : ℝ), 4 * y ^ 2 / (y + 1) ^ 5 := by
    have h3 : (firstPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ x => x / (x + 2)) =
        ∫ y, firstPriceBid paretoDist 2 (orderStat 1 y)
          ∂(Measure.pi fun _ : ι => paretoDist.law) := by
      refine integral_congr_ae ((ae_values_mem paretoDist).mono fun y hy => ?_)
      have h4 := (revenue_at_values paretoDist hy).1
      rw [h2] at h4
      beta_reduce
      rw [← h4]
      simp only [fun j => paretoDist_bid (hy j).1.le]
    have h5 := integral_map (μ := Measure.pi fun _ : ι => paretoDist.law)
      (measurable_orderStat 1).aemeasurable
      (firstPriceBid_continuous paretoDist (N := 2) le_rfl).measurable.aestronglyMeasurable
    rw [h3, ← h5, map_orderStat_pi paretoDist.law rfl 1, h2,
      ← highestDist_law paretoDist (show 1 ≤ 2 by norm_num), integral_law_openSupport]
    change ∫ x in openSupport paretoDist.ω, _ * highestPDF paretoDist 2 x = _
    rw [hSet]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [highestPDF, paretoDist_bid hy0.le, paretoDist_F hy0.le, paretoDist_f hy0]
    norm_num
    field_simp
    ring
  have h6 : (secondPrice ι 0).expRevenue (fun _ => paretoDist.law) (fun _ y => y) =
      ∫ y in Set.Ioi (0 : ℝ), 4 * y / (y + 1) ^ 5 := by
    have hD : HasFiniteRevenue paretoDist (Fintype.card ι) := by
      rw [h2]
      refine paretoDist.f_int.mono' (((measurable_id.mul (measurable_const.sub
        paretoDist.F_continuous.measurable)).mul (measurable_highestPDF _ _)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      have h1 : highestPDF paretoDist (2 - 1) y = paretoDist.f y := by simp [highestPDF]
      change ‖y * (1 - paretoDist.F y) * highestPDF paretoDist (2 - 1) y‖ ≤ paretoDist.f y
      rw [h1, norm_mul, Real.norm_eq_abs (paretoDist.f y), abs_of_nonneg (paretoDist.f_nonneg y)]
      rcases le_or_gt 0 y with h | h
      · refine mul_le_of_le_one_left (paretoDist.f_nonneg y) ?_
        have h3 : y * (1 - paretoDist.F y) = y / (y + 1) ^ 2 := by rw [paretoDist_F h]; ring
        rw [h3, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        nlinarith
      · rw [paretoDist.f_zero y (Or.inl h), mul_zero]
    obtain ⟨-, h7, -, h8⟩ := equation_2_7 (ι := ι) hD
    rw [h7, h8, h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [equation_C_5 paretoDist (show 2 ≤ 2 from le_rfl), highestPDF,
      paretoDist_F hy0.le, paretoDist_f hy0]
    norm_num
    field_simp
    ring
  exact ⟨⟨h1, h1.trans pareto_integrals.1⟩, h6, h6.trans pareto_integrals.2⟩

/-! ### Problem 2.3 -/

/-- If the reverse hazard rate of `F*` is higher than that of `F`, the ratio `F*/F` increases. -/
theorem ratio_monotone {D E : ValueDist} {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx' : x ∈ closedSupport E.ω) :
    ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
        ∀ y ∈ Set.Ioc 0 x, E.F y * D.F x ≤ D.F y * E.F x) ∧
      ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z < E.reverseHazardRate z) →
        ∀ y ∈ Set.Ioo 0 x, E.F y * D.F x < D.F y * E.F x) := by
  have hc : ContinuousOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) :=
    E.F_continuous.continuousOn.div D.F_continuous.continuousOn fun t ht => (D.F_pos ht.1).ne'
  have hd : ∀ z ∈ Set.Ioo 0 x, HasDerivAt (fun t => E.F t / D.F t)
      (E.F z / D.F z * (E.reverseHazardRate z - D.reverseHazardRate z)) z := by
    intro z hz
    have h1 : z ∈ openSupport D.ω := ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le hx.2⟩
    have h2 : z ∈ openSupport E.ω := ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le hx'.2⟩
    have h3 := D.F_pos hz.1
    have h4 := E.F_pos hz.1
    refine ((E.hasDerivAt_F h2).fun_div (D.hasDerivAt_F h1) h3.ne').congr_deriv ?_
    rw [reverseHazardRate, reverseHazardRate]
    field_simp
  constructor
  · intro h y hy
    have h1 : MonotoneOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x) hc (fun z hz => ?_) fun z hz => ?_
      · rw [interior_Ioc] at hz
        exact (hd z hz).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hz
        rw [(hd z hz).deriv]
        exact mul_nonneg (div_nonneg (E.F_nonneg z) (D.F_nonneg z)) (sub_nonneg.2 (h z hz))
    have h2 := h1 hy ⟨hy.1.trans_le hy.2, le_rfl⟩ hy.2
    rw [div_le_div_iff₀ (D.F_pos hy.1) (D.F_pos (hy.1.trans_le hy.2))] at h2
    linarith
  · intro h y hy
    have h1 : StrictMonoOn (fun t => E.F t / D.F t) (Set.Ioc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x) hc fun z hz => ?_
      rw [interior_Ioc] at hz
      rw [(hd z hz).deriv]
      exact mul_pos (div_pos (E.F_pos hz.1) (D.F_pos hz.1)) (sub_pos.2 (h z hz))
    have h2 := h1 ⟨hy.1, hy.2.le⟩ ⟨hy.1.trans hy.2, le_rfl⟩ hy.2
    rw [div_lt_div_iff₀ (D.F_pos hy.1) (D.F_pos (hy.1.trans hy.2))] at h2
    linarith

/-- The comparison of equilibrium bids behind Problem 2.3, in weak and in strict form. -/
theorem firstPriceBid_le_of_reverseHazardRate {D E : ValueDist} {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx' : x ∈ closedSupport E.ω) :
    ((∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
        firstPriceBid D N x ≤ firstPriceBid E N x) ∧
      (0 < x → (∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z < E.reverseHazardRate z) →
        firstPriceBid D N x < firstPriceBid E N x) := by
  have hm : N - 1 ≠ 0 := by omega
  have hc : ∀ G : ValueDist, Continuous fun y => G.F y ^ (N - 1) / G.F x ^ (N - 1) := fun G =>
    (G.F_continuous.pow _).div_const _
  have hle : (∀ z ∈ Set.Ioo 0 x, D.reverseHazardRate z ≤ E.reverseHazardRate z) →
      0 < x → ∀ y ∈ Set.Icc 0 x,
      E.F y ^ (N - 1) / E.F x ^ (N - 1) ≤ D.F y ^ (N - 1) / D.F x ^ (N - 1) := by
    intro h hx0 y hy
    have h3 := D.F_pos hx0
    have h4 := E.F_pos hx0
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, E.F_zero, D.F_zero, zero_pow hm, zero_div, zero_div]
    · rw [div_le_div_iff₀ (pow_pos h4 _) (pow_pos h3 _), ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (E.F_nonneg y) h3.le)
        ((ratio_monotone hx hx').1 h y ⟨h0, hy.2⟩) _
  constructor
  · intro h
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, firstPriceBid_of_nonpos D hN le_rfl, firstPriceBid_of_nonpos E hN le_rfl]
    · rw [firstPriceBid_eq_sub D hN h0, firstPriceBid_eq_sub E hN h0]
      exact sub_le_sub_left (intervalIntegral.integral_mono_on h0.le
        ((hc E).intervalIntegrable _ _) ((hc D).intervalIntegrable _ _) (hle h h0)) x
  · intro h0 h
    rw [firstPriceBid_eq_sub D hN h0, firstPriceBid_eq_sub E hN h0]
    refine sub_lt_sub_left (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h0 (hc E).continuousOn (hc D).continuousOn
      (fun y hy => hle (fun z hz => (h z hz).le) h0 y ⟨hy.1.le, hy.2⟩)
      ⟨x / 2, ⟨by linarith, by linarith⟩, ?_⟩) x
    have h3 := D.F_pos h0
    have h4 := E.F_pos h0
    rw [div_lt_div_iff₀ (pow_pos h4 _) (pow_pos h3 _), ← mul_pow, ← mul_pow]
    exact pow_lt_pow_left₀ ((ratio_monotone hx hx').2 h (x / 2) ⟨by linarith, by linarith⟩)
      (mul_nonneg (E.F_nonneg _) h3.le) hm

/-- **Problem 2.3a** (Krishna, p. 25): if `F*` dominates `F` in terms of the reverse hazard rate,
then `β*(x) ≥ β(x)` for all `x ∈ [0, ω]`. The supports satisfy `ω ≤ ω*`, which the comparison of the
rates on all of `(0, ω)` implies (`problem_2_3_a_support`). -/
theorem problem_2_3_a {D Dstar : ValueDist} (hω : D.ω ≤ Dstar.ω)
    (h : Dstar.ReverseHazardRateDominates D) {N : ℕ} (hN : 2 ≤ N) :
    ∀ x ∈ closedSupport D.ω, firstPriceBid D N x ≤ firstPriceBid Dstar N x := fun _ hx =>
  (firstPriceBid_le_of_reverseHazardRate hN hx ⟨hx.1, hx.2.trans hω⟩).1 fun z hz =>
    h z ⟨hz.1, (EReal.coe_lt_coe_iff.2 hz.2).trans_le (hx.2.trans hω)⟩

/-- If the reverse hazard rate of `F*` is at least that of `F` at all interior points of the
support of `F`, then `ω ≤ ω*`. -/
theorem problem_2_3_a_support {D Dstar : ValueDist}
    (h : ∀ z ∈ openSupport D.ω, D.reverseHazardRate z ≤ Dstar.reverseHazardRate z) :
    D.ω ≤ Dstar.ω := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h0 : 0 < z := by
    have := Dstar.ω_pos.trans h1
    exact_mod_cast this
  have h3 := h z ⟨h0, h2⟩
  have h4 : Dstar.reverseHazardRate z = 0 := by
    rw [reverseHazardRate, Dstar.f_zero z (Or.inr h1), zero_div]
  linarith [D.reverseHazardRate_pos ⟨h0, h2⟩]

/-- The quadratic distribution functions `F(x) = 3x - c x²` of Problem 2.3b, on `[0, w]` where
`F(w) = 1`. -/
noncomputable def quadraticDist (c w : ℝ) (hw : 0 < w) (hc : 0 < c) (h1 : 3 * w - c * w ^ 2 = 1)
    (h2 : 2 * c * w < 3) : ValueDist :=
  ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => 3 * x - c * x ^ 2) (fun x => 3 - 2 * c * x)
    (fun x _ => (((hasDerivAt_id' x).const_mul 3).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul c)).congr_deriv (by norm_num; ring))
    (fun x hx => by
      rw [openSupport_coe] at hx
      nlinarith [hx.2])
    (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 3 * x - c * x ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      have h : Continuous fun x : ℝ => 3 * x - c * x ^ 2 := by fun_prop
      rw [upperEnd_coe]
      simpa [h1] using (h.tendsto w).mono_left nhdsWithin_le_nhds)

theorem quadraticDist_facts {c w : ℝ} (hw : 0 < w) (hc : 0 < c) (h1 : 3 * w - c * w ^ 2 = 1)
    (h2 : 2 * c * w < 3) :
    (quadraticDist c w hw hc h1 h2).ω = w ∧
      (∀ x ∈ Set.Icc 0 w, (quadraticDist c w hw hc h1 h2).F x = 3 * x - c * x ^ 2) ∧
      (∀ x ∈ Set.Ioo 0 w, (quadraticDist c w hw hc h1 h2).reverseHazardRate x =
        (3 - 2 * c * x) / (3 * x - c * x ^ 2)) ∧
      ∀ x ∈ Set.Ioc 0 w, firstPriceBid (quadraticDist c w hw hc h1 h2) 2 x =
        x * (9 - 4 * c * x) / (6 * (3 - c * x)) := by
  have hF : ∀ x ∈ Set.Icc 0 w, (quadraticDist c w hw hc h1 h2).F x = 3 * x - c * x ^ 2 := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, F_zero]; ring
    rcases hx.2.eq_or_lt with h' | h'
    · rw [h', h1]; exact F_eq_one _ le_rfl
    · exact ofCDF_F _ _ _ _ _ ⟨h, EReal.coe_lt_coe_iff.2 h'⟩
  refine ⟨rfl, hF, fun x hx => ?_, fun x hx => ?_⟩
  · rw [reverseHazardRate, hF x ⟨hx.1.le, hx.2.le⟩]
    congr 1
    exact ofCDF_f _ _ _ _ _ ⟨hx.1, EReal.coe_lt_coe_iff.2 hx.2⟩
  · have h3 : ∫ t in (0 : ℝ)..x, (quadraticDist c w hw hc h1 h2).F t =
        3 / 2 * x ^ 2 - c / 3 * x ^ 3 := by
      have h4 : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => 3 / 2 * t ^ 2 - c / 3 * t ^ 3)
          ((quadraticDist c w hw hc h1 h2).F t) t := by
        intro t ht
        rw [Set.uIcc_of_le hx.1.le] at ht
        rw [hF t ⟨ht.1, ht.2.trans hx.2⟩]
        exact (((hasDerivAt_id' t).fun_pow 2 |>.const_mul (3 / 2)).fun_sub
          (((hasDerivAt_id' t).fun_pow 3).const_mul (c / 3))).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4
        ((quadraticDist c w hw hc h1 h2).F_continuous.intervalIntegrable _ _)]
      ring
    have h5 := firstPriceBid_F_mul (quadraticDist c w hw hc h1 h2) (N := 2) le_rfl hx.1.le
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h5
    have hpos := (quadraticDist c w hw hc h1 h2).F_pos hx.1
    rw [h3] at h5
    rw [hF x ⟨hx.1.le, hx.2⟩] at h5 hpos
    refine mul_left_cancel₀ hpos.ne' (h5.trans ?_)
    have h6 : 0 < 3 - c * x := by
      have h7 : 3 * x - c * x ^ 2 = x * (3 - c * x) := by ring
      rw [h7] at hpos
      exact (mul_pos_iff_of_pos_left hx.1).1 hpos
    rw [mul_div_assoc', eq_div_iff (mul_ne_zero (by norm_num) h6.ne')]
    ring

/-- **Problem 2.3b** (Krishna, p. 25): first-order stochastic dominance is not sufficient for higher
bids. Let `F(x) = 3x - x²` on `[0, (3 - √5)/2]` and `F*(x) = 3x - 2x²` on `[0, 1/2]`. Both are
distribution functions and `F*` first-order stochastically dominates `F`, but `β*(x) < β(x)` for all
`x ∈ (0, ω]`, whatever the number of bidders. For two bidders `β(x) = x (9 - 4x) / (6 (3 - x))` and
`β*(x) = x (9 - 8x) / (6 (3 - 2x))`. -/
theorem problem_2_3_b : ∃ D Dstar : ValueDist,
    D.ω = (((3 - √5) / 2 : ℝ) : EReal) ∧ Dstar.ω = ((1 / 2 : ℝ) : EReal) ∧
      (∀ x ∈ Set.Icc 0 ((3 - √5) / 2), D.F x = 3 * x - x ^ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Dstar.F x = 3 * x - 2 * x ^ 2) ∧
      Dstar.FirstOrderDominates D ∧
      (∀ N, 2 ≤ N → ∀ x ∈ Set.Ioc 0 ((3 - √5) / 2),
        firstPriceBid Dstar N x < firstPriceBid D N x) ∧
      ∀ x ∈ Set.Ioc 0 ((3 - √5) / 2),
        firstPriceBid D 2 x = x * (9 - 4 * x) / (6 * (3 - x)) ∧
        firstPriceBid Dstar 2 x = x * (9 - 8 * x) / (6 * (3 - 2 * x)) := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  set w := (3 - √5) / 2 with hwdef
  have hw : 0 < w := by linarith
  have hw2 : w < 1 / 2 := by linarith
  have e1 : 3 * w - 1 * w ^ 2 = 1 := by rw [hwdef]; nlinarith
  have e2 : 2 * 1 * w < 3 := by linarith
  have e3 : (3 : ℝ) * (1 / 2) - 2 * (1 / 2) ^ 2 = 1 := by norm_num
  have e4 : (2 : ℝ) * 2 * (1 / 2) < 3 := by norm_num
  obtain ⟨a1, a2, a3, a4⟩ := quadraticDist_facts hw one_pos e1 e2
  obtain ⟨b1, b2, b3, b4⟩ := quadraticDist_facts (by norm_num : (0 : ℝ) < 1 / 2) two_pos e3 e4
  refine ⟨quadraticDist 1 w hw one_pos e1 e2,
    quadraticDist 2 (1 / 2) (by norm_num) two_pos e3 e4, a1, b1,
    fun x hx => by rw [a2 x hx, one_mul], b2, fun z => ?_, fun N hN x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt z 0 with h | h
    · rw [F_eq_zero _ h]; exact F_nonneg _ _
    rcases le_or_gt z w with h' | h'
    · rw [a2 z ⟨h.le, h'⟩, b2 z ⟨h.le, h'.trans hw2.le⟩]
      nlinarith [sq_nonneg z]
    · rw [(quadraticDist 1 w hw one_pos e1 e2).F_eq_one (EReal.coe_le_coe_iff.2 h'.le)]
      exact F_le_one _ _
  · refine (firstPriceBid_le_of_reverseHazardRate hN ⟨hx.1.le, ?_⟩ ⟨hx.1.le, ?_⟩).2 hx.1
      fun z hz => ?_
    · exact EReal.coe_le_coe_iff.2 (hx.2.trans hw2.le)
    · exact EReal.coe_le_coe_iff.2 hx.2
    · have hz1 : z < w := hz.2.trans_le hx.2
      rw [a3 z ⟨hz.1, hz1⟩, b3 z ⟨hz.1, hz1.trans hw2⟩]
      have h3 : 0 < 3 * z - 2 * z ^ 2 := by nlinarith [hz.1]
      have h4 : 0 < 3 * z - 1 * z ^ 2 := by nlinarith [hz.1]
      rw [div_lt_div_iff₀ h3 h4]
      nlinarith [hz.1, mul_pos hz.1 hz.1]
  · rw [a4 x hx, b4 x ⟨hx.1, hx.2.trans hw2.le⟩]
    constructor <;> ring

/-! ### Problem 2.4 -/

/-- The distribution with the distribution function `F(x)^k` for a real `k > 0`. -/
theorem exists_powerCDF (D : ValueDist) {k : ℝ} (hk : 0 < k) : ∃ E : ValueDist, E.ω = D.ω ∧
    (∀ x, 0 ≤ x → E.F x = D.F x ^ k) ∧
    ∀ x ∈ openSupport D.ω, E.f x = k * D.F x ^ (k - 1) * D.f x := by
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt (fun x => D.F x ^ k)
      (k * D.F x ^ (k - 1) * D.f x) x := fun x hx =>
    ((D.hasDerivAt_F hx).rpow_const (Or.inl (D.F_pos hx.1).ne')).congr_deriv (by ring)
  have hpos : ∀ x ∈ openSupport D.ω, 0 < k * D.F x ^ (k - 1) * D.f x := fun x hx =>
    mul_pos (mul_pos hk (Real.rpow_pos_of_pos (D.F_pos hx.1) _)) (D.f_pos_of_mem hx)
  have hcont : ContinuousOn (fun x => k * D.F x ^ (k - 1) * D.f x) (openSupport D.ω) :=
    (continuousOn_const.mul (D.F_continuous.continuousOn.rpow_const fun x hx =>
      Or.inl (D.F_pos hx.1).ne')).mul D.f_continuousOn
  have h0 : Tendsto (fun x => D.F x ^ k) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hk.le).tendsto 0).comp D.F_tendsto_zero
    rwa [Real.zero_rpow hk.ne'] at h
  have h1 : Tendsto (fun x => D.F x ^ k) (upperEnd D.ω) (𝓝 1) := by
    have h := ((Real.continuous_rpow_const hk.le).tendsto 1).comp D.F_tendsto_upperEnd
    rwa [Real.one_rpow] at h
  refine ⟨ofCDF D.ω D.ω_pos _ _ hd hpos hcont h0 h1, rfl, fun x hx => ?_,
    fun x hx => ofCDF_f hd hpos hcont h0 h1 hx⟩
  rcases hx.eq_or_lt with h | h
  · rw [← h, F_zero, D.F_zero, Real.zero_rpow hk.ne']
  rcases lt_or_ge (x : EReal) D.ω with h' | h'
  · exact ofCDF_F hd hpos hcont h0 h1 ⟨h, h'⟩
  · rw [F_eq_one _ (show (ofCDF D.ω D.ω_pos _ _ hd hpos hcont h0 h1).ω ≤ x from h'),
      D.F_eq_one h', Real.one_rpow]

variable (ι) in
/-- The auction of **Problem 2.4** (Krishna, p. 25): the highest bidder wins and pays
`α b_i + (1 - α) max_{j ≠ i} b_j`. A negative bid means staying out, so negative rival bids do not
reduce the payment. -/
noncomputable def mixedAuction (α : ℝ) : Format ι where
  reserve := 0
  payWin b i := α * b i + (1 - α) * max 0 (highestRival b i)
  payLose _ _ := 0

/-- The equilibrium strategy of Problem 2.4: `β(x) = x - ∫₀ˣ (F(y)/F(x))^{(N-1)/α} dy`. -/
noncomputable def mixedBid (D : ValueDist) (N : ℕ) (α x : ℝ) : ℝ :=
  x - ∫ y in (0 : ℝ)..x, (D.F y / D.F x) ^ (((N : ℝ) - 1) / α)

/-- The strategy is a conditional expectation: `β(x) = E[Z | Z < x]`, where `Z` has the distribution
function `F^{(N-1)/α}`. -/
theorem mixedBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ E : ValueDist, E.ω = D.ω ∧ (∀ x, 0 ≤ x → E.F x = D.F x ^ (((N : ℝ) - 1) / α)) ∧
      (∀ x ∈ openSupport D.ω, E.f x =
        ((N : ℝ) - 1) / α * D.F x ^ (((N : ℝ) - 1) / α - 1) * D.f x) ∧
      ∀ x, 0 ≤ x → mixedBid D N α x = firstPriceBid E 2 x := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk : 0 < ((N : ℝ) - 1) / α := div_pos (by linarith) hα
  obtain ⟨E, h1, h2, h3⟩ := exists_powerCDF D hk
  refine ⟨E, h1, h2, h3, fun x hx => ?_⟩
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_nonpos _ le_rfl le_rfl]; simp [mixedBid]
  · rw [firstPriceBid_eq_sub E le_rfl h, mixedBid]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx] at hy
    simp only [show 2 - 1 = 1 from rfl, pow_one]
    rw [h2 y hy.1, h2 x hx, Real.div_rpow (D.F_nonneg y) (D.F_nonneg x)]

/-- The expected payment: `α G(z) β(z) + (1 - α) ∫₀ᶻ β(y) g(y) dy = ∫₀ᶻ y g(y) dy`. -/
theorem mixedBid_payment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    α * (D.F z ^ (N - 1) * mixedBid D N α z) +
        (1 - α) * ∫ y in (0 : ℝ)..z, mixedBid D N α y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, y * highestPDF D (N - 1) y := by
  obtain ⟨E, hω, hF, hf, hb⟩ := mixedBid_eq D hN hα
  have hβc := firstPriceBid_continuous E (N := 2) le_rfl
  have hgi : Integrable (highestPDF D (N - 1)) := (highestPDF_integrable D (by omega)).1
  have hcongr : ∫ y in (0 : ℝ)..z, mixedBid D N α y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, firstPriceBid E 2 y * highestPDF D (N - 1) y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hz.1] at hy
    simp only [hb y hy.1]
  rw [hcongr, hb z hz.1]
  have i1 : ∀ a b, IntervalIntegrable (fun y => firstPriceBid E 2 y * highestPDF D (N - 1) y)
      volume a b := fun a b => (hgi.intervalIntegrable).continuousOn_mul hβc.continuousOn
  have i2 := intervalIntegrable_id_mul_highestPDF D hN
  set φ : ℝ → ℝ := fun t => α * (D.F t ^ (N - 1) * firstPriceBid E 2 t) +
    (1 - α) * (∫ y in (0 : ℝ)..t, firstPriceBid E 2 y * highestPDF D (N - 1) y) -
      ∫ y in (0 : ℝ)..t, y * highestPDF D (N - 1) y with hφ
  have hφc : Continuous φ :=
    ((continuous_const.mul ((D.F_continuous.pow _).mul hβc)).add (continuous_const.mul
      (intervalIntegral.continuous_primitive i1 0))).sub
        (intervalIntegral.continuous_primitive i2 0)
  have hd : ∀ t ∈ Set.Ioo 0 z, HasDerivAt φ 0 t := by
    intro t ht
    have htS : t ∈ openSupport D.ω := ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans_le hz.2⟩
    have hgc : ContinuousAt (highestPDF D (N - 1)) t :=
      (continuousAt_const.mul (D.F_continuous.continuousAt.pow _)).mul
        (D.f_continuousOn.continuousAt ((isOpen_openSupport D.ω).mem_nhds htS))
    have h1 := (firstPriceBid_hasDerivAt E (N := 2) le_rfl (x := t) (by rw [hω]; exact htS)).1
    have h2 := hasDerivAt_F_pow D (N - 1) htS
    have h3 := intervalIntegral.integral_hasDerivAt_right (i1 0 t)
      ((hβc.measurable.mul (measurable_highestPDF D _)).aestronglyMeasurable
        |>.stronglyMeasurableAtFilter) (hβc.continuousAt.mul hgc)
    have h4 := intervalIntegral.integral_hasDerivAt_right (i2 0 t)
      ((measurable_id.mul (measurable_highestPDF D _)).aestronglyMeasurable
        |>.stronglyMeasurableAtFilter) (continuousAt_id.mul hgc)
    refine ((((h2.fun_mul h1).const_mul α).fun_add (h3.const_mul (1 - α))).fun_sub
      h4).congr_deriv ?_
    have hFt := D.F_pos ht.1
    have hFk : 0 < D.F t ^ (((N : ℝ) - 1) / α) := Real.rpow_pos_of_pos hFt _
    have h5 : highestPDF E (2 - 1) t / E.F t ^ (2 - 1) =
        ((N : ℝ) - 1) / α * D.f t / D.F t := by
      simp only [highestPDF, show 2 - 1 = 1 from rfl, pow_one, Nat.sub_self, pow_zero, Nat.cast_one]
      rw [hf t htS, hF t ht.1.le, Real.rpow_sub_one hFt.ne']
      field_simp
    have h6 : highestPDF E (2 - 1) t * (t - firstPriceBid E 2 t) / E.F t ^ (2 - 1) =
        ((N : ℝ) - 1) / α * D.f t / D.F t * (t - firstPriceBid E 2 t) := by
      rw [← h5]; ring
    have h7 : highestPDF D (N - 1) t = ((N : ℝ) - 1) * D.F t ^ (N - 1) / D.F t * D.f t := by
      have h8 : D.F t ^ (N - 1) = D.F t ^ (N - 1 - 1) * D.F t := by
        rw [← pow_succ]; congr 1; omega
      rw [highestPDF, h8, Nat.cast_sub (by omega)]
      field_simp
      norm_num [mul_comm]
    rw [h6, h7]
    field_simp
    ring
  have h0 : φ 0 = 0 := by
    simp [hφ, firstPriceBid_of_nonpos E (N := 2) le_rfl (le_refl (0 : ℝ))]
  have h1 : MonotoneOn φ (Set.Icc 0 z) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hφc.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [interior_Icc] at ht; rw [(hd t ht).deriv]
  have h2 : AntitoneOn φ (Set.Icc 0 z) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 z) hφc.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [interior_Icc] at ht; rw [(hd t ht).deriv]
  have h3 : φ z = 0 := le_antisymm
    ((h2 ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1).trans h0.le)
    (h0.ge.trans (h1 ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1))
  simp only [hφ] at h3
  linarith

/-- **Problem 2.4** (Krishna, p. 25): the strategy `β(x) = x - ∫₀ˣ (F(y)/F(x))^{(N-1)/α} dy` is a
symmetric equilibrium of the mixture of a first-price and a second-price auction with weight
`α ∈ (0, 1]`. It is strictly increasing, `0 < β(x) < x` for `x > 0`, and for `α = 1` it is the
strategy (2.4) of the first-price auction. The expected payments are the same as in the first-price
and in the second-price auction. -/
theorem problem_2_4 [Nontrivial ι] (D : ValueDist) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (mixedAuction ι α).IsSymmetricEq D (mixedBid D (Fintype.card ι) α) ∧
      StrictMonoOn (mixedBid D (Fintype.card ι) α) (closedSupport D.ω) ∧
      (∀ x, 0 < x → mixedBid D (Fintype.card ι) α x ∈ Set.Ioo 0 x) ∧
      (∀ x, 0 < x → mixedBid D (Fintype.card ι) 1 x = firstPriceBid D (Fintype.card ι) x) ∧
      ∀ i, ∀ x ∈ closedSupport D.ω, (mixedAuction ι α).interimPayment (fun _ => D.law)
        (fun _ => mixedBid D (Fintype.card ι) α) i (mixedBid D (Fintype.card ι) α x) =
          (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨E, hω, -, -, hb⟩ := mixedBid_eq D hN hα
  set β := mixedBid D (Fintype.card ι) α with hβdef
  have hβ : StrictMonoOn β (closedSupport D.ω) := by
    have h := firstPriceBid_strictMonoOn E (N := 2) le_rfl
    rw [hω] at h
    intro x hx y hy hxy
    rw [hb x hx.1, hb y hy.1]
    exact h hx hy hxy
  have hβ0 : ∀ x, 0 ≤ x → 0 ≤ β x := fun x hx => by
    rw [hb x hx]; exact firstPriceBid_nonneg E le_rfl x
  have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
  have hA : (mixedAuction ι α).IsMeasurable :=
    ⟨fun i => by
      have h : Measurable fun b : ι → ℝ => highestRival b i := measurable_highestRival i
      change Measurable fun b : ι → ℝ => α * b i + (1 - α) * max 0 (highestRival b i)
      fun_prop,
      fun _ => measurable_const⟩
  have hpayment : ∀ (b : ι → ℝ) i, (mixedAuction ι α).payment b i =
      winProb 0 b i * (α * b i + (1 - α) * max 0 (highestRival b i)) := fun b i => by
    simp only [Format.payment, mixedAuction, mul_zero, add_zero]
  have hbound : ∀ (b : ι → ℝ) i, 0 ≤ (mixedAuction ι α).payment b i ∧
      (mixedAuction ι α).payment b i ≤ |b i| := by
    intro b i
    rw [hpayment]
    by_cases h : i ∈ winners 0 b
    · have h1 := highestRival_le_of_mem_winners h
      have h3 := reserve_le_of_mem_winners h
      have hm : 0 ≤ max 0 (highestRival b i) := le_max_left _ _
      have hm' : max 0 (highestRival b i) ≤ b i := max_le h3 h1
      have h4 : 0 ≤ α * b i + (1 - α) * max 0 (highestRival b i) :=
        add_nonneg (mul_nonneg hα.le h3) (mul_nonneg (by linarith) hm)
      refine ⟨mul_nonneg (winProb_nonneg _ _ _) h4, ?_⟩
      rw [abs_of_nonneg h3]
      exact (mul_le_of_le_one_left h4 (winProb_le_one _ _ _)).trans (by nlinarith)
    · rw [winProb_of_notMem h, zero_mul]
      exact ⟨le_rfl, abs_nonneg _⟩
  have hint : ∀ i b, Integrable (fun y : ι → ℝ => (mixedAuction ι α).payment
      (Function.update (fun j => β (y j)) i b) i) (Measure.pi fun _ : ι => D.law) := fun i b =>
    Format.integrable_payment hA (fun _ => hβm) i b (C := |b|) fun a ha => by
      rw [abs_of_nonneg (hbound a i).1, ← ha]; exact (hbound a i).2
  have hpay : ∀ i, ∀ z ∈ closedSupport D.ω, (mixedAuction ι α).interimPayment (fun _ => D.law)
      (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) 0 z := by
    intro i z hz
    obtain ⟨E', hω', -, -, hb'⟩ := mixedBid_eq D hN hα
    have hψm : Measurable fun t => α * β z + (1 - α) * max 0 (firstPriceBid E 2 t) :=
      measurable_const.add ((measurable_const.max
        (firstPriceBid_continuous E le_rfl).measurable).const_mul (1 - α))
    have h := integral_winProb_mul (ρ := 0) (D := D) hβ i hz (hβ0 z hz.1) hψm
    have h1 : (mixedAuction ι α).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        ∫ y, winProb 0 (Function.update (fun j => β (y j)) i (β z)) i *
          (α * β z + (1 - α) * max 0 (firstPriceBid E 2 (highestRival y i)))
            ∂(Measure.pi fun _ : ι => D.law) := by
      refine integral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
      beta_reduce
      rw [hpayment, highestRival_update, Function.update_self,
        highestRival_comp hβ.monotoneOn (fun j => openSupport_subset_closedSupport _ (hy j)) i]
      obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
      rw [hb (highestRival y i) (by rw [hj]; exact (hy j).1.le)]
    have hgi : Integrable (highestPDF D (Fintype.card ι - 1)) :=
      (highestPDF_integrable D (by omega)).1
    have h2 : ∫ y in (0 : ℝ)..z, (α * β z + (1 - α) * max 0 (firstPriceBid E 2 y)) *
        highestPDF D (Fintype.card ι - 1) y =
        ∫ y in (0 : ℝ)..z, (α * β z * highestPDF D (Fintype.card ι - 1) y +
          (1 - α) * (β y * highestPDF D (Fintype.card ι - 1) y)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hz.1] at hy
      rw [max_eq_right (firstPriceBid_nonneg E le_rfl y), hb y hy.1]
      ring
    have i1 : IntervalIntegrable (fun y => β y * highestPDF D (Fintype.card ι - 1) y)
        volume 0 z := by
      refine ((hgi.intervalIntegrable (a := 0) (b := z)).continuousOn_mul
        (firstPriceBid_continuous E (N := 2) le_rfl).continuousOn).congr_uIoo fun y hy => ?_
      rw [Set.uIoo_of_le hz.1] at hy
      beta_reduce
      rw [hb y hy.1.le]
    have h3 : ∫ y in (0 : ℝ)..z, highestPDF D (Fintype.card ι - 1) y =
        D.F z ^ (Fintype.card ι - 1) := by
      have h4 := (highestDist D (Fintype.card ι - 1) (by omega)).F_eq_integral z
      rw [highestDist_F] at h4
      exact h4.symm
    rw [h1, h, h2, intervalIntegral.integral_add (hgi.intervalIntegrable.const_mul _)
      (i1.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h3, thresholdPayment, zero_mul, zero_add, ← mixedBid_payment D hN hα hz]
    ring
  refine ⟨isSymmetricEq_of_threshold hA le_rfl hβ (fun i x b => ?_) (fun i b hb' => ?_)
    (fun i a b ha hab => ?_) (fun i b _ => ?_) (fun z hz h => absurd h (not_lt.2 hz.1))
    (fun z hz _ => ⟨hβ0 z hz.1, fun i => hpay i z hz⟩)
    fun h => Or.inr ⟨hβ0 0 le_rfl, fun i => hpay i 0 h⟩, hβ, fun x hx => ?_, fun x hx => ?_,
    fun i x hx => ?_⟩
  · exact Format.interimPayoff_eq (fun _ => hβm) (hint i b) x
  · have h : ∀ y : ι → ℝ, (mixedAuction ι α).payment
        (Function.update (fun j => β (y j)) i b) i = 0 := fun y => by
      rw [hpayment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]
  · have ha' : (0 : ℝ) ≤ a := ha
    refine integral_mono (hint i a) (hint i b) fun y => ?_
    beta_reduce
    rw [hpayment, hpayment, highestRival_update, highestRival_update, Function.update_self,
      Function.update_self]
    have hm : 0 ≤ (1 - α) * max 0 (highestRival (fun j => β (y j)) i) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    exact mul_le_mul (winProb_mono_own 0 _ i hab)
      (add_le_add (mul_le_mul_of_nonneg_left hab hα.le) le_rfl)
      (add_nonneg (mul_nonneg hα.le ha') hm) (winProb_nonneg _ _ _)
  · rw [zero_mul]; exact integral_nonneg fun y => (hbound _ i).1
  · rw [hb x hx.le]; exact firstPriceBid_mem_Ioo E le_rfl hx
  · rw [firstPriceBid_eq_sub D hN hx, mixedBid]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← div_pow, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one, div_one]
  · rw [hpay i x hx]
    exact ((equation_2_9 D i le_rfl hx).1 hx.1).symm

end Krishna.PrivateValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 2.5: resale after a first-price auction

Krishna, *Auction Theory*, pp. 25-26. Two bidders take part in a first-price auction. Then both bids
are announced, and the winner may offer the object to the loser at a price of his choice, which the
loser accepts or rejects.

* `ResalePlan`, `resaleGame`: the game. A plan consists of a bid, an offer (or no offer) for each
  possible losing bid, and a decision for each possible winning bid and offer.
* `resaleOffer`, `resaleOffer_optimal`, `accept_optimal`: the winner infers the loser's value `y`
  from his bid `β(y)` and offers the object at the price `y` if that is above his own value. This is
  optimal after all bids, his own deviations included, and so is accepting exactly the prices that
  do not exceed one's value.
* `problem_2_5`: bidding `β` and continuing in this way is an equilibrium: no plan gains, whatever
  the bid, the offers and the acceptance decisions. `problem_2_5_general` allows for any offers that
  are not below the winner's own value, and `problem_2_5_offers_matter` shows that this restriction
  is needed.
* `problem_2_5_overbid`: overbidding followed by optimal resale yields exactly the equilibrium
  payoff.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

/-! ### The game -/

/-- A complete plan of a bidder: his bid, the price at which he offers the object to the loser after
winning (`none`: no offer) as a function of the losing bid, and whether he accepts an offer after
losing, as a function of the winning bid and the price. -/
structure ResalePlan where
  bid : ℝ
  offer : ℝ → Option ℝ
  accept : ℝ → ℝ → Prop

open Classical in
/-- The price at which the object is resold if `s` is the plan of the winner and `t` that of the
loser; `none` if it is not resold. -/
noncomputable def resalePrice (s t : ResalePlan) : Option ℝ :=
  (s.offer t.bid).filter fun p => t.accept s.bid p

/-- The payoff of a bidder with value `v` who wins with the plan `s` against the plan `t`: he pays
his bid, and gets the resale price or the value of the object. -/
noncomputable def winnerPayoff (s t : ResalePlan) (v : ℝ) : ℝ :=
  (resalePrice s t).getD v - s.bid

/-- The payoff of a bidder with value `v` who loses with the plan `s` against the plan `t`. -/
noncomputable def loserPayoff (s t : ResalePlan) (v : ℝ) : ℝ :=
  (resalePrice t s).elim 0 fun p => v - p

/-- The payoff of bidder `i` with value `v` at the plans `a`. Ties are broken by a fair coin, and
negative bids do not win. -/
noncomputable def resalePayoff (a : Fin 2 → ResalePlan) (i : Fin 2) (v : ℝ) : ℝ :=
  winProb 0 (fun k => (a k).bid) i * winnerPayoff (a i) (a i.rev) v +
    winProb 0 (fun k => (a k).bid) i.rev * loserPayoff (a i) (a i.rev) v

/-- The two-bidder first-price auction with resale of **Problem 2.5** (Krishna, pp. 25-26). -/
noncomputable def resaleGame (D : ValueDist) :
    IncompleteGame (fun _ : Fin 2 => ResalePlan) (fun _ : Fin 2 => ℝ) where
  signals := iidSignals (Fin 2) D
  payoff i a x := resalePayoff a i (x i)

/-! ### The resale stage -/

/-- The value of a bidder who bids `b`, as inferred from the strategy `β`: the `y` with `β(y) = b`.
After a bid that nobody would make it is some value in the support. -/
noncomputable def inferredValue (D : ValueDist) (b : ℝ) : ℝ :=
  Function.invFunOn (firstPriceBid D 2) (closedSupport D.ω) b

theorem inferredValue_bid (D : ValueDist) {y : ℝ} (hy : y ∈ closedSupport D.ω) :
    inferredValue D (firstPriceBid D 2 y) = y :=
  (firstPriceBid_strictMonoOn D le_rfl).injOn.leftInvOn_invFunOn hy

open Classical in
/-- The offer of a winner with value `v` after the losing bid `b`: he asks for the value of the
loser if that is above his own value, and keeps the object otherwise. -/
noncomputable def resaleOffer (D : ValueDist) (v b : ℝ) : Option ℝ :=
  if v < inferredValue D b then some (inferredValue D b) else none

open Classical in
/-- The value to a winner with value `v` of the offer `q`, if the loser has value `y` and accepts
the prices that do not exceed his value. -/
noncomputable def offerValue (v y : ℝ) (q : Option ℝ) : ℝ := (q.filter fun p => p ≤ y).getD v

/-- No offer yields the winner more than `max{v, y}`, and the offer `y`, made if `y > v`, yields
exactly this. So `resaleOffer` is optimal given the inferred value, after every pair of bids. -/
theorem resaleOffer_optimal (D : ValueDist) (v b : ℝ) :
    offerValue v (inferredValue D b) (resaleOffer D v b) = max v (inferredValue D b) ∧
      ∀ q, offerValue v (inferredValue D b) q ≤
        offerValue v (inferredValue D b) (resaleOffer D v b) := by
  have h1 : offerValue v (inferredValue D b) (resaleOffer D v b) =
      max v (inferredValue D b) := by
    unfold offerValue resaleOffer
    split_ifs with h
    · simp [Option.filter, max_eq_right h.le]
    · simp [max_eq_left (not_lt.1 h)]
  refine ⟨h1, fun q => ?_⟩
  rw [h1]
  unfold offerValue
  rcases q with _ | p
  · simp
  · by_cases h : p ≤ inferredValue D b
    · simp [Option.filter, h]
    · simp [Option.filter, h]

/-- Accepting the price `p` yields a loser with value `v` the payoff `v - p`, rejecting it `0`. So
it is optimal to accept exactly the prices `p ≤ v`. -/
theorem accept_optimal (v p : ℝ) : (p ≤ v → 0 ≤ v - p) ∧ (¬ p ≤ v → v - p ≤ 0) :=
  ⟨fun h => by linarith, fun h => by linarith [not_le.1 h]⟩

/-- The strategy: bid `β(v)`, make the offers `o v`, accept the prices that do not exceed `v`. -/
noncomputable def resaleStrategy (D : ValueDist) (o : ℝ → ℝ → Option ℝ) (v : ℝ) : ResalePlan where
  bid := firstPriceBid D 2 v
  offer := o v
  accept _ p := p ≤ v

/-! ### Payoffs against the strategy -/

/-- Winning against a rival with value `y` yields at most `max{v, y} - b`. -/
theorem winnerPayoff_le (D : ValueDist) (o : ℝ → ℝ → Option ℝ) (s : ResalePlan) (v y : ℝ) :
    winnerPayoff s (resaleStrategy D o y) v ≤ max v y - s.bid := by
  unfold winnerPayoff resalePrice resaleStrategy
  refine sub_le_sub_right ?_ _
  rcases s.offer (firstPriceBid D 2 y) with _ | p
  · simp
  · by_cases h : p ≤ y
    · simp [Option.filter, h]
    · simp [Option.filter, h]

/-- Losing against a rival with value `y`, who never offers the object below his own value, yields
at most `(v - y)⁺`. -/
theorem loserPayoff_le (D : ValueDist) {o : ℝ → ℝ → Option ℝ} (ho : ∀ v b p, o v b = some p → v ≤ p)
    (s : ResalePlan) (v y : ℝ) : loserPayoff s (resaleStrategy D o y) v ≤ max (v - y) 0 := by
  classical
  change ((o y s.bid).filter fun p => s.accept (firstPriceBid D 2 y) p).elim 0 (fun p => v - p) ≤ _
  rcases h : o y s.bid with _ | p
  · simp
  · have h1 := ho _ _ _ h
    by_cases h2 : s.accept (firstPriceBid D 2 y) p
    · simp only [Option.filter, h2, decide_true, ↓reduceIte, Option.elim]
      exact (by linarith : v - p ≤ v - y).trans (le_max_left _ _)
    · simp [Option.filter, h2]

/-- Facts about the two bidders. -/
theorem fin_two_rev (i : Fin 2) : i.rev ≠ i ∧ ∀ k, k ≠ i → k = i.rev := by
  revert i; decide

/-- Who wins, for two bidders. -/
theorem winProb_two (b : Fin 2 → ℝ) (i : Fin 2) :
    (0 ≤ b i → b i.rev < b i → winProb 0 b i = 1 ∧ winProb 0 b i.rev = 0) ∧
      (0 ≤ b i.rev → b i < b i.rev → winProb 0 b i = 0 ∧ winProb 0 b i.rev = 1) := by
  obtain ⟨-, h2⟩ := fin_two_rev i
  refine ⟨fun h h' => ⟨winProb_of_forall_lt h fun k hk => by rwa [h2 k hk], winProb_of_lt h'⟩,
    fun h h' => ⟨winProb_of_lt h', winProb_of_forall_lt h fun k hk => ?_⟩⟩
  have : k = i := by
    by_contra h3
    exact hk (h2 k h3)
  rwa [this]

/-- The payoff of the plan `s` of a bidder with value `v` against the strategy. -/
theorem resalePayoff_update {D : ValueDist} (o : ℝ → ℝ → Option ℝ) (x : Fin 2 → ℝ) (i : Fin 2)
    (s : ResalePlan) (v : ℝ) :
    resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
      winProb 0 (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i *
          winnerPayoff s (resaleStrategy D o (x i.rev)) v +
        winProb 0 (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i.rev *
          loserPayoff s (resaleStrategy D o (x i.rev)) v := by
  have h1 := (fin_two_rev i).1
  have h2 : (fun k => (Function.update (playAt (fun _ => resaleStrategy D o) x) i s k).bid) =
      Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [Function.update_of_ne h, playAt, resaleStrategy]
  unfold resalePayoff
  rw [h2, Function.update_self, Function.update_of_ne h1]
  rfl

/-- The payoffs against a rival with value `y`: if the bid is above `β(y)`, and if it is below. -/
theorem resalePayoff_cases {D : ValueDist} {o : ℝ → ℝ → Option ℝ} (x : Fin 2 → ℝ) (i : Fin 2)
    (s : ResalePlan) (v : ℝ) :
    (firstPriceBid D 2 (x i.rev) < s.bid →
        resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
          winnerPayoff s (resaleStrategy D o (x i.rev)) v) ∧
      (s.bid < firstPriceBid D 2 (x i.rev) →
        resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
          loserPayoff s (resaleStrategy D o (x i.rev)) v) := by
  have h1 := (fin_two_rev i).1
  have h0 := firstPriceBid_nonneg D (N := 2) le_rfl (x i.rev)
  obtain ⟨h3, h4⟩ := winProb_two (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i
  rw [Function.update_self, Function.update_of_ne h1] at h3 h4
  rw [resalePayoff_update]
  constructor
  · intro h
    obtain ⟨h5, h6⟩ := h3 (h0.trans h.le) h
    rw [h5, h6]; ring
  · intro h
    obtain ⟨h5, h6⟩ := h4 h0 h
    rw [h5, h6]; ring

/-! ### Expectations over the value of the rival -/

/-- The interim payoff in terms of the value `y` of the rival. Plans whose payoffs are not
integrable have the interim payoff `0` by convention. -/
theorem resale_interim {D : ValueDist} {o : ℝ → ℝ → Option ℝ} (i : Fin 2) (v : ℝ)
    (s : ResalePlan) {g : ℝ → ℝ} (hg : Integrable g D.law) :
    ((∀ x : Fin 2 → ℝ, x i.rev ∈ openSupport D.ω →
        firstPriceBid D 2 (x i.rev) ≠ s.bid →
          resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v ≤
            g (x i.rev)) →
        (resaleGame D).interim (fun _ => resaleStrategy D o) i v s ≤ max (∫ y, g y ∂D.law) 0) ∧
      ((∀ x : Fin 2 → ℝ, x i.rev ∈ openSupport D.ω → firstPriceBid D 2 (x i.rev) ≠ s.bid →
          resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
            g (x i.rev)) →
        (resaleGame D).interim (fun _ => resaleStrategy D o) i v s = ∫ y, g y ∂D.law) := by
  have := D.isProbabilityMeasure_law
  have hmp : MeasurePreserving (fun x : Fin 2 → ℝ => x i.rev) ((resaleGame D).post i v) D.law :=
    Format.measurePreserving_indepPost_ne (μ := fun _ : Fin 2 => D.law) (fin_two_rev i).1 v
  have hown : ∀ᵐ x ∂((resaleGame D).post i v), x i = v := ((resaleGame D).post_spec i).own v
  have hg' : Integrable (fun x : Fin 2 → ℝ => g (x i.rev)) ((resaleGame D).post i v) :=
    hmp.integrable_comp_of_integrable hg
  have hint : ∫ x, g (x i.rev) ∂((resaleGame D).post i v) = ∫ y, g y ∂D.law := by
    have h1 := integral_map (μ := (resaleGame D).post i v) (f := g) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    rw [← h1, hmp.map_eq]
  have hgood : ∀ᵐ x ∂((resaleGame D).post i v), x i.rev ∈ openSupport D.ω ∧
      firstPriceBid D 2 (x i.rev) ≠ s.bid := by
    have h1 : ∀ᵐ y ∂D.law, y ∈ openSupport D.ω ∧ firstPriceBid D 2 y ≠ s.bid := by
      refine D.ae_mem_openSupport.and (ae_iff.2 ?_)
      simpa using law_eq_zero_of_strictMonoOn (firstPriceBid_strictMonoOn D le_rfl) s.bid
    exact hmp.quasiMeasurePreserving.ae h1
  constructor
  · intro h
    rw [← hint]
    unfold IncompleteGame.interim
    by_cases hi : Integrable ((resaleGame D).devPayoff (fun _ => resaleStrategy D o) i s)
        ((resaleGame D).post i v)
    · refine (integral_mono_ae hi hg' ?_).trans (le_max_left _ _)
      filter_upwards [hown, hgood] with x h1 h2
      change resalePayoff _ i (x i) ≤ _
      rw [h1]
      exact h x h2.1 h2.2
    · rw [integral_undef hi]
      exact le_max_right _ _
  · intro h
    rw [← hint]
    refine integral_congr_ae ?_
    filter_upwards [hown, hgood] with x h1 h2
    change resalePayoff _ i (x i) = _
    rw [h1]
    exact h x h2.1 h2.2

/-- `F(z) β(z) = E[Y; Y < z]`: a bidder who bids `β(z)` and resells to every loser at the loser's
value breaks even. -/
theorem bid_breakeven (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) :
    D.F z * firstPriceBid D 2 z = ∫ t in Set.Iio z, t ∂D.law ∧
      IntegrableOn (fun t => t) (Set.Iio z) D.law ∧
      ∫ y, (Set.Iio z).indicator (fun y => y - firstPriceBid D 2 z) y ∂D.law = 0 := by
  have := D.isProbabilityMeasure_law
  have hi : IntegrableOn (fun t => t) (Set.Iio z) D.law := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable z ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae D.ae_mem_openSupport]
      with t ht ht'
    rw [Real.norm_eq_abs, abs_of_pos ht'.1]
    exact le_of_lt ht
  have h1 : D.F z * firstPriceBid D 2 z = ∫ t in Set.Iio z, t ∂D.law := by
    rcases hz.eq_or_lt with h | h
    · subst h
      rw [D.F_zero, zero_mul]
      refine (setIntegral_measure_zero _ ?_).symm
      have h2 := D.law_real_Iio 0
      rw [D.F_zero] at h2
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2
    · have h2 := condMean_mul_eq_setIntegral (highestDist D 1 le_rfl) h
      rw [highestDist_one_law, highestDist_F, pow_one] at h2
      rw [← h2, firstPriceBid_eq_condMean D (N := 2) le_rfl]
  refine ⟨h1, hi, ?_⟩
  rw [integral_indicator measurableSet_Iio, integral_sub hi (integrable_const _).integrableOn,
    setIntegral_const, D.law_real_Iio, smul_eq_mul, h1, sub_self]

/-- A bid above all equilibrium bids is at least the mean of the values. -/
theorem mean_le_of_forall_lt {D : ValueDist} {b : ℝ}
    (h : ∀ y ∈ openSupport D.ω, firstPriceBid D 2 y < b) :
    Integrable (fun y => y) D.law ∧ ∫ y, y ∂D.law ≤ b := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨u, hu, hulim⟩ := exists_seq_upperEnd D.ω_pos hc.2
  have hac : D.law ≪ volume.restrict (openSupport D.ω) := by
    have h1 : D.law.restrict (openSupport D.ω) = D.law :=
      Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport
    rw [← h1]
    exact (withDensity_absolutelyContinuous _ _).restrict _
  have hcov : AECover D.law atTop fun n => Set.Ioc (0 : ℝ) (u n) :=
    (aecover_openSupport tendsto_const_nhds hulim).mono_ac hac
  have huS : ∀ n, u n ∈ openSupport D.ω := fun n => ⟨hc.1.trans (hu n).1, (hu n).2⟩
  have hi : ∀ n, IntegrableOn (fun t => t) (Set.Ioc 0 (u n)) D.law := fun n =>
    ((bid_breakeven D (huS n).1.le).2.1.congr_set_ae Iio_ae_eq_Iic.symm).mono_set
      Set.Ioc_subset_Iic_self
  have hbd : ∀ n, ∫ t in Set.Ioc 0 (u n), t ∂D.law ≤ b := by
    intro n
    obtain ⟨h1, h2, -⟩ := bid_breakeven D (huS n).1.le
    have h3 : ∫ t in Set.Ioc 0 (u n), t ∂D.law = ∫ t in Set.Iio (u n), t ∂D.law := by
      refine setIntegral_congr_set ?_
      filter_upwards [D.ae_mem_openSupport, (Iio_ae_eq_Iic (μ := D.law) (a := u n)).mem_iff]
        with t ht ht'
      exact propext ⟨fun h => ht'.2 h.2, fun h => ⟨ht.1, le_of_lt h⟩⟩
    rw [h3, ← h1]
    exact (mul_le_of_le_one_left (firstPriceBid_nonneg D le_rfl _) (D.F_le_one _)).trans
      (h _ (huS n)).le
  have hI := hcov.integrable_of_integral_bounded_of_nonneg_ae b hi
    (D.ae_mem_openSupport.mono fun t ht => ht.1.le) (Eventually.of_forall hbd)
  exact ⟨hI, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hI) hbd⟩

/-! ### Equilibrium -/

theorem integrable_posPart (D : ValueDist) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun y => max (v - y) 0) D.law ∧ 0 ≤ ∫ y, max (v - y) 0 ∂D.law ∧
      ∫ y, max (v - y) 0 ∂D.law = D.F v * (v - firstPriceBid D 2 v) := by
  have := D.isProbabilityMeasure_law
  have hi : Integrable (fun y => max (v - y) 0) D.law := by
    refine Integrable.of_bound (by fun_prop) v (D.ae_mem_openSupport.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hy.1]) hv
  refine ⟨hi, integral_nonneg fun y => le_max_right _ _, ?_⟩
  obtain ⟨h1, h2, -⟩ := bid_breakeven D hv
  have h3 : (fun y => max (v - y) 0) = (Set.Iio v).indicator fun y => v - y := by
    funext y
    by_cases hy : y < v
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hy), max_eq_left (by linarith)]
    · rw [Set.indicator_of_notMem (by simpa using hy), max_eq_right (by linarith [not_lt.1 hy])]
  rw [h3, integral_indicator measurableSet_Iio,
    integral_sub (integrable_const _).integrableOn h2, setIntegral_const, D.law_real_Iio,
    smul_eq_mul, ← h1]
  ring

/-- If no offer is accepted on the path of play, the interim payoff is that of the first-price
auction without resale, `F(v) (v - β(v)) = ∫₀ᵛ F`. -/
theorem resale_payoff_eq {D : ValueDist} {o : ℝ → ℝ → Option ℝ}
    (hno : ∀ v y p, y ∈ openSupport D.ω → v ∈ closedSupport D.ω → y < v →
      o v (firstPriceBid D 2 y) = some p → y < p)
    (hno' : ∀ v y p, y ∈ openSupport D.ω → v ∈ closedSupport D.ω → v < y →
      o y (firstPriceBid D 2 v) = some p → v < p)
    (i : Fin 2) {v : ℝ} (hv : v ∈ closedSupport D.ω) :
    (resaleGame D).interim (fun _ => resaleStrategy D o) i v (resaleStrategy D o v) =
        D.F v * (v - firstPriceBid D 2 v) ∧
      D.F v * (v - firstPriceBid D 2 v) = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  constructor
  · have hi : Integrable ((Set.Iio v).indicator fun _ => v - firstPriceBid D 2 v) D.law :=
      (integrable_const _).indicator measurableSet_Iio
    rw [(resale_interim i v _ hi).2 fun x hx hne => ?_, integral_indicator measurableSet_Iio,
      setIntegral_const, D.law_real_Iio, smul_eq_mul]
    set y := x i.rev
    have hyS := openSupport_subset_closedSupport _ hx
    obtain ⟨h1, h2⟩ := resalePayoff_cases (o := o) x i (resaleStrategy D o v) v
    classical
    rcases lt_trichotomy y v with h | h | h
    · rw [h1 (hβ hyS hv h), Set.indicator_of_mem (Set.mem_Iio.2 h)]
      change ((o v (firstPriceBid D 2 y)).filter fun p => p ≤ y).getD v - _ = _
      rcases ho : o v (firstPriceBid D 2 y) with _ | p
      · rfl
      · have h3 := hno v y p hx hv h ho
        simp [Option.filter, not_le.2 h3, resaleStrategy]
    · exact absurd (by rw [h]; rfl) hne
    · rw [h2 (hβ hv hyS h), Set.indicator_of_notMem (by simpa using h.le)]
      change ((o y (firstPriceBid D 2 v)).filter fun p => p ≤ v).elim 0 (fun p => v - p) = _
      rcases ho : o y (firstPriceBid D 2 v) with _ | p
      · rfl
      · have h3 := hno' v y p hx hv h ho
        simp [Option.filter, not_le.2 h3]
  · have h := firstPriceBid_F_mul D (N := 2) le_rfl hv.1
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h
    rw [mul_sub, h]
    ring

/-- **Problem 2.5** (Krishna, pp. 25-26) for general offers. Let the bidders bid `β`, accept exactly
the prices that do not exceed their values, and make any offers that are not below their own
values. This is an equilibrium of the auction with resale: whatever a bidder with value `v` bids,
offers and accepts, his payoff is at most `∫₀ᵛ F`, his payoff in the auction without resale. -/
theorem problem_2_5_general (D : ValueDist) {o : ℝ → ℝ → Option ℝ}
    (ho : ∀ v b p, o v b = some p → v ≤ p) :
    (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω) (fun _ => resaleStrategy D o) ∧
      ∀ i, ∀ v ∈ closedSupport D.ω, (resaleGame D).interim (fun _ => resaleStrategy D o) i v
        (resaleStrategy D o v) = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have heq := fun i v hv => resale_payoff_eq (D := D) (o := o)
    (fun v y p _ _ h h' => h.trans_le (ho _ _ _ h'))
    (fun v y p _ _ h h' => h.trans_le (ho _ _ _ h')) i (v := v) hv
  refine ⟨fun i v hv s => ?_, fun i v hv => (heq i v hv).1.trans (heq i v hv).2⟩
  obtain ⟨i0, h0, hE⟩ := integrable_posPart D hv.1
  rw [(heq i v hv).1, ← hE]
  have hmax : ∀ y, max v y - s.bid = max (v - y) 0 + (y - s.bid) := fun y => by
    rcases le_total v y with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  rcases lt_or_ge s.bid 0 with hneg | hpos
  · -- staying out: the bidder can at most buy the object from the winner
    refine ((resale_interim i v s i0).1 fun x hx _ => ?_).trans (max_le le_rfl h0)
    rw [(resalePayoff_cases x i s v).2 (hneg.trans_le (firstPriceBid_nonneg D le_rfl _))]
    exact loserPayoff_le D ho s v _
  rcases firstPriceBid_cover D (N := 2) le_rfl hpos with ⟨z, hz, hzb⟩ | hhigh
  · -- the bid of value `z`
    obtain ⟨-, h2, h3⟩ := bid_breakeven D hz.1
    have i1 : Integrable ((Set.Iio z).indicator fun y => y - firstPriceBid D 2 z) D.law :=
      (integrable_indicator_iff measurableSet_Iio).2 (h2.sub (integrable_const _).integrableOn)
    have hsum : ∫ y, (max (v - y) 0 + (Set.Iio z).indicator
        (fun y => y - firstPriceBid D 2 z) y) ∂D.law = ∫ y, max (v - y) 0 ∂D.law := by
      rw [integral_add i0 i1, h3, add_zero]
    rw [← hsum] at h0 ⊢
    refine ((resale_interim i v s (i0.add i1)).1 fun x hx hne => ?_).trans (max_le le_rfl h0)
    have hyS := openSupport_subset_closedSupport _ hx
    rw [Pi.add_apply]
    rcases lt_trichotomy (x i.rev) z with h | h | h
    · rw [(resalePayoff_cases x i s v).1 (by rw [← hzb]; exact hβ hyS hz h),
        Set.indicator_of_mem (Set.mem_Iio.2 h), hzb, ← hmax]
      exact winnerPayoff_le D o s v _
    · exact absurd (by rw [h, hzb]) hne
    · rw [(resalePayoff_cases x i s v).2 (by rw [← hzb]; exact hβ hz hyS h),
        Set.indicator_of_notMem (by simpa using h.le), add_zero]
      exact loserPayoff_le D ho s v _
  · -- a bid above all equilibrium bids
    obtain ⟨h1, h2⟩ := mean_le_of_forall_lt hhigh
    have i1 : Integrable (fun y => y - s.bid) D.law := h1.sub (integrable_const _)
    have hle : ∫ y, (max (v - y) 0 + (y - s.bid)) ∂D.law ≤ ∫ y, max (v - y) 0 ∂D.law := by
      rw [integral_add i0 i1, integral_sub h1 (integrable_const _), integral_const, probReal_univ,
        one_smul]
      linarith
    refine ((resale_interim i v s (i0.add i1)).1 fun x hx _ => ?_).trans (max_le hle h0)
    rw [(resalePayoff_cases x i s v).1 (hhigh _ hx), Pi.add_apply, ← hmax]
    exact winnerPayoff_le D o s v _

/-- **Problem 2.5** (Krishna, pp. 25-26): `β` remains an equilibrium if resale is allowed. After the
auction the winner infers the value of the loser from his bid, and offers him the object at this
price if it is above his own value; the loser accepts the prices that do not exceed his value. These
choices are optimal after all bids (`resaleOffer_optimal`, `accept_optimal`). -/
theorem problem_2_5 (D : ValueDist) :
    (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω)
        (fun _ => resaleStrategy D (resaleOffer D)) ∧
      ∀ i, ∀ v ∈ closedSupport D.ω, (resaleGame D).interim
        (fun _ => resaleStrategy D (resaleOffer D)) i v (resaleStrategy D (resaleOffer D) v) =
          ∫ y in (0 : ℝ)..v, D.F y := by
  refine problem_2_5_general D fun v b p h => ?_
  unfold resaleOffer at h
  split_ifs at h with h1
  rw [← Option.some.inj h]
  exact h1.le

/-- **Problem 2.5** (Krishna, p. 26), "in particular": if a bidder with value `v` bids `β(z)` with
`z ≥ v` and then resells the object optimally, his payoff is exactly his equilibrium payoff. What he
gains from the resale to losers with values between `v` and `z` just makes up for the higher bid. -/
theorem problem_2_5_overbid (D : ValueDist) (i : Fin 2) {v z : ℝ} (hv : v ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) (hvz : v ≤ z) :
    (resaleGame D).interim (fun _ => resaleStrategy D (resaleOffer D)) i v
        ⟨firstPriceBid D 2 z, resaleOffer D v, fun _ p => p ≤ v⟩ = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  obtain ⟨i0, -, hE⟩ := integrable_posPart D hv.1
  obtain ⟨-, h2, h3⟩ := bid_breakeven D hz.1
  have i1 : Integrable ((Set.Iio z).indicator fun y => y - firstPriceBid D 2 z) D.law :=
    (integrable_indicator_iff measurableSet_Iio).2 (h2.sub (integrable_const _).integrableOn)
  have hsum : ∫ y, (max (v - y) 0 + (Set.Iio z).indicator
      (fun y => y - firstPriceBid D 2 z) y) ∂D.law = ∫ y in (0 : ℝ)..v, D.F y := by
    have h := firstPriceBid_F_mul D (N := 2) le_rfl hv.1
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h
    rw [integral_add i0 i1, h3, add_zero, hE, mul_sub, h]
    ring
  rw [← hsum]
  refine (resale_interim i v _ (i0.add i1)).2 fun x hx hne => ?_
  have hyS := openSupport_subset_closedSupport _ hx
  classical
  rw [Pi.add_apply]
  rcases lt_trichotomy (x i.rev) z with h | h | h
  · rw [(resalePayoff_cases x i _ v).1 (hβ hyS hz h), Set.indicator_of_mem (Set.mem_Iio.2 h)]
    change ((resaleOffer D v (firstPriceBid D 2 (x i.rev))).filter fun p => p ≤ x i.rev).getD v -
      firstPriceBid D 2 z = _
    rw [resaleOffer, inferredValue_bid D hyS]
    split_ifs with h4
    · simp [Option.filter, h4.le]
    · simp [not_lt.1 h4]
  · exact absurd (by rw [h]) hne
  · rw [(resalePayoff_cases x i _ v).2 (hβ hz hyS h),
      Set.indicator_of_notMem (by simpa using h.le), max_eq_right (by linarith)]
    change ((resaleOffer D (x i.rev) (firstPriceBid D 2 z)).filter fun p => p ≤ v).elim 0
      (fun p => v - p) = _
    rw [resaleOffer, inferredValue_bid D hz, ite_eq_right (not_lt.2 h.le)]
    simp

/-- The offers matter. Suppose that a winner with value `v` who infers a value `y < v` offers the
object at the price `(y + v)/2`, below his own value, in the expectation that this is rejected. This
is also optimal given the inferred value, but then `β` is not an equilibrium: with uniform values a
bidder with value `1/2` gains by bidding `0` and buying the object from the winner. -/
theorem problem_2_5_offers_matter : ∃ (D : ValueDist) (o : ℝ → ℝ → Option ℝ),
    (∀ v b q, offerValue v (inferredValue D b) q ≤ offerValue v (inferredValue D b) (o v b)) ∧
      ¬ (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω) (fun _ => resaleStrategy D o) := by
  classical
  set D := uniformDist 1 one_pos with hD
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have hS : openSupport D.ω = Set.Ioo 0 1 := openSupport_coe 1
  have hS' : closedSupport D.ω = Set.Icc 0 1 := closedSupport_coe 1
  set o : ℝ → ℝ → Option ℝ := fun v b => if v < inferredValue D b then some (inferredValue D b)
    else if inferredValue D b < v then some ((inferredValue D b + v) / 2) else none with ho
  refine ⟨D, o, fun v b q => ?_, fun h => ?_⟩
  · refine ((resaleOffer_optimal D v b).2 q).trans_eq ?_
    rw [(resaleOffer_optimal D v b).1]
    simp only [ho, offerValue]
    split_ifs with h1 h2
    · simp [Option.filter, h1.le]
    · have h3 : ¬ (inferredValue D b + v) / 2 ≤ inferredValue D b := by linarith
      simp only [Option.filter, h3, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      exact max_eq_left h2.le
    · simp [not_lt.1 h1]
  · have hv : (1 / 2 : ℝ) ∈ closedSupport D.ω := by rw [hS']; constructor <;> norm_num
    have h0 : (0 : ℝ) ∈ closedSupport D.ω := by rw [hS']; constructor <;> norm_num
    have heq := (resale_payoff_eq (D := D) (o := o) (fun v y p hy hv' hyv h1 => ?_)
      (fun v y p hy hv' hyv h1 => ?_) 0 hv).1
    · have h1 := h 0 (1 / 2) hv ⟨firstPriceBid D 2 0, fun _ => none, fun _ p => p ≤ 1 / 2⟩
      have hi : Integrable (fun y : ℝ => 1 / 2 - y / 2) D.law :=
        (integrable_const _).sub
          ((integrable_id_of_finite _ (EReal.coe_lt_top 1)).div_const 2)
      rw [heq, (resale_interim 0 (1 / 2) _ hi).2 fun x hx hne => ?_] at h1
      · have h2 : ∫ y, (1 / 2 - y / 2) ∂D.law = 1 / 4 := by
          have h3 : ∫ y, y ∂D.law = 1 / 2 := uniformDist_mean one_pos
          have h4 : ∫ y, y / 2 ∂D.law = 1 / 4 := by rw [integral_div, h3]; norm_num
          rw [integral_sub (integrable_const _)
            ((integrable_id_of_finite _ (EReal.coe_lt_top 1)).div_const 2), h4, integral_const]
          norm_num
        have h4 : firstPriceBid D 2 (1 / 2) = 1 / 2 / 2 := example_2_1_two (by norm_num)
        have h5 : D.F (1 / 2) = 1 / 2 := (example_2_1_F (by norm_num) 2).1
        rw [h2, h4, h5] at h1
        norm_num at h1
      · have hyS := openSupport_subset_closedSupport _ hx
        rw [(resalePayoff_cases x 0 _ _).2 (hβ h0 hyS hx.1)]
        have hx' := hx
        rw [hS] at hx'
        change ((o (x (Fin.rev 0)) (firstPriceBid D 2 0)).filter fun p => p ≤ 1 / 2).elim 0
          (fun p => 1 / 2 - p) = _
        have h6 : ¬ x (Fin.rev 0) < 0 := not_lt.2 hx.1.le
        have h7 : (0 + x (Fin.rev 0)) / 2 ≤ 1 / 2 := by linarith [hx'.2]
        simp only [ho, inferredValue_bid D h0, h6, hx.1, ↓reduceIte, Option.filter, h7,
          decide_true, Option.elim]
        ring
    · simp only [ho, inferredValue_bid D (openSupport_subset_closedSupport _ hy), hyv,
        not_lt.2 hyv.le, ↓reduceIte, Option.some.injEq] at h1
      linarith
    · simp only [ho, inferredValue_bid D hv', hyv, not_lt.2 hyv.le, ↓reduceIte,
        Option.some.injEq] at h1
      linarith

end Krishna.PrivateValues

set_option linter.style.longLine false
#print axioms Krishna.PrivateValues.winners
#print axioms Krishna.PrivateValues.mem_winners
#print axioms Krishna.PrivateValues.winProb
#print axioms Krishna.PrivateValues.winProb_of_mem
#print axioms Krishna.PrivateValues.winProb_of_notMem
#print axioms Krishna.PrivateValues.winProb_nonneg
#print axioms Krishna.PrivateValues.winProb_le_one
#print axioms Krishna.PrivateValues.winProb_pos_iff
#print axioms Krishna.PrivateValues.winProb_of_lt_reserve
#print axioms Krishna.PrivateValues.winProb_of_lt
#print axioms Krishna.PrivateValues.winProb_of_forall_lt
#print axioms Krishna.PrivateValues.sum_winProb
#print axioms Krishna.PrivateValues.winProb_eq_zero_of_forall_lt
#print axioms Krishna.PrivateValues.mem_winners_comp_equiv
#print axioms Krishna.PrivateValues.winProb_comp_equiv
#print axioms Krishna.PrivateValues.measurable_winProb
#print axioms Krishna.PrivateValues.highestRival
#print axioms Krishna.PrivateValues.le_highestRival
#print axioms Krishna.PrivateValues.nonempty_rivals
#print axioms Krishna.PrivateValues.highestRival_le_iff
#print axioms Krishna.PrivateValues.highestRival_lt_iff
#print axioms Krishna.PrivateValues.exists_highestRival_eq
#print axioms Krishna.PrivateValues.highestRival_update
#print axioms Krishna.PrivateValues.measurable_highestRival
#print axioms Krishna.PrivateValues.highestRival_eq_orderStat_two
#print axioms Krishna.PrivateValues.highestRival_comp_equiv
#print axioms Krishna.PrivateValues.reserve_le_of_mem_winners
#print axioms Krishna.PrivateValues.highestRival_le_of_mem_winners
#print axioms Krishna.PrivateValues.Format
#print axioms Krishna.PrivateValues.Format.mk
#print axioms Krishna.PrivateValues.Format.reserve
#print axioms Krishna.PrivateValues.Format.payWin
#print axioms Krishna.PrivateValues.Format.payLose
#print axioms Krishna.PrivateValues.Format.payment
#print axioms Krishna.PrivateValues.Format.payoff
#print axioms Krishna.PrivateValues.Format.expUtility
#print axioms Krishna.PrivateValues.Format.expUtility_id
#print axioms Krishna.PrivateValues.Format.payoff_eq
#print axioms Krishna.PrivateValues.Format.revenueAt
#print axioms Krishna.PrivateValues.Format.IsMeasurable
#print axioms Krishna.PrivateValues.Format.IsMeasurable.mk
#print axioms Krishna.PrivateValues.Format.IsMeasurable.win
#print axioms Krishna.PrivateValues.Format.IsMeasurable.lose
#print axioms Krishna.PrivateValues.Format.IsAnonymous
#print axioms Krishna.PrivateValues.Format.IsAnonymous.mk
#print axioms Krishna.PrivateValues.Format.IsAnonymous.win
#print axioms Krishna.PrivateValues.Format.IsAnonymous.lose
#print axioms Krishna.PrivateValues.Format.IsMeasurable.payment
#print axioms Krishna.PrivateValues.Format.IsMeasurable.payoff
#print axioms Krishna.PrivateValues.Format.IsAnonymous.outcome
#print axioms Krishna.PrivateValues.firstPrice
#print axioms Krishna.PrivateValues.secondPrice
#print axioms Krishna.PrivateValues.firstPrice_payoff
#print axioms Krishna.PrivateValues.firstPrice_payment
#print axioms Krishna.PrivateValues.secondPrice_payoff
#print axioms Krishna.PrivateValues.secondPrice_payment
#print axioms Krishna.PrivateValues.firstPrice_isMeasurable
#print axioms Krishna.PrivateValues.secondPrice_isMeasurable
#print axioms Krishna.PrivateValues.firstPrice_isAnonymous
#print axioms Krishna.PrivateValues.secondPrice_isAnonymous
#print axioms Krishna.PrivateValues.claim_2_a
#print axioms Krishna.PrivateValues.claim_2_b
#print axioms Krishna.PrivateValues.firstPrice_revenueAt
#print axioms Krishna.PrivateValues.secondPrice_revenueAt
#print axioms Krishna.PrivateValues.IsEfficientAt
#print axioms Krishna.PrivateValues.isEfficientAt_iff
#print axioms Krishna.PrivateValues.ae_pi_of_ae
#print axioms Krishna.PrivateValues.aemeasurable_bids
#print axioms Krishna.PrivateValues.aemeasurable_of_monotoneOn
#print axioms Krishna.PrivateValues.law_eq_zero_of_strictMonoOn
#print axioms Krishna.PrivateValues.law_lt_of_strictMonoOn
#print axioms Krishna.PrivateValues.winChance
#print axioms Krishna.PrivateValues.winChance_of_lt_reserve
#print axioms Krishna.PrivateValues.winProb_ae_eq_indicator
#print axioms Krishna.PrivateValues.winChance_eq_prod
#print axioms Krishna.PrivateValues.winChance_symmetric
#print axioms Krishna.PrivateValues.winChance_symmetric'
#print axioms Krishna.PrivateValues.winChance_of_forall_lt
#print axioms Krishna.PrivateValues.winChance_mono
#print axioms Krishna.PrivateValues.Format.game
#print axioms Krishna.PrivateValues.Format.interimPayoff
#print axioms Krishna.PrivateValues.Format.interimPayment
#print axioms Krishna.PrivateValues.Format.measurePreserving_indepPost_ne
#print axioms Krishna.PrivateValues.Format.interim_congr
#print axioms Krishna.PrivateValues.Format.interim_eq_interimPayoff
#print axioms Krishna.PrivateValues.Format.integrable_payment
#print axioms Krishna.PrivateValues.Format.interimPayoff_eq
#print axioms Krishna.PrivateValues.Format.IsSymmetricEq
#print axioms Krishna.PrivateValues.Format.isSymmetricEq_iff
#print axioms Krishna.PrivateValues.Format.IsSymmetricEq.congr
#print axioms Krishna.PrivateValues.Format.expRevenue
#print axioms Krishna.PrivateValues.Format.integral_payment_eq
#print axioms Krishna.PrivateValues.Format.expRevenue_eq_sum
#print axioms Krishna.PrivateValues.Format.IsEfficient
#print axioms Krishna.PrivateValues.Format.isEfficient_of_strictMonoOn
#print axioms Krishna.PrivateValues.condMean_F_mul
#print axioms Krishna.PrivateValues.condMean_of_nonpos
#print axioms Krishna.PrivateValues.condMean_nonneg
#print axioms Krishna.PrivateValues.condMean_increment
#print axioms Krishna.PrivateValues.condMean_monotone
#print axioms Krishna.PrivateValues.condMean_strictMonoOn
#print axioms Krishna.PrivateValues.condMean_continuous
#print axioms Krishna.PrivateValues.condMean_mul_eq_setIntegral
#print axioms Krishna.PrivateValues.condMean_lt_mean
#print axioms Krishna.PrivateValues.condMean_le_mean
#print axioms Krishna.PrivateValues.condMean_tendsto_mean
#print axioms Krishna.PrivateValues.highestPDF_integrable
#print axioms Krishna.PrivateValues.highestDist
#print axioms Krishna.PrivateValues.highestDist_law
#print axioms Krishna.PrivateValues.highestDist_F
#print axioms Krishna.PrivateValues.highestDist_integrable
#print axioms Krishna.PrivateValues.highestDist_one_law
#print axioms Krishna.PrivateValues.firstPriceBid
#print axioms Krishna.PrivateValues.firstPriceBid_eq_condMean
#print axioms Krishna.PrivateValues.firstPriceBid_eq_integral
#print axioms Krishna.PrivateValues.firstPriceBid_eq_sub
#print axioms Krishna.PrivateValues.firstPriceBid_F_mul
#print axioms Krishna.PrivateValues.firstPriceBid_of_nonpos
#print axioms Krishna.PrivateValues.firstPriceBid_nonneg
#print axioms Krishna.PrivateValues.firstPriceBid_mem_Ioo
#print axioms Krishna.PrivateValues.firstPriceBid_strictMonoOn
#print axioms Krishna.PrivateValues.firstPriceBid_monotone
#print axioms Krishna.PrivateValues.firstPriceBid_continuous
#print axioms Krishna.PrivateValues.highestDist_mean
#print axioms Krishna.PrivateValues.claim_2_i
#print axioms Krishna.PrivateValues.claim_2_j
#print axioms Krishna.PrivateValues.firstPriceBid_tendsto
#print axioms Krishna.PrivateValues.secondPrice_payoff_self
#print axioms Krishna.PrivateValues.secondPrice_payoff_le_self
#print axioms Krishna.PrivateValues.secondPrice_payoff_lt_self
#print axioms Krishna.PrivateValues.secondPriceGame
#print axioms Krishna.PrivateValues.coe_update
#print axioms Krishna.PrivateValues.proposition_2_1
#print axioms Krishna.PrivateValues.proposition_2_1_unique
#print axioms Krishna.PrivateValues.proposition_2_1_one_bidder
#print axioms Krishna.PrivateValues.proposition_2_1_reserve
#print axioms Krishna.PrivateValues.abs_secondPrice_payoff_le
#print axioms Krishna.PrivateValues.secondPrice_interimIntegrable
#print axioms Krishna.PrivateValues.proposition_2_1_exPost
#print axioms Krishna.PrivateValues.proposition_2_1_symmetricEq
#print axioms Krishna.PrivateValues.map_highestRival
#print axioms Krishna.PrivateValues.equation_2_1
#print axioms Krishna.PrivateValues.equation_2_1_bid
#print axioms Krishna.PrivateValues.equation_2_1_winChance
#print axioms Krishna.PrivateValues.secondPrice_isEfficient
#print axioms Krishna.PrivateValues.firstPrice_interimPayoff
#print axioms Krishna.PrivateValues.firstPrice_interimPayoff_symmetric
#print axioms Krishna.PrivateValues.firstPrice_profit_eq
#print axioms Krishna.PrivateValues.firstPrice_loss
#print axioms Krishna.PrivateValues.firstPriceBid_cover
#print axioms Krishna.PrivateValues.proposition_2_2
#print axioms Krishna.PrivateValues.proposition_2_2_profit
#print axioms Krishna.PrivateValues.firstPrice_isEfficient
#print axioms Krishna.PrivateValues.claim_2_c
#print axioms Krishna.PrivateValues.claim_2_c_strict
#print axioms Krishna.PrivateValues.claim_2_d
#print axioms Krishna.PrivateValues.firstPrice_eq_condition
#print axioms Krishna.PrivateValues.firstPrice_eq_le
#print axioms Krishna.PrivateValues.claim_2_e
#print axioms Krishna.PrivateValues.firstPrice_eq_increment
#print axioms Krishna.PrivateValues.proposition_2_2_unique
#print axioms Krishna.PrivateValues.hasDerivAt_F_pow
#print axioms Krishna.PrivateValues.equation_2_2
#print axioms Krishna.PrivateValues.equation_2_3
#print axioms Krishna.PrivateValues.firstPriceBid_hasDerivAt
#print axioms Krishna.PrivateValues.equation_2_2_equilibrium
#print axioms Krishna.PrivateValues.claim_2_g
#print axioms Krishna.PrivateValues.claim_2_h_mono
#print axioms Krishna.PrivateValues.claim_2_h
#print axioms Krishna.PrivateValues.firstPriceBid_power
#print axioms Krishna.PrivateValues.example_2_1_F
#print axioms Krishna.PrivateValues.example_2_1_bid
#print axioms Krishna.PrivateValues.example_2_1
#print axioms Krishna.PrivateValues.example_2_1_two
#print axioms Krishna.PrivateValues.example_2_1_power
#print axioms Krishna.PrivateValues.example_2_1_tirole
#print axioms Krishna.PrivateValues.example_2_2_bid
#print axioms Krishna.PrivateValues.example_2_2
#print axioms Krishna.PrivateValues.example_2_2_lt
#print axioms Krishna.PrivateValues.example_2_2_million
#print axioms Krishna.PrivateValues.exp_neg_five_mul_lt
#print axioms Krishna.PrivateValues.example_2_2_lose
#print axioms Krishna.PrivateValues.IsMatching
#print axioms Krishna.PrivateValues.IsMatching.mk
#print axioms Krishna.PrivateValues.IsMatching.signals
#print axioms Krishna.PrivateValues.IsMatching.left
#print axioms Krishna.PrivateValues.IsMatching.right
#print axioms Krishna.PrivateValues.IsMatching.payoff
#print axioms Krishna.PrivateValues.StrategicallyEquivalent
#print axioms Krishna.PrivateValues.StrategicallyEquivalent.refl
#print axioms Krishna.PrivateValues.StrategicallyEquivalent.symm
#print axioms Krishna.PrivateValues.StrategicallyEquivalent.trans
#print axioms Krishna.PrivateValues.IsMatching.interim_eq
#print axioms Krishna.PrivateValues.IsMatching.isBNE_iff
#print axioms Krishna.PrivateValues.StrategicallyEquivalent.isBNE_iff
#print axioms Krishna.PrivateValues.DutchPlan
#print axioms Krishna.PrivateValues.DutchPlan.mk
#print axioms Krishna.PrivateValues.DutchPlan.stops
#print axioms Krishna.PrivateValues.DutchPlan.closed
#print axioms Krishna.PrivateValues.DutchPlan.bounded
#print axioms Krishna.PrivateValues.dutchPrice
#print axioms Krishna.PrivateValues.dutchClaimants
#print axioms Krishna.PrivateValues.dutchPayoff
#print axioms Krishna.PrivateValues.DutchMatch
#print axioms Krishna.PrivateValues.dutchPayoff_eq
#print axioms Krishna.PrivateValues.dutchGame
#print axioms Krishna.PrivateValues.cappedFirstPriceGame
#print axioms Krishna.PrivateValues.claim_1_a
#print axioms Krishna.PrivateValues.claim_1_b
#print axioms Krishna.PrivateValues.ClockState
#print axioms Krishna.PrivateValues.ClockState.mk
#print axioms Krishna.PrivateValues.ClockState.exit
#print axioms Krishna.PrivateValues.ClockState.price
#print axioms Krishna.PrivateValues.EnglishStrategy
#print axioms Krishna.PrivateValues.englishStart
#print axioms Krishna.PrivateValues.planned
#print axioms Krishna.PrivateValues.active
#print axioms Krishna.PrivateValues.mem_active
#print axioms Krishna.PrivateValues.lowestExit
#print axioms Krishna.PrivateValues.exitAt
#print axioms Krishna.PrivateValues.englishRun
#print axioms Krishna.PrivateValues.englishOutcome
#print axioms Krishna.PrivateValues.englishPayoff
#print axioms Krishna.PrivateValues.price_le_planned
#print axioms Krishna.PrivateValues.lowestExit_le
#print axioms Krishna.PrivateValues.exists_lowestExit
#print axioms Krishna.PrivateValues.price_le_lowestExit
#print axioms Krishna.PrivateValues.lowestExit_eq
#print axioms Krishna.PrivateValues.mem_active_exitAt
#print axioms Krishna.PrivateValues.card_active_exitAt_lt
#print axioms Krishna.PrivateValues.englishRun_of_card_le_one
#print axioms Krishna.PrivateValues.englishRun_of_all_leave
#print axioms Krishna.PrivateValues.englishRun_of_some_stay
#print axioms Krishna.PrivateValues.englishRun_mem_Icc
#print axioms Krishna.PrivateValues.englishRun_of_not_active
#print axioms Krishna.PrivateValues.rivalExitRun
#print axioms Krishna.PrivateValues.rivalExit
#print axioms Krishna.PrivateValues.rivalExitRun_of_empty
#print axioms Krishna.PrivateValues.price_le_rivalExitRun
#print axioms Krishna.PrivateValues.planned_update_of_ne
#print axioms Krishna.PrivateValues.rivalExitRun_update
#print axioms Krishna.PrivateValues.english_round
#print axioms Krishna.PrivateValues.english_price
#print axioms Krishna.PrivateValues.english_truthful_run
#print axioms Krishna.PrivateValues.active_englishStart
#print axioms Krishna.PrivateValues.english_payoff_truthful
#print axioms Krishna.PrivateValues.claim_1_c
#print axioms Krishna.PrivateValues.rivalExitRun_const
#print axioms Krishna.PrivateValues.englishRun_const
#print axioms Krishna.PrivateValues.claim_1_d
#print axioms Krishna.PrivateValues.claim_1_c_strict
#print axioms Krishna.PrivateValues.englishGame
#print axioms Krishna.PrivateValues.english_isAlwaysOptimal
#print axioms Krishna.PrivateValues.english_isExPost
#print axioms Krishna.PrivateValues.english_second_price_outcome
#print axioms Krishna.PrivateValues.englishOutcome_two
#print axioms Krishna.PrivateValues.claim_1_f
#print axioms Krishna.PrivateValues.secondPrice_no_swap
#print axioms Krishna.PrivateValues.englishRun_single_exit
#print axioms Krishna.PrivateValues.claim_1_e
#print axioms Krishna.PrivateValues.thresholdPayment
#print axioms Krishna.PrivateValues.intervalIntegrable_id_mul_highestPDF
#print axioms Krishna.PrivateValues.thresholdPayment_eq
#print axioms Krishna.PrivateValues.thresholdPayment_self
#print axioms Krishna.PrivateValues.thresholdPayment_zero
#print axioms Krishna.PrivateValues.threshold_profit_nonneg
#print axioms Krishna.PrivateValues.threshold_loss
#print axioms Krishna.PrivateValues.threshold_le_payment
#print axioms Krishna.PrivateValues.threshold_increment
#print axioms Krishna.PrivateValues.integral_max_highestPDF
#print axioms Krishna.PrivateValues.winProb_mono_own
#print axioms Krishna.PrivateValues.highestRival_comp
#print axioms Krishna.PrivateValues.ae_values_mem
#print axioms Krishna.PrivateValues.winProb_ae_eq_highestRival
#print axioms Krishna.PrivateValues.integral_winProb_mul
#print axioms Krishna.PrivateValues.winChance_approx
#print axioms Krishna.PrivateValues.isSymmetricEq_of_threshold
#print axioms Krishna.PrivateValues.claim_2_k
#print axioms Krishna.PrivateValues.equation_2_9
#print axioms Krishna.PrivateValues.reserveBid
#print axioms Krishna.PrivateValues.reserveBid_of_le
#print axioms Krishna.PrivateValues.reserveBid_F_mul
#print axioms Krishna.PrivateValues.reserveBid_eq
#print axioms Krishna.PrivateValues.reserveBid_zero
#print axioms Krishna.PrivateValues.reserveBid_mem
#print axioms Krishna.PrivateValues.reserveBid_lt
#print axioms Krishna.PrivateValues.reserveBid_strictMonoOn
#print axioms Krishna.PrivateValues.firstPrice_interimPayment
#print axioms Krishna.PrivateValues.firstPrice_reserve_eq_general
#print axioms Krishna.PrivateValues.firstPrice_reserve_eq
#print axioms Krishna.PrivateValues.equation_2_10
#print axioms Krishna.PrivateValues.eq_integral_of_increments
#print axioms Krishna.PrivateValues.firstPrice_reserve_unique
#print axioms Krishna.PrivateValues.claim_2_l
#print axioms Krishna.PrivateValues.claim_2_l_printed_false
#print axioms Krishna.PrivateValues.firstPrice_revenueAt_reserve
#print axioms Krishna.PrivateValues.secondPrice_revenueAt_reserve
#print axioms Krishna.PrivateValues.orderStat_one_comp
#print axioms Krishna.PrivateValues.Format.IsMeasurable.revenueAt
#print axioms Krishna.PrivateValues.aemeasurable_strategy
#print axioms Krishna.PrivateValues.equation_2_5
#print axioms Krishna.PrivateValues.figure_2_3
#print axioms Krishna.PrivateValues.lintegral_max_Iio
#print axioms Krishna.PrivateValues.exAntePaymentENN
#print axioms Krishna.PrivateValues.measurable_thresholdPayment
#print axioms Krishna.PrivateValues.lintegral_revenue_reserve
#print axioms Krishna.PrivateValues.HasFiniteRevenue
#print axioms Krishna.PrivateValues.hasFiniteRevenue_of_mean
#print axioms Krishna.PrivateValues.hasFiniteRevenue_iff
#print axioms Krishna.PrivateValues.revenueIntegrand_nonneg
#print axioms Krishna.PrivateValues.exAntePaymentENN_eq
#print axioms Krishna.PrivateValues.exAntePayment
#print axioms Krishna.PrivateValues.exAntePayment_nonneg
#print axioms Krishna.PrivateValues.exAntePaymentENN_eq_ofReal
#print axioms Krishna.PrivateValues.integral_thresholdPayment
#print axioms Krishna.PrivateValues.expRevenue_eq_toReal
#print axioms Krishna.PrivateValues.proposition_2_3_reserve
#print axioms Krishna.PrivateValues.firstPrice_expRevenue_zero
#print axioms Krishna.PrivateValues.equation_2_6
#print axioms Krishna.PrivateValues.equation_2_6_reserve
#print axioms Krishna.PrivateValues.proposition_2_3_lintegral
#print axioms Krishna.PrivateValues.equation_2_7
#print axioms Krishna.PrivateValues.proposition_2_3
#print axioms Krishna.PrivateValues.revenue_at_values
#print axioms Krishna.PrivateValues.law_Ioo_pos
#print axioms Krishna.PrivateValues.pi_Ioo_pos
#print axioms Krishna.PrivateValues.claim_2_n_first
#print axioms Krishna.PrivateValues.claim_2_n_second
#print axioms Krishna.PrivateValues.claim_2_m
#print axioms Krishna.PrivateValues.firstPriceLaw
#print axioms Krishna.PrivateValues.secondPriceLaw
#print axioms Krishna.PrivateValues.measurable_firstRevenue
#print axioms Krishna.PrivateValues.measurable_secondRevenue
#print axioms Krishna.PrivateValues.revenue_ae
#print axioms Krishna.PrivateValues.firstPriceLaw_eq
#print axioms Krishna.PrivateValues.secondPriceLaw_eq
#print axioms Krishna.PrivateValues.isProbabilityMeasure_priceLaws
#print axioms Krishna.PrivateValues.condBelow_facts
#print axioms Krishna.PrivateValues.exists_measurable_inverse
#print axioms Krishna.PrivateValues.highestLaw_ae_mem
#print axioms Krishna.PrivateValues.map_prices_eq_compProd
#print axioms Krishna.PrivateValues.equation_2_8
#print axioms Krishna.PrivateValues.proposition_2_4
#print axioms Krishna.PrivateValues.proposition_2_4_dominance
#print axioms Krishna.PrivateValues.claim_2_w
#print axioms Krishna.PrivateValues.claim_2_x
#print axioms Krishna.PrivateValues.priceLaw_cdf
#print axioms Krishna.PrivateValues.figure_2_4
#print axioms Krishna.PrivateValues.Format.sellerPayoff
#print axioms Krishna.PrivateValues.sellerProfit
#print axioms Krishna.PrivateValues.prob_all_lt
#print axioms Krishna.PrivateValues.integrable_revenue_of_lintegral
#print axioms Krishna.PrivateValues.sellerPayoff_eq
#print axioms Krishna.PrivateValues.sellerPayoff_reserve
#print axioms Krishna.PrivateValues.exAntePayment_eq_sub
#print axioms Krishna.PrivateValues.exAntePayment_continuousOn
#print axioms Krishna.PrivateValues.sellerProfit_continuousOn
#print axioms Krishna.PrivateValues.equation_2_11
#print axioms Krishna.PrivateValues.claim_2_o
#print axioms Krishna.PrivateValues.deriv_sellerProfit
#print axioms Krishna.PrivateValues.claim_2_p
#print axioms Krishna.PrivateValues.claim_2_q
#print axioms Krishna.PrivateValues.sellerProfit_zero_sub
#print axioms Krishna.PrivateValues.claim_2_r_deriv
#print axioms Krishna.PrivateValues.claim_2_r
#print axioms Krishna.PrivateValues.exists_small_reserve
#print axioms Krishna.PrivateValues.claim_2_s
#print axioms Krishna.PrivateValues.IsOptimalReserve
#print axioms Krishna.PrivateValues.sellerProfit_of_ge
#print axioms Krishna.PrivateValues.sellerProfit_ge
#print axioms Krishna.PrivateValues.exists_sellerProfit_gt
#print axioms Krishna.PrivateValues.equation_2_12
#print axioms Krishna.PrivateValues.equation_2_12_sufficient
#print axioms Krishna.PrivateValues.claim_2_t
#print axioms Krishna.PrivateValues.sellerProfit_tendsto
#print axioms Krishna.PrivateValues.exists_optimal_reserve
#print axioms Krishna.PrivateValues.heavyTail_exists
#print axioms Krishna.PrivateValues.optimal_reserve_needs_mean
#print axioms Krishna.PrivateValues.claim_2_u
#print axioms Krishna.PrivateValues.claim_2_u_prob
#print axioms Krishna.PrivateValues.uniformDist_hazardRate
#print axioms Krishna.PrivateValues.uniformDist_openSupport
#print axioms Krishna.PrivateValues.uniformDist_hasFiniteRevenue
#print axioms Krishna.PrivateValues.uniform_optimal_reserve
#print axioms Krishna.PrivateValues.figure_2_5
#print axioms Krishna.PrivateValues.figure_2_5_revenue
#print axioms Krishna.PrivateValues.claim_2_v
#print axioms Krishna.PrivateValues.claim_2_v_excluded
#print axioms Krishna.PrivateValues.entryCost
#print axioms Krishna.PrivateValues.Format.withEntryFee
#print axioms Krishna.PrivateValues.withEntryFee_payment
#print axioms Krishna.PrivateValues.measurable_entryCost
#print axioms Krishna.PrivateValues.withEntryFee_isMeasurable
#print axioms Krishna.PrivateValues.payment_bounds
#print axioms Krishna.PrivateValues.withEntryFee_interimPayment
#print axioms Krishna.PrivateValues.entryFee_isSymmetricEq
#print axioms Krishna.PrivateValues.entryValueBid
#print axioms Krishna.PrivateValues.entryValueBid_strictMono
#print axioms Krishna.PrivateValues.entryValueBid_payment
#print axioms Krishna.PrivateValues.secondPrice_entryFee_eq
#print axioms Krishna.PrivateValues.entryFeeBid
#print axioms Krishna.PrivateValues.entryFeeBid_nonneg
#print axioms Krishna.PrivateValues.entryFeeBid_F_mul
#print axioms Krishna.PrivateValues.entryFeeBid_eq
#print axioms Krishna.PrivateValues.entryFeeBid_strictMonoOn
#print axioms Krishna.PrivateValues.firstPrice_entryFee_eq
#print axioms Krishna.PrivateValues.claim_2_y
#print axioms Krishna.PrivateValues.claim_2_y_loss
#print axioms Krishna.PrivateValues.claim_2_z
#print axioms Krishna.PrivateValues.problem_2_1
#print axioms Krishna.PrivateValues.pareto_hasDerivAt
#print axioms Krishna.PrivateValues.paretoDist
#print axioms Krishna.PrivateValues.paretoDist_ω
#print axioms Krishna.PrivateValues.paretoDist_F
#print axioms Krishna.PrivateValues.paretoDist_f
#print axioms Krishna.PrivateValues.paretoDist_bid
#print axioms Krishna.PrivateValues.problem_2_2
#print axioms Krishna.PrivateValues.pareto_integrals
#print axioms Krishna.PrivateValues.problem_2_2_revenue
#print axioms Krishna.PrivateValues.ratio_monotone
#print axioms Krishna.PrivateValues.firstPriceBid_le_of_reverseHazardRate
#print axioms Krishna.PrivateValues.problem_2_3_a
#print axioms Krishna.PrivateValues.problem_2_3_a_support
#print axioms Krishna.PrivateValues.quadraticDist
#print axioms Krishna.PrivateValues.quadraticDist_facts
#print axioms Krishna.PrivateValues.problem_2_3_b
#print axioms Krishna.PrivateValues.exists_powerCDF
#print axioms Krishna.PrivateValues.mixedAuction
#print axioms Krishna.PrivateValues.mixedBid
#print axioms Krishna.PrivateValues.mixedBid_eq
#print axioms Krishna.PrivateValues.mixedBid_payment
#print axioms Krishna.PrivateValues.problem_2_4
#print axioms Krishna.PrivateValues.ResalePlan
#print axioms Krishna.PrivateValues.ResalePlan.mk
#print axioms Krishna.PrivateValues.ResalePlan.bid
#print axioms Krishna.PrivateValues.ResalePlan.offer
#print axioms Krishna.PrivateValues.ResalePlan.accept
#print axioms Krishna.PrivateValues.resalePrice
#print axioms Krishna.PrivateValues.winnerPayoff
#print axioms Krishna.PrivateValues.loserPayoff
#print axioms Krishna.PrivateValues.resalePayoff
#print axioms Krishna.PrivateValues.resaleGame
#print axioms Krishna.PrivateValues.inferredValue
#print axioms Krishna.PrivateValues.inferredValue_bid
#print axioms Krishna.PrivateValues.resaleOffer
#print axioms Krishna.PrivateValues.offerValue
#print axioms Krishna.PrivateValues.resaleOffer_optimal
#print axioms Krishna.PrivateValues.accept_optimal
#print axioms Krishna.PrivateValues.resaleStrategy
#print axioms Krishna.PrivateValues.winnerPayoff_le
#print axioms Krishna.PrivateValues.loserPayoff_le
#print axioms Krishna.PrivateValues.fin_two_rev
#print axioms Krishna.PrivateValues.winProb_two
#print axioms Krishna.PrivateValues.resalePayoff_update
#print axioms Krishna.PrivateValues.resalePayoff_cases
#print axioms Krishna.PrivateValues.resale_interim
#print axioms Krishna.PrivateValues.bid_breakeven
#print axioms Krishna.PrivateValues.mean_le_of_forall_lt
#print axioms Krishna.PrivateValues.integrable_posPart
#print axioms Krishna.PrivateValues.resale_payoff_eq
#print axioms Krishna.PrivateValues.problem_2_5_general
#print axioms Krishna.PrivateValues.problem_2_5
#print axioms Krishna.PrivateValues.problem_2_5_overbid
#print axioms Krishna.PrivateValues.problem_2_5_offers_matter
