/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatistics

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
