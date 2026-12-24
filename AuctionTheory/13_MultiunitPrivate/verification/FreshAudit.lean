import KrishnaFoundations.OrderStatistics
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.BigOperators.Field
import KrishnaFoundations.IncompleteInformation
import KrishnaPrivateValues.Auctions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Sum
import KrishnaPrivateValues.DutchAuction
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.OrderStatisticsJoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.UnitInterval
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bid vectors, demand functions and competing bids

Krishna, *Auction Theory*, §12.1 (pp. 174-177).

A bid vector is a function `b : Fin K → ℝ`; the book's `b_k` is `b (k - 1)`, because units are
counted from `0` here. Most results need the bids to be decreasing (`Antitone b`). The bids of all
bidders are `b : ι → Fin K → ℝ`, and nothing is assumed about why the bidders bid as they do.

* `demand b p`: the demand function (12.1), the number of units on which at least `p` is bid. It
  can be `0`, which the book's range `{1, …, K}` leaves out. `demand_bijOn`: bid vectors and
  demand functions correspond one to one.
* `aggregateDemand`, `residualSupply` (12.2).
* `competing b i`: the vector `c^{-i}` of the `K` highest bids of the others. The bid that bidder
  `i` must defeat to win unit `k` is `competing b i (Fin.rev k)`, the book's `c_{K-k+1}`.
* `equation_12_3`: the residual supply in terms of the competing bids.
* `clearingPrice b`: the highest losing bid, that is, the `(K+1)`-st highest of all bids.
  `demand_eq_supply_iff`: the prices at which aggregate demand is exactly `K`.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-! ### Order statistics -/

variable {α : Type*} [Fintype α]

/-- The `k`-th highest value is at least `y` iff at least `k` members of the family are. -/
theorem le_orderStat_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card α) (x : α → ℝ) (y : ℝ) :
    y ≤ orderStat k x ↔ k ≤ (Finset.univ.filter fun i => y ≤ x i).card := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    -- all values below `y` are at most some `z < y`
    obtain ⟨i, hi⟩ := exists_orderStat_eq hk hkn x
    have hlt : ∃ z < y, ∀ j, x j < y → x j ≤ z := by
      rcases (Finset.univ.filter fun j => x j < y).eq_empty_or_nonempty with he | hne
      · refine ⟨y - 1, by linarith, fun j hj => ?_⟩
        have : j ∈ Finset.univ.filter fun j => x j < y := by simp [hj]
        rw [he] at this
        exact absurd this (Finset.notMem_empty j)
      · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ x hne
        exact ⟨x j, (Finset.mem_filter.1 hj).2, fun l hl => hmax l (by simp [hl])⟩
    obtain ⟨z, hz, hzx⟩ := hlt
    have : orderStat k x ≤ z := by
      rw [orderStat_le_iff hk hkn]
      refine (Finset.card_le_card fun j hj => ?_).trans_lt hc
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      by_contra h'
      exact absurd (hzx j (not_le.1 h')) (not_le.2 hj.2)
    linarith
  · intro h
    by_contra hc
    rw [not_le] at hc
    have h1 := (orderStat_le_iff hk hkn x _).1 le_rfl
    refine absurd h (not_le.2 ((Finset.card_le_card fun j hj => ?_).trans_lt h1))
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hc.trans_le hj.2⟩

/-- The `k`-th highest value exceeds `y` iff at least `k` members of the family do. -/
theorem lt_orderStat_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card α) (x : α → ℝ) (y : ℝ) :
    y < orderStat k x ↔ k ≤ (Finset.univ.filter fun i => y < x i).card := by
  rw [← not_le, orderStat_le_iff hk hkn, not_lt]

/-- A number that at least `k` members of the family reach and fewer than `k` exceed is the `k`-th
highest value. -/
theorem orderStat_eq_of_card {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card α) {x : α → ℝ} {y : ℝ}
    (h1 : k ≤ (Finset.univ.filter fun i => y ≤ x i).card)
    (h2 : (Finset.univ.filter fun i => y < x i).card < k) : orderStat k x = y :=
  le_antisymm ((orderStat_le_iff hk hkn x y).2 h2) ((le_orderStat_iff hk hkn x y).2 h1)

/-! ### Demand functions -/

variable {K : ℕ}

/-- **(12.1)** (Krishna, p. 174): the demand function `d(p)` of the bid vector `b`, the number of
units for which at least `p` is bid. See `equation_12_1` for the book's formula. -/
noncomputable def demand (b : Fin K → ℝ) (p : ℝ) : ℕ :=
  (Finset.univ.filter fun k => p ≤ b k).card

theorem demand_eq_card (b : Fin K → ℝ) (p : ℝ) :
    demand b p = (Finset.univ.filter fun k => p ≤ b k).card := rfl

theorem demand_le (b : Fin K → ℝ) (p : ℝ) : demand b p ≤ K := by
  rw [demand_eq_card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)

/-- Unit `k` is demanded at the price `p` iff `p` is at most the bid for it. -/
theorem lt_demand_iff {b : Fin K → ℝ} (hb : Antitone b) (k : Fin K) (p : ℝ) :
    (k : ℕ) < demand b p ↔ p ≤ b k := by
  rw [demand_eq_card]
  constructor
  · intro h
    by_contra hk
    have hsub : (Finset.univ.filter fun l => p ≤ b l) ⊆ Finset.Iio k := fun l hl => by
      rw [Finset.mem_Iio]
      by_contra hkl
      exact hk ((Finset.mem_filter.1 hl).2.trans (hb (not_lt.1 hkl)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun l => p ≤ b l := fun l hl =>
      Finset.mem_filter.2 ⟨Finset.mem_univ l, h.trans (hb (Finset.mem_Iic.1 hl))⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- **(12.1)** (Krishna, p. 174): `d(p) = max {k : p ≤ b_k}`, where the maximum is `0` if `p`
exceeds all bids. -/
theorem equation_12_1 {b : Fin K → ℝ} (hb : Antitone b) (p : ℝ) :
    IsGreatest {m : ℕ | m = 0 ∨ ∃ k : Fin K, (k : ℕ) + 1 = m ∧ p ≤ b k} (demand b p) := by
  constructor
  · rcases Nat.eq_zero_or_pos (demand b p) with h | h
    · exact Or.inl h
    · have hle := demand_le b p
      refine Or.inr ⟨⟨demand b p - 1, by omega⟩, by simp only; omega, ?_⟩
      rw [← lt_demand_iff hb]
      simp only
      omega
  · rintro m (rfl | ⟨k, rfl, hk⟩)
    · exact Nat.zero_le _
    · exact (lt_demand_iff hb k p).2 hk

/-- The range of the demand function in (12.1) must include `0`: at a price above all bids nothing
is demanded. -/
theorem equation_12_1_range {b : Fin K → ℝ} {p : ℝ} (h : ∀ k, b k < p) : demand b p = 0 := by
  rw [demand_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ => not_le.2 (h k)

/-- **p. 175** (Krishna): if `b_k > b_{k+1}`, exactly `k` units are demanded at the prices `p` with
`b_{k+1} < p ≤ b_k`, and only at these. -/
theorem claim_12_demand_eq_iff {b : Fin K → ℝ} (hb : Antitone b) {n : ℕ} (hn : n ≤ K) (p : ℝ) :
    demand b p = n ↔
      (∀ k : Fin K, (k : ℕ) + 1 = n → p ≤ b k) ∧ ∀ k : Fin K, (k : ℕ) = n → b k < p := by
  constructor
  · rintro rfl
    refine ⟨fun k hk => (lt_demand_iff hb k p).1 (by omega), fun k hk => ?_⟩
    rw [← not_le, ← lt_demand_iff hb]
    omega
  · rintro ⟨h1, h2⟩
    have hle := demand_le b p
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have := h2 ⟨n, by omega⟩ rfl
      rw [← not_le, ← lt_demand_iff hb] at this
      exact this h
    · have := h1 ⟨n - 1, by omega⟩ (by simp only; omega)
      rw [← lt_demand_iff hb] at this
      simp only at this
      omega

/-- **p. 175** (Krishna): demand is nonincreasing in the price. -/
theorem claim_12_demand_antitone (b : Fin K → ℝ) : Antitone (demand b) := by
  intro p q hpq
  rw [demand_eq_card, demand_eq_card]
  exact Finset.card_le_card fun k hk =>
    Finset.mem_filter.2 ⟨Finset.mem_univ k, hpq.trans (Finset.mem_filter.1 hk).2⟩

/-- The bids can be recovered from the demand function: `b_k` is the highest price at which at least
`k` units are demanded. -/
theorem isGreatest_demand {b : Fin K → ℝ} (hb : Antitone b) (k : Fin K) :
    IsGreatest {p | (k : ℕ) < demand b p} (b k) :=
  ⟨(lt_demand_iff hb k _).2 le_rfl, fun p hp => (lt_demand_iff hb k p).1 hp⟩

/-- The demand functions on the prices `p ≥ 0`: nonincreasing functions with values in
`{0, …, K}`, equal to `K` at the price `0` and to `0` at high prices, and such that for every `m`
there is a highest price at which `m ≥ 1` units are demanded if there is any. -/
structure IsDemandFunction (K : ℕ) (d : NNReal → ℕ) : Prop where
  antitone : Antitone d
  zero : d 0 = K
  closed : ∀ m, IsClosed {p | m ≤ d p}
  eventually : ∃ p, d p = 0

/-- **p. 175** (Krishna): submitting a bid vector is equivalent to submitting a demand function.
Mapping a vector of nonnegative decreasing bids to its demand function on the prices `p ≥ 0` is a
one-to-one correspondence between these vectors and the demand functions. -/
theorem demand_bijOn (K : ℕ) :
    Set.BijOn (fun (b : Fin K → ℝ) (p : NNReal) => demand b p)
      {b | Antitone b ∧ ∀ k, 0 ≤ b k} {d | IsDemandFunction K d} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro b ⟨hb, h0⟩
    refine ⟨fun p q hpq => claim_12_demand_antitone b hpq, ?_, fun m => ?_, ?_⟩
    · change demand b ((0 : NNReal) : ℝ) = K
      rw [NNReal.coe_zero, demand_eq_card, Finset.filter_true_of_mem fun k _ => h0 k]
      simp
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rcases Nat.lt_or_ge K m with hK | hK
        · convert isClosed_empty
          rw [Set.eq_empty_iff_forall_notMem]
          exact fun p hp => absurd (le_trans hp (demand_le b p)) (not_le.2 hK)
        · have : {p : NNReal | m ≤ demand b p} = {p : NNReal | (p : ℝ) ≤ b ⟨m - 1, by omega⟩} := by
            ext p
            change m ≤ demand b p ↔ (p : ℝ) ≤ b ⟨m - 1, by omega⟩
            rw [← lt_demand_iff hb]
            simp only
            omega
          change IsClosed {p : NNReal | m ≤ demand b p}
          rw [this]
          exact isClosed_le NNReal.continuous_coe continuous_const
    · obtain ⟨q, hq⟩ : ∃ q : ℝ, ∀ k, b k < q := by
        obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
        exact ⟨M + 1, fun k => (hM ⟨k, rfl⟩).trans_lt (lt_add_one M)⟩
      exact ⟨q.toNNReal, equation_12_1_range fun k => (hq k).trans_le (Real.le_coe_toNNReal q)⟩
  · rintro b ⟨hb, hb0⟩ b' ⟨hb', hb0'⟩ h
    have key : ∀ (c c' : Fin K → ℝ), Antitone c → Antitone c' → (∀ k, 0 ≤ c k) →
        (∀ p : NNReal, demand c p = demand c' p) → ∀ k, c k ≤ c' k := by
      intro c c' hc hc' h0 he k
      have : demand c (c k) = demand c' (c k) := he ⟨c k, h0 k⟩
      rw [← lt_demand_iff hc', ← this, lt_demand_iff hc]
    exact funext fun k => le_antisymm (key b b' hb hb' hb0 (fun p => congrFun h p) k)
      (key b' b hb' hb hb0' (fun p => (congrFun h p).symm) k)
  · intro d hd
    obtain ⟨q, hq⟩ := hd.eventually
    have hset : ∀ k : Fin K, ∃ m : NNReal, IsGreatest {p | (k : ℕ) + 1 ≤ d p} m := by
      intro k
      have hne : ({p | (k : ℕ) + 1 ≤ d p} : Set NNReal).Nonempty :=
        ⟨0, show (k : ℕ) + 1 ≤ d 0 by rw [hd.zero]; exact k.2⟩
      have hsub : {p | (k : ℕ) + 1 ≤ d p} ⊆ Set.Icc 0 q := by
        intro p hp
        refine ⟨zero_le, ?_⟩
        by_contra hpq
        have h1 := hd.antitone (not_le.1 hpq).le
        have h2 : (k : ℕ) + 1 ≤ d p := hp
        rw [hq] at h1
        omega
      exact ((isCompact_Icc.of_isClosed_subset (hd.closed _) hsub)).exists_isGreatest hne
    choose m hm using hset
    have hanti : Antitone fun k => (m k : ℝ) := by
      intro k l hkl
      have h1 : (l : ℕ) + 1 ≤ d (m l) := (hm l).1
      have h2 : (k : ℕ) ≤ l := hkl
      exact NNReal.coe_le_coe.2 ((hm k).2 (show (k : ℕ) + 1 ≤ d (m l) by omega))
    refine ⟨fun k => m k, ⟨hanti, fun k => (m k).2⟩, ?_⟩
    funext p
    have hiff : ∀ k : Fin K, (k : ℕ) < demand (fun k => (m k : ℝ)) p ↔ (k : ℕ) < d p := by
      intro k
      rw [lt_demand_iff hanti, NNReal.coe_le_coe]
      exact ⟨fun h => lt_of_lt_of_le (hm k).1 (hd.antitone h), fun h => (hm k).2 h⟩
    have h1 := demand_le (fun k => (m k : ℝ)) p
    have h2 : d p ≤ K := hd.zero ▸ hd.antitone zero_le
    change demand (fun k => (m k : ℝ)) p = d p
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact lt_irrefl _ ((hiff ⟨d p, by omega⟩).1 h)
    · exact lt_irrefl _ ((hiff ⟨demand (fun k => (m k : ℝ)) p, by omega⟩).2 h)

/-! ### Many bidders -/

variable {ι : Type*} [Fintype ι]

/-- Krishna, p. 176: the aggregate demand `d(p) = ∑_i d^i(p)`. -/
noncomputable def aggregateDemand (b : ι → Fin K → ℝ) (p : ℝ) : ℕ := ∑ i, demand (b i) p

/-- Aggregate demand at `p` is the number of all bids of at least `p`. -/
theorem aggregateDemand_eq_card (b : ι → Fin K → ℝ) (p : ℝ) :
    aggregateDemand b p = (Finset.univ.filter fun c : ι × Fin K => p ≤ b c.1 c.2).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [demand_eq_card, Finset.card_filter]

/-- Aggregate demand is nonincreasing in the price. -/
theorem aggregateDemand_antitone (b : ι → Fin K → ℝ) : Antitone (aggregateDemand b) :=
  fun _ _ hpq => Finset.sum_le_sum fun i _ => claim_12_demand_antitone (b i) hpq

/-- Krishna, p. 177: the market-clearing price of the uniform-price auction, the highest losing bid.
It is the `(K+1)`-st highest of all `N K` bids. -/
noncomputable def clearingPrice (b : ι → Fin K → ℝ) : ℝ :=
  orderStat (K + 1) fun c : ι × Fin K => b c.1 c.2

/-- The lowest winning bid, the `K`-th highest of all bids. -/
noncomputable def lowestWinningBid (b : ι → Fin K → ℝ) : ℝ :=
  orderStat K fun c : ι × Fin K => b c.1 c.2

/-- With at least two bidders and at least one unit there are more bids than units. -/
theorem succ_le_card_bids [Nontrivial ι] (hK : 0 < K) : K + 1 ≤ Fintype.card (ι × Fin K) := by
  have : 1 < Fintype.card ι := Fintype.one_lt_card
  rw [Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- **p. 177** (Krishna): supply equals demand at the prices between the highest losing and the
lowest winning bid. With the demand function (12.1) this includes the lowest winning bid but not
the highest losing bid, at which demand exceeds supply. -/
theorem demand_eq_supply_iff [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) (p : ℝ) :
    aggregateDemand b p = K ↔ clearingPrice b < p ∧ p ≤ lowestWinningBid b := by
  have h1 := succ_le_card_bids (ι := ι) hK
  rw [aggregateDemand_eq_card, clearingPrice, lowestWinningBid,
    le_orderStat_iff hK (by omega), ← not_le, le_orderStat_iff (by omega) h1]
  omega

/-- **p. 177** (Krishna), with (12.1): at the market-clearing price itself, the highest losing bid,
more than `K` units are demanded. -/
theorem claim_12_clearing_printed_false [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) :
    K < aggregateDemand b (clearingPrice b) := by
  have h1 := succ_le_card_bids (ι := ι) hK
  rw [aggregateDemand_eq_card]
  exact (le_orderStat_iff (by omega) h1 _ _).1 le_rfl

/-- The highest losing bid is at most the lowest winning bid. -/
theorem clearingPrice_le_lowestWinningBid [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) :
    clearingPrice b ≤ lowestWinningBid b :=
  orderStat_anti hK (Nat.le_succ K) (succ_le_card_bids hK) _

variable [DecidableEq ι]

/-- **(12.2)** (Krishna, p. 176): the residual supply `s^{-i}(p) = max(K - ∑_{j ≠ i} d^j(p), 0)`.
Subtraction of natural numbers is truncated at `0`; see `equation_12_2`. -/
noncomputable def residualSupply (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) : ℕ :=
  K - ∑ j ∈ Finset.univ.erase i, demand (b j) p

/-- **(12.2)** (Krishna, p. 176), in the integers. -/
theorem equation_12_2 (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    (residualSupply b i p : ℤ) =
      max ((K : ℤ) - ∑ j ∈ Finset.univ.erase i, (demand (b j) p : ℤ)) 0 := by
  unfold residualSupply
  rw [← Nat.cast_sum]
  omega

/-- **p. 176** (Krishna): the residual supply is nondecreasing in the price. -/
theorem claim_12_residualSupply_monotone (b : ι → Fin K → ℝ) (i : ι) :
    Monotone (residualSupply b i) := fun _ _ hpq =>
  Nat.sub_le_sub_left (Finset.sum_le_sum fun j _ => claim_12_demand_antitone (b j) hpq) K

theorem residualSupply_le (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) : residualSupply b i p ≤ K :=
  Nat.sub_le _ _

/-- Krishna, p. 177: the vector `c^{-i}` of competing bids facing bidder `i`: the `K` highest of the
`(N - 1) K` bids of the others, in decreasing order. -/
noncomputable def competing (b : ι → Fin K → ℝ) (i : ι) (k : Fin K) : ℝ :=
  orderStat (k + 1) fun c : {j // j ≠ i} × Fin K => b c.1 c.2

/-- With at least two bidders everybody faces at least `K` competing bids. -/
theorem le_card_rivalBids [Nontrivial ι] (i : ι) :
    K ≤ Fintype.card ({j // j ≠ i} × Fin K) := by
  have h : 1 < Fintype.card ι := Fintype.one_lt_card
  have h2 : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  rw [Fintype.card_prod, Fintype.card_fin, h2]
  exact Nat.le_mul_of_pos_left K (by omega)

theorem competing_antitone [Nontrivial ι] (b : ι → Fin K → ℝ) (i : ι) :
    Antitone (competing b i) := fun k l hkl =>
  orderStat_anti (by omega) (by have : (k : ℕ) ≤ l := hkl; omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i)) _

/-- The competing bids do not depend on bidder `i`'s own bids. -/
theorem competing_congr {b b' : ι → Fin K → ℝ} {i : ι} (h : ∀ j, j ≠ i → b j = b' j) :
    competing b i = competing b' i := by
  funext k
  unfold competing
  congr 1
  funext c
  rw [h c.1 c.1.2]

theorem competing_update (b : ι → Fin K → ℝ) (i : ι) (a : Fin K → ℝ) :
    competing (Function.update b i a) i = competing b i :=
  competing_congr fun _ hj => Function.update_of_ne hj a b

/-- Competing bids are nonnegative if the bids are. -/
theorem competing_nonneg [Nontrivial ι] {b : ι → Fin K → ℝ} (hb : ∀ j k, 0 ≤ b j k) (i : ι)
    (k : Fin K) : 0 ≤ competing b i k := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := k + 1) (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  exact (hb _ _).trans_eq hc.symm

/-- The number of bids of at least `p` of the others. -/
theorem sum_demand_others (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    ∑ j ∈ Finset.univ.erase i, demand (b j) p =
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => p ≤ b c.1 c.2).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∑ j ∈ Finset.univ.erase i, demand (b j) p =
      ∑ j : {j // j ≠ i}, demand (b j) p := by
    rw [← Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp)
      fun j => demand (b j) p]
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [demand_eq_card, Finset.card_filter]

/-- Residual supply at `p` exceeds `k` iff `p` is above the bid that must be defeated to win unit
`k`. So `k ↦ c_{K-k+1}` is the inverse of the residual supply function. -/
theorem lt_residualSupply_iff [Nontrivial ι] (b : ι → Fin K → ℝ) (i : ι) (k : Fin K) (p : ℝ) :
    (k : ℕ) < residualSupply b i p ↔ competing b i (Fin.rev k) < p := by
  have hk := k.2
  have h := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  rw [← not_le (a := p), competing, le_orderStat_iff (by omega) h, residualSupply,
    sum_demand_others, Fin.val_rev]
  omega

/-- **(12.3)** (Krishna, p. 177): `s^{-i}(p) = K - max {k : c_k^{-i} ≥ p}`. The maximum is the
demand function of the vector of competing bids, so it is `0` if `p` exceeds all of them. -/
theorem equation_12_3 [Nontrivial ι] (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    residualSupply b i p = K - demand (competing b i) p ∧
      IsGreatest {m : ℕ | m = 0 ∨ ∃ k : Fin K, (k : ℕ) + 1 = m ∧ p ≤ competing b i k}
        (demand (competing b i) p) := by
  refine ⟨?_, equation_12_1 (competing_antitone b i) p⟩
  have h1 := residualSupply_le b i p
  have h2 := demand_le (competing b i) p
  have hiff : ∀ k : Fin K, (k : ℕ) < residualSupply b i p ↔
      ¬ ((Fin.rev k : Fin K) : ℕ) < demand (competing b i) p := fun k => by
    rw [lt_residualSupply_iff, lt_demand_iff (competing_antitone b i), not_le]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (hiff ⟨residualSupply b i p, by omega⟩).2 (by rw [Fin.val_rev]; simp only; omega)
    simp only [lt_irrefl] at this
  · have := (hiff ⟨K - demand (competing b i) p, by omega⟩).1 h
    rw [Fin.val_rev] at this
    simp only at this
    omega

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The standard allocation of `K` units

Krishna, *Auction Theory*, §12.1 (pp. 175-178): in a standard auction the `K` highest of the `N K`
bids win, and a bidder gets as many units as he has winning bids.

* `IsWinning b S`: the set `S` of bids `(i, k)` consists of `K` bids none of which is lower than a
  bid outside `S`. If there are ties at the margin there are several such sets.
* `winningSets b`, `tieAverage b f`: **the tie rule**. Each set of `K` highest bids is equally
  likely; `tieAverage b f` is the expectation of `f S` over this draw. With one unit this gives
  each highest bidder the same chance, the rule of Chapter 2.
* `units S i`: the number of units that bidder `i` gets.
* `IsWinning.competing_le`, `IsWinning.le_competing`, `exists_isWinning_units`: the units that
  bidder `i` can get at the bids `b` are the numbers `n` with `b_k ≥ c_{K-k+1}` for `k ≤ n` and
  `b_k ≤ c_{K-k+1}` for `k > n`. `claim_12_units_iff`: he gets exactly `n` units for sure iff
  `b_n > c_{K-n+1}` and `b_{n+1} < c_{K-n}`.
* `claim_12_price_a`, `claim_12_price_b`: the two formulas for the highest losing bid.

Results that hold for every set of winning bids do not depend on the tie rule.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ}

/-! ### Winning bids -/

/-- Krishna, p. 175: `S` is a set of `K` winning bids at the bids `b`: no bid outside `S` is higher
than a bid in `S`. The pair `(i, k)` stands for bidder `i`'s bid for his unit `k`. -/
structure IsWinning (b : ι → Fin K → ℝ) (S : Finset (ι × Fin K)) : Prop where
  card : S.card = K
  le : ∀ s ∈ S, ∀ t, t ∉ S → b t.1 t.2 ≤ b s.1 s.2

/-- The number of units that bidder `i` gets when the winning bids are `S`. -/
def units [DecidableEq ι] (S : Finset (ι × Fin K)) (i : ι) : ℕ :=
  (S.filter fun c => c.1 = i).card

/-- If at most `K` bids exceed `q` and at least `K` bids reach it, the sets of winning bids are the
sets of `K` bids that contain all bids above `q` and no bid below `q`. -/
theorem isWinning_iff_of_threshold [Fintype ι] {b : ι → Fin K → ℝ} {q : ℝ}
    (h1 : (Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2).card ≤ K)
    (h2 : K ≤ (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2).card)
    (S : Finset (ι × Fin K)) :
    IsWinning b S ↔ S.card = K ∧ (∀ c, q < b c.1 c.2 → c ∈ S) ∧ ∀ c ∈ S, q ≤ b c.1 c.2 := by
  classical
  constructor
  · intro h
    refine ⟨h.card, fun c hc => ?_, fun c hc => ?_⟩
    · by_contra hcS
      have hsub : insert c S ⊆ Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2 := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ s, ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hc
        · exact hc.trans_le (h.le s hs c hcS)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hcS, h.card] at this
      omega
    · by_contra hcq
      rw [not_le] at hcq
      have hsub : (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2) ⊆ S.erase c := by
        intro s hs
        have hs' := (Finset.mem_filter.1 hs).2
        refine Finset.mem_erase.2 ⟨fun h' => ?_, ?_⟩
        · rw [h'] at hs'; exact absurd hs' (not_le.2 hcq)
        · by_contra hsS
          exact absurd (hs'.trans (h.le c hc s hsS)) (not_le.2 hcq)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hc, h.card] at this
      have := Finset.card_pos.2 ⟨c, hc⟩
      rw [h.card] at this
      omega
  · rintro ⟨hc, ha, hb⟩
    refine ⟨hc, fun s hs t ht => ?_⟩
    exact (not_lt.1 fun h' => ht (ha t h')).trans (hb s hs)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem units_le (S : Finset (ι × Fin K)) (i : ι) : units S i ≤ K := by
  have h : (S.filter fun c => c.1 = i).card ≤ (Finset.univ : Finset (Fin K)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun c _ => Finset.mem_coe.2 (Finset.mem_univ _))
      fun c hc d hd hcd => ?_
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
    exact Prod.ext (h1.trans h2.symm) hcd
  simpa [units] using h

/-- All bids in `S` are somebody's. -/
theorem sum_units (S : Finset (ι × Fin K)) : ∑ i, units S i = S.card :=
  (Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_coe.2 (Finset.mem_univ c.1)).symm

/-- The units on which bidder `i` wins. -/
def wonUnits (S : Finset (ι × Fin K)) (i : ι) : Finset (Fin K) :=
  Finset.univ.filter fun k => (i, k) ∈ S

omit [Fintype ι] in
theorem card_wonUnits (S : Finset (ι × Fin K)) (i : ι) : (wonUnits S i).card = units S i := by
  refine Finset.card_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun k _ l _ h => ?_) fun c hc => ?_
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2, rfl⟩
  · exact (Prod.ext_iff.1 h).2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    subst h2
    exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- The winning bids of the others. -/
def rivalWins (S : Finset (ι × Fin K)) (i : ι) : Finset ({j // j ≠ i} × Fin K) :=
  Finset.univ.filter fun c => (c.1.1, c.2) ∈ S

theorem card_rivalWins (S : Finset (ι × Fin K)) (i : ι) :
    (rivalWins S i).card + units S i = S.card := by
  have h : (rivalWins S i).card = (S.filter fun c => ¬ c.1 = i).card := by
    refine Finset.card_bij (fun c _ => (c.1.1, c.2)) (fun c hc => ?_) (fun c _ d _ h => ?_)
      fun c hc => ?_
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).2, c.1.2⟩
    · exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      exact ⟨(⟨c.1, h2⟩, c.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [h, units, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-! ### How many units a bidder can get -/

omit [Fintype ι] in
/-- If more than `k` units are won, some bid for a unit of rank at least `k` wins. -/
theorem exists_won_ge {S : Finset (ι × Fin K)} {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    ∃ l, k ≤ l ∧ (i, l) ∈ S := by
  by_contra hn
  push Not at hn
  have hsub : wonUnits S i ⊆ Finset.Iio k := fun l hl => by
    rw [Finset.mem_Iio]
    by_contra hkl
    exact hn l (not_lt.1 hkl) (Finset.mem_filter.1 hl).2
  have := Finset.card_le_card hsub
  rw [card_wonUnits, Fin.card_Iio] at this
  omega

omit [Fintype ι] in
/-- If at most `k` units are won, some bid for a unit of rank at most `k` loses. -/
theorem exists_lost_le {S : Finset (ι × Fin K)} {i : ι} {k : Fin K} (h : units S i ≤ k) :
    ∃ l, l ≤ k ∧ (i, l) ∉ S := by
  by_contra hn
  push Not at hn
  have hsub : Finset.Iic k ⊆ wonUnits S i := fun l hl =>
    Finset.mem_filter.2 ⟨Finset.mem_univ l, hn l (Finset.mem_Iic.1 hl)⟩
  have := Finset.card_le_card hsub
  rw [card_wonUnits, Fin.card_Iic] at this
  omega

variable [Nontrivial ι]

/-- **p. 177** (Krishna): a bidder who wins more than `k` units bids at least `c_{K-k}` for unit
`k` (from `0`): his bid for each unit he wins is at least the competing bid it must defeat. -/
theorem IsWinning.competing_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    competing b i (Fin.rev k) ≤ b i k := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have h1 := (le_orderStat_iff (by omega) hc _ _).1
    (show competing b i (Fin.rev k) ≤ orderStat ((Fin.rev k : ℕ) + 1) _ from le_rfl)
  have h2 := card_rivalWins S i
  rw [hS.card] at h2
  rw [Fin.val_rev] at h1
  have hk := k.2
  obtain ⟨t, ht, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := rivalWins S i) (lt_of_lt_of_le (by omega) h1)
  obtain ⟨l, hl, hlS⟩ := exists_won_ge h
  have h3 := hS.le _ hlS (t.1.1, t.2)
    fun h' => htS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  have h4 := (Finset.mem_filter.1 ht).2
  have h5 := hb i hl
  simp only at h3
  linarith

/-- **p. 177** (Krishna): a bidder who wins at most `k` units bids at most `c_{K-k}` for unit `k`
(from `0`): no losing bid exceeds the competing bid it would have to defeat. -/
theorem IsWinning.le_competing {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : units S i ≤ k) :
    b i k ≤ competing b i (Fin.rev k) := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have h1 := (orderStat_le_iff (by omega) hc _ _).1
    (show orderStat ((Fin.rev k : ℕ) + 1) _ ≤ competing b i (Fin.rev k) from le_rfl)
  have h2 := card_rivalWins S i
  rw [hS.card] at h2
  rw [Fin.val_rev] at h1
  have hk := k.2
  obtain ⟨t, ht, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := rivalWins S i) (lt_of_lt_of_le h1 (by omega))
  obtain ⟨l, hl, hlS⟩ := exists_lost_le h
  have h3 := hS.le (t.1.1, t.2) (Finset.mem_filter.1 ht).2 _ hlS
  have h4 : b t.1 t.2 ≤ competing b i (Fin.rev k) := by
    by_contra h'
    exact htS (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h'⟩)
  have h5 := hb i hl
  simp only at h3
  linarith

/-- Every number `n` of units that is compatible with the competing bids is what bidder `i` gets at
some set of winning bids. -/
theorem exists_isWinning_units (b : ι → Fin K → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι) {n : ℕ}
    (hn : n ≤ K) (h1 : ∀ k : Fin K, (k : ℕ) < n → competing b i (Fin.rev k) ≤ b i k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → b i k ≤ competing b i (Fin.rev k)) :
    ∃ S, IsWinning b S ∧ units S i = n := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ({j // j ≠ i} × Fin K) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_antitone_equiv hm fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  have hcard : K ≤ m := hm ▸ le_card_rivalBids (K := K) i
  have hcomp : ∀ k : Fin K, competing b i k = b (e ⟨k, k.2.trans_le hcard⟩).1.1
      (e ⟨k, k.2.trans_le hcard⟩).2 := fun k =>
    orderStat_eq_of_antitone (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2) e he
      ⟨k, k.2.trans_le hcard⟩
  set S : Finset (ι × Fin K) := Finset.univ.filter fun c =>
    (c.1 = i ∧ (c.2 : ℕ) < n) ∨ ∃ h : c.1 ≠ i, (e.symm (⟨c.1, h⟩, c.2) : ℕ) < K - n with hSdef
  have hown : ∀ k, (i, k) ∈ S ↔ (k : ℕ) < n := fun k => by simp [hSdef]
  have hother : ∀ l : Fin m, ((e l).1.1, (e l).2) ∈ S ↔ (l : ℕ) < K - n := fun l => by
    have hne := (e l).1.2
    simp [hSdef, hne]
  have hrep : ∀ c : ι × Fin K, c.1 ≠ i → ∃ l : Fin m, c = ((e l).1.1, (e l).2) := fun c hc =>
    ⟨e.symm (⟨c.1, hc⟩, c.2), by simp⟩
  have hu : units S i = n := by
    rw [← card_wonUnits]
    have : wonUnits S i = Finset.univ.filter fun k : Fin K => (k : ℕ) < n := by
      ext k; simp only [wonUnits, Finset.mem_filter, hown]
    rw [this, Fin.card_filter_val_lt]
    omega
  have hr : (rivalWins S i).card = K - n := by
    have : (rivalWins S i).card = (Finset.univ.filter fun l : Fin m => (l : ℕ) < K - n).card := by
      refine (Finset.card_bij (fun l _ => e l) (fun l hl => ?_) (fun l _ l' _ h => e.injective h)
        fun c hc => ⟨e.symm c, ?_, e.apply_symm_apply c⟩).symm
      · exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, (hother l).2 (Finset.mem_filter.1 hl).2⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hother (e.symm c)).1 ?_⟩
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.1 hc).2
    rw [this, Fin.card_filter_val_lt]
    omega
  refine ⟨S, ⟨?_, ?_⟩, hu⟩
  · have := card_rivalWins S i
    omega
  · -- `z` is a bid that separates winners and losers
    have hin : ∀ l : Fin m, (l : ℕ) < K - n → ∀ k : Fin K, (k : ℕ) + l + 1 = K →
        competing b i (Fin.rev k) = b (e l).1.1 (e l).2 := fun l hl k hk => by
      have : (⟨(Fin.rev k : Fin K), (Fin.rev k).2.trans_le hcard⟩ : Fin m) = l :=
        Fin.ext (by rw [Fin.val_rev]; omega)
      rw [hcomp, this]
    rintro ⟨j, k⟩ hs ⟨j', k'⟩ ht
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'
      rw [hown] at hs ht
      have h3 : k ≤ k' := Fin.le_def.2 (by omega)
      exact hb _ h3
    · subst hj
      obtain ⟨l, hl⟩ := hrep (j', k') hj'
      rw [hl] at ht ⊢
      rw [hown] at hs
      rw [hother] at ht
      have hn0 : n - 1 < K := by omega
      have h3 := h1 ⟨n - 1, hn0⟩ (by simp only; omega)
      rw [hcomp] at h3
      have h4 : (⟨(Fin.rev ⟨n - 1, hn0⟩ : Fin K), (Fin.rev _).2.trans_le hcard⟩ : Fin m) ≤ l :=
        Fin.le_def.2 (by rw [Fin.val_rev]; simp only; omega)
      have h5 : k ≤ ⟨n - 1, hn0⟩ := Fin.le_def.2 (by simp only; omega)
      exact (he h4).trans (h3.trans (hb _ h5))
    · subst hj'
      obtain ⟨l, hl⟩ := hrep (j, k) hj
      rw [hl] at hs ⊢
      rw [hown] at ht
      rw [hother] at hs
      have hn0 : n < K := by omega
      have h3 := h2 ⟨n, hn0⟩ le_rfl
      rw [hcomp] at h3
      have h4 : l ≤ (⟨(Fin.rev ⟨n, hn0⟩ : Fin K), (Fin.rev _).2.trans_le hcard⟩ : Fin m) :=
        Fin.le_def.2 (by rw [Fin.val_rev]; simp only; omega)
      have h5 : (⟨n, hn0⟩ : Fin K) ≤ k' := Fin.le_def.2 (by simp only; omega)
      exact (hb _ h5).trans (h3.trans (he h4))
    · obtain ⟨l, hl⟩ := hrep (j, k) hj
      obtain ⟨l', hl'⟩ := hrep (j', k') hj'
      rw [hl] at hs ⊢
      rw [hl'] at ht ⊢
      rw [hother] at hs ht
      have h3 : l ≤ l' := Fin.le_def.2 (by omega)
      exact he h3

omit [DecidableEq ι] [Fintype ι] [Nontrivial ι] in
/-- There is always a set of winning bids. -/
theorem exists_isWinning [Finite ι] [Nonempty ι] (b : ι → Fin K → ℝ) : ∃ S, IsWinning b S := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := exists_antitone_equiv (rfl : Fintype.card (ι × Fin K) = _)
    fun c => b c.1 c.2
  have hK : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  refine ⟨(Finset.univ.filter fun l : Fin (Fintype.card (ι × Fin K)) => (l : ℕ) < K).map
    e.toEmbedding, ⟨?_, fun s hs t ht => ?_⟩⟩
  · rw [Finset.card_map, Fin.card_filter_val_lt]; omega
  · have hs' : (e.symm s : ℕ) < K := by simpa using hs
    have ht' : ¬ (e.symm t : ℕ) < K := by simpa using ht
    have := he (show e.symm s ≤ e.symm t from Fin.le_def.2 (by omega))
    simpa using this

/-- **p. 177** (Krishna): bidder `i` wins exactly `n` units, however ties are broken, iff
`b_n > c_{K-n+1}` and `b_{n+1} < c_{K-n}`. The first condition is void for `n = 0` and the second
for `n = K`. -/
theorem claim_12_units_iff (b : ι → Fin K → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι) {n : ℕ}
    (hn : n ≤ K) :
    (∀ S, IsWinning b S → units S i = n) ↔
      (∀ k : Fin K, (k : ℕ) + 1 = n → competing b i (Fin.rev k) < b i k) ∧
        ∀ k : Fin K, (k : ℕ) = n → b i k < competing b i (Fin.rev k) := by
  have hc := competing_antitone b i
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_isWinning b
    have hSn := h S hS
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h1 := hS.competing_le hb (k := k) (i := i) (by omega)
      refine lt_of_le_of_ne h1 fun heq => ?_
      obtain ⟨T, hT, hTn⟩ := exists_isWinning_units b hb i (n := k) k.2.le
        (fun l hl => hS.competing_le hb (by omega)) fun l hl => by
          rcases Nat.eq_or_lt_of_le hl with h' | h'
          · rw [← Fin.ext h', heq]
          · exact hS.le_competing hb (by omega)
      have := h T hT
      omega
    · have h1 := hS.le_competing hb (k := k) (i := i) (by omega)
      refine lt_of_le_of_ne h1 fun heq => ?_
      obtain ⟨T, hT, hTn⟩ := exists_isWinning_units b hb i (n := k + 1) k.2
        (fun l hl => by
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hl) with h' | h'
          · rw [Fin.ext h', heq]
          · exact hS.competing_le hb (by omega))
        fun l hl => hS.le_competing hb (by omega)
      have := h T hT
      omega
  · rintro ⟨h1, h2⟩ S hS
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have hu := units_le S i
      have h3 := h2 ⟨n, by omega⟩ rfl
      exact absurd (hS.competing_le hb (k := ⟨n, by omega⟩) h) (not_le.2 h3)
    · have h3 := h1 ⟨n - 1, by omega⟩ (by simp only; omega)
      exact absurd (hS.le_competing hb (k := ⟨n - 1, by omega⟩) (i := i)
        (by simp only; omega)) (not_le.2 h3)

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- At any set of winning bids, the losing bids are at most and the winning bids are at least the
clearing price. -/
theorem IsWinning.clearingPrice_spec (hK : 0 < K) {b : ι → Fin K → ℝ}
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) :
    (∀ c, c ∉ S → b c.1 c.2 ≤ clearingPrice b) ∧ (∀ c ∈ S, clearingPrice b ≤ b c.1 c.2) ∧
      ∃ c, c ∉ S ∧ b c.1 c.2 = clearingPrice b := by
  classical
  have h0 := succ_le_card_bids (ι := ι) hK
  have h1 := (orderStat_le_iff (by omega) h0 (fun c : ι × Fin K => b c.1 c.2) _).1 le_rfl
  have h2 := (le_orderStat_iff (by omega) h0 (fun c : ι × Fin K => b c.1 c.2) _).1 le_rfl
  obtain ⟨-, h3, h4⟩ := (isWinning_iff_of_threshold (q := clearingPrice b)
    (Nat.lt_succ_iff.1 h1) ((Nat.le_succ K).trans h2) S).1 hS
  have h5 : ∀ c, c ∉ S → b c.1 c.2 ≤ clearingPrice b := fun c hc =>
    not_lt.1 fun h => hc (h3 c h)
  refine ⟨h5, h4, ?_⟩
  obtain ⟨c, hc, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S)
    (t := Finset.univ.filter fun c : ι × Fin K => clearingPrice b ≤ b c.1 c.2)
    (by rw [hS.card]; exact h2)
  exact ⟨c, hcS, le_antisymm (h5 c hcS) (Finset.mem_filter.1 hc).2⟩

/-- **p. 178** (Krishna): if bidder `i` wins `n ≥ 1` units, the highest losing bid is
`max(b_{n+1}, c_{K-n+1})`. For `n = K` he has no losing bid, and it is `c_1`. The unit `k` below is
his last winning unit, so `n = k + 1` and `c_{K-n+1}` is `competing b i (Fin.rev k)`. -/
theorem claim_12_price_a {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) {i : ι} {k : Fin K} (hk : units S i = k + 1) :
    (∀ l : Fin K, (l : ℕ) = k + 1 →
      clearingPrice b = max (b i l) (competing b i (Fin.rev k))) ∧
      ((k : ℕ) + 1 = K → clearingPrice b = competing b i (Fin.rev k)) := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  obtain ⟨h1, h2, c, hcS, hc⟩ := hS.clearingPrice_spec hK
  have hcard := (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids (K := K) i)
  have hr := card_rivalWins S i
  rw [hS.card, hk] at hr
  have hkK := k.2
  -- the competing bid is a losing one, or not higher than one
  have hle : competing b i (Fin.rev k) ≤ clearingPrice b := by
    rw [competing, orderStat_le_iff (by omega) hcard, Fin.val_rev]
    refine lt_of_le_of_lt (Finset.card_le_card (t := rivalWins S i) fun t ht => ?_) (by omega)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra htS
    exact absurd (h1 _ htS) (not_le.2 (Finset.mem_filter.1 ht).2)
  -- a losing bid of a rival is at most the competing bid
  have hriv : ∀ d : ι × Fin K, d.1 ≠ i → d ∉ S → b d.1 d.2 ≤ competing b i (Fin.rev k) := by
    intro d hd hdS
    rw [competing, le_orderStat_iff (by omega) hcard, Fin.val_rev]
    have hsub : insert ((⟨d.1, hd⟩, d.2) : {j // j ≠ i} × Fin K) (rivalWins S i) ⊆
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => b d.1 d.2 ≤ b c.1 c.2 := by
      intro t ht
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact le_rfl
      · exact hS.le _ (Finset.mem_filter.1 ht).2 _ hdS
    have hnot : ((⟨d.1, hd⟩, d.2) : {j // j ≠ i} × Fin K) ∉ rivalWins S i :=
      fun h => hdS (Finset.mem_filter.1 h).2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hown : ∀ l : Fin K, (l : ℕ) = k + 1 → b i l ≤ clearingPrice b := by
    intro l hl
    obtain ⟨l', hl', hl'S⟩ := exists_lost_le (S := S) (i := i) (k := l) (by omega)
    exact (hb i hl').trans (h1 _ hl'S)
  constructor
  · intro l hl
    refine le_antisymm ?_ (max_le (hown l hl) hle)
    by_cases hci : c.1 = i
    · rw [← hc]
      by_cases hcl : l ≤ c.2
      · exact le_max_of_le_left (by rw [hci]; exact hb i hcl)
      · -- a losing bid of `i` of rank at most `k` ties with a winning bid of rank above `k`
        obtain ⟨l', hl', hl'S⟩ : ∃ l', l ≤ l' ∧ (i, l') ∈ S := by
          by_contra hn
          push Not at hn
          have hsub : wonUnits S i ⊆ (Finset.Iic k).erase c.2 := fun m hm => by
            have hmS := (Finset.mem_filter.1 hm).2
            refine Finset.mem_erase.2 ⟨fun h' => hcS ?_, Finset.mem_Iic.2 ?_⟩
            · have : c = (i, m) := Prod.ext hci h'.symm
              rwa [this]
            · by_contra hkm
              exact hn m (Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hkm); omega)) hmS
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_Iic.2 (Fin.le_def.2 (by
            have := Fin.lt_def.1 (not_le.1 hcl); omega))), Fin.card_Iic, card_wonUnits] at this
          omega
        exact le_max_of_le_left ((hS.le _ hl'S c hcS).trans (hb i hl'))
    · rw [← hc]
      exact le_max_of_le_right (hriv c hci hcS)
  · intro hkK'
    refine le_antisymm ?_ hle
    have hci : c.1 ≠ i := fun hci => by
      obtain ⟨c1, c2⟩ := c
      simp only at hci
      subst hci
      have h3 : wonUnits S c1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_wonUnits, hk, Fintype.card_fin, hkK'])
      have : c2 ∈ wonUnits S c1 := h3 ▸ Finset.mem_univ c2
      exact hcS (Finset.mem_filter.1 this).2
    rw [← hc]
    exact hriv c hci hcS

/-- **p. 178** (Krishna): if the bidders win `n_i` units, the highest losing bid is
`max_i b^i_{n_i + 1}`. A bidder who wins all `K` units has no losing bid and is left out of the
maximum. -/
theorem claim_12_price_b (hK : 0 < K) {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) :
    IsGreatest {p | ∃ i, ∃ k : Fin K, (k : ℕ) = units S i ∧ p = b i k} (clearingPrice b) := by
  obtain ⟨h1, h2, c, hcS, hc⟩ := hS.clearingPrice_spec hK
  have hub : ∀ i, ∀ k : Fin K, (k : ℕ) = units S i → b i k ≤ clearingPrice b := by
    intro i k hk
    obtain ⟨l', hl', hl'S⟩ := exists_lost_le (S := S) (i := i) (k := k) (by omega)
    exact (hb i hl').trans (h1 _ hl'S)
  refine ⟨?_, ?_⟩
  · have hlt : units S c.1 < K := by
      refine lt_of_le_of_ne (units_le S c.1) fun h => hcS ?_
      have h3 : wonUnits S c.1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_wonUnits, h, Fintype.card_fin])
      have : c.2 ∈ wonUnits S c.1 := h3 ▸ Finset.mem_univ c.2
      exact (Finset.mem_filter.1 this).2
    refine ⟨c.1, ⟨units S c.1, hlt⟩, rfl, le_antisymm ?_ (hub c.1 _ rfl)⟩
    by_cases h : units S c.1 ≤ c.2
    · rw [← hc]; exact hb _ (Fin.le_def.2 h)
    · obtain ⟨l', hl', hl'S⟩ : ∃ l', (⟨units S c.1, hlt⟩ : Fin K) ≤ l' ∧ (c.1, l') ∈ S := by
        by_contra hn
        push Not at hn
        have hsub : wonUnits S c.1 ⊆ (Finset.Iio ⟨units S c.1, hlt⟩).erase c.2 := fun m hm => by
          have hmS := (Finset.mem_filter.1 hm).2
          refine Finset.mem_erase.2 ⟨fun h' => hcS ?_, Finset.mem_Iio.2 ?_⟩
          · have : c = (c.1, m) := Prod.ext rfl h'.symm
            rwa [this]
          · by_contra hkm
            exact hn m (not_lt.1 hkm) hmS
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_Iio.2 (Fin.lt_def.2 (not_le.1 h))),
          Fin.card_Iio, card_wonUnits] at this
        simp only at this
        omega
      rw [← hc]
      exact (hS.le _ hl'S c hcS).trans (hb _ hl')
  · rintro p ⟨i, k, hk, rfl⟩
    exact hub i k hk

/-! ### The tie rule -/

omit [DecidableEq ι] [Nontrivial ι] in
open Classical in
/-- All sets of winning bids at the bids `b`. -/
noncomputable def winningSets (b : ι → Fin K → ℝ) : Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => IsWinning b S

omit [DecidableEq ι] [Nontrivial ι] in
theorem mem_winningSets {b : ι → Fin K → ℝ} {S : Finset (ι × Fin K)} :
    S ∈ winningSets b ↔ IsWinning b S := by
  simp [winningSets]

omit [DecidableEq ι] in
theorem winningSets_nonempty (b : ι → Fin K → ℝ) : (winningSets b).Nonempty :=
  let ⟨S, hS⟩ := exists_isWinning b
  ⟨S, mem_winningSets.2 hS⟩

omit [DecidableEq ι] [Nontrivial ι] in
/-- **The tie rule**: the expectation of `f S` when the set `S` of winning bids is drawn from all
sets of `K` highest bids with equal probability. -/
noncomputable def tieAverage (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) : ℝ :=
  ((winningSets b).card : ℝ)⁻¹ * ∑ S ∈ winningSets b, f S

omit [DecidableEq ι] in
theorem card_winningSets_pos (b : ι → Fin K → ℝ) : (0 : ℝ) < (winningSets b).card := by
  exact_mod_cast Finset.card_pos.2 (winningSets_nonempty b)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_congr {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S = g S) : tieAverage b f = tieAverage b g := by
  unfold tieAverage
  rw [Finset.sum_congr rfl fun S hS => h S (mem_winningSets.1 hS)]

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- An outcome that does not depend on how ties are broken. -/
theorem tieAverage_eq {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → f S = a) : tieAverage b f = a := by
  classical
  have := card_winningSets_pos b
  rw [tieAverage_congr h, tieAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ this.ne', one_mul]

omit [DecidableEq ι] in
theorem tieAverage_const (b : ι → Fin K → ℝ) (a : ℝ) : tieAverage b (fun _ => a) = a :=
  tieAverage_eq fun _ _ => rfl

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_mono {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ g S) : tieAverage b f ≤ tieAverage b g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => h S (mem_winningSets.1 hS))
    (by positivity)

omit [DecidableEq ι] in
theorem tieAverage_le {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ a) : tieAverage b f ≤ a :=
  (tieAverage_mono h).trans_eq (tieAverage_const b a)

omit [DecidableEq ι] in
theorem le_tieAverage {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {a : ℝ}
    (h : ∀ S, IsWinning b S → a ≤ f S) : a ≤ tieAverage b f :=
  (tieAverage_const b a).symm.trans_le (tieAverage_mono h)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_lt {b : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S, IsWinning b S → f S ≤ g S) (h' : ∃ S, IsWinning b S ∧ f S < g S) :
    tieAverage b f < tieAverage b g := by
  obtain ⟨S, hS, hlt⟩ := h'
  have hpos : (0 : ℝ) < (winningSets b).card := by
    exact_mod_cast Finset.card_pos.2 ⟨S, mem_winningSets.2 hS⟩
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun S hS => h S (mem_winningSets.1 hS))
    ⟨S, mem_winningSets.2 hS, hlt⟩) (inv_pos.2 hpos)

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_add (b : ι → Fin K → ℝ) (f g : Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => f S + g S) = tieAverage b f + tieAverage b g := by
  simp only [tieAverage, Finset.sum_add_distrib, mul_add]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_sub (b : ι → Fin K → ℝ) (f g : Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => f S - g S) = tieAverage b f - tieAverage b g := by
  simp only [tieAverage, Finset.sum_sub_distrib, mul_sub]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_mul_const (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) (a : ℝ) :
    tieAverage b (fun S => f S * a) = tieAverage b f * a := by
  simp only [tieAverage, ← Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] [Nontrivial ι] in
theorem tieAverage_sum {κ : Type*} (s : Finset κ) (b : ι → Fin K → ℝ)
    (f : κ → Finset (ι × Fin K) → ℝ) :
    tieAverage b (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, tieAverage b (f i) := by
  simp only [tieAverage]
  rw [Finset.sum_comm, Finset.mul_sum]

omit [DecidableEq ι] in
/-- `|E f| ≤ C` if `|f| ≤ C`. -/
theorem abs_tieAverage_le {b : ι → Fin K → ℝ} {f : Finset (ι × Fin K) → ℝ} {C : ℝ}
    (h : ∀ S, IsWinning b S → |f S| ≤ C) : |tieAverage b f| ≤ C :=
  abs_le.2 ⟨le_tieAverage fun S hS => (abs_le.1 (h S hS)).1,
    tieAverage_le fun S hS => (abs_le.1 (h S hS)).2⟩

omit [DecidableEq ι] in
/-- Some outcome is at least as good as the average. -/
theorem exists_tieAverage_le (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) :
    ∃ S, IsWinning b S ∧ tieAverage b f ≤ f S := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ f (winningSets_nonempty b)
  exact ⟨S, mem_winningSets.1 hS, tieAverage_le fun T hT => hmax T (mem_winningSets.2 hT)⟩

omit [DecidableEq ι] [Nontrivial ι] [Fintype ι] in
/-- The sets of winning bids depend only on the order of the bids. -/
theorem isWinning_congr {b b' : ι → Fin K → ℝ}
    (h : ∀ s t : ι × Fin K, b t.1 t.2 ≤ b s.1 s.2 ↔ b' t.1 t.2 ≤ b' s.1 s.2)
    (S : Finset (ι × Fin K)) : IsWinning b S ↔ IsWinning b' S :=
  ⟨fun hS => ⟨hS.card, fun s hs t ht => (h s t).1 (hS.le s hs t ht)⟩,
    fun hS => ⟨hS.card, fun s hs t ht => (h s t).2 (hS.le s hs t ht)⟩⟩

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient allocations of `K` units

Krishna, *Auction Theory*, §12.1.3 (p. 179), §13.1 (p. 185) and §13.3 (p. 189).

* `totalValue x n`: the total value `x_1 + ⋯ + x_n` of `n` units with marginal values `x`.
* `allocWelfare x q`, `IsEfficientAlloc x q`: an allocation of the `K` units is efficient if no
  allocation of at most `K` units has a higher total value.
* `isEfficientAlloc_iff`: with decreasing nonnegative marginal values, an allocation is efficient
  iff the units go to the `K` highest marginal values.
* `isTop_sum_eq`: the sum of the members of a set of highest values is a sum of order statistics.
* `externality`: `∑_{k ≤ n} c_{K-k+1}` is what the others would gain from the `n` units that bidder
  `i` gets, if he were absent. This is the VCG principle of Chapter 5.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-! ### Sets of highest values -/

variable {α : Type*}

/-- No member of the family outside `S` is higher than one in `S`. -/
def IsTop (x : α → ℝ) (S : Finset α) : Prop := ∀ s ∈ S, ∀ t, t ∉ S → x t ≤ x s

/-- A set of highest values has the largest sum among the sets of at most this size, if the values
are nonnegative or the sizes are equal. -/
theorem IsTop.sum_le {x : α → ℝ} {S T : Finset α} (hS : IsTop x S)
    (h : T.card = S.card ∨ (T.card ≤ S.card ∧ ∀ a, 0 ≤ x a)) : ∑ a ∈ T, x a ≤ ∑ a ∈ S, x a := by
  classical
  have hc : T.card ≤ S.card := h.elim (fun h => h.le) fun h => h.1
  have h1 : (T \ S).card ≤ (S \ T).card := by
    have := Finset.card_sdiff_add_card_inter T S
    have := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at this
    omega
  rw [← Finset.sum_inter_add_sum_sdiff T S x, ← Finset.sum_inter_add_sum_sdiff S T x,
    Finset.inter_comm S T]
  refine add_le_add_right ?_ _
  rcases (S \ T).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at h1
    rw [h1, he]
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ x hne
    have h2 : ∑ a ∈ T \ S, x a ≤ (T \ S).card • x m :=
      Finset.sum_le_card_nsmul _ _ _ fun t ht =>
        hS m (Finset.mem_sdiff.1 hm).1 t (Finset.mem_sdiff.1 ht).2
    have h3 : (S \ T).card • x m ≤ ∑ a ∈ S \ T, x a := Finset.card_nsmul_le_sum _ _ _ hmin
    refine h2.trans (le_trans ?_ h3)
    rcases h with h | h
    · have : (T \ S).card = (S \ T).card := by
        have := Finset.card_sdiff_add_card_inter T S
        have := Finset.card_sdiff_add_card_inter S T
        rw [Finset.inter_comm] at this
        omega
      rw [this]
    · rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h.2 m)

/-- The sum of a set of `n` highest values is `Y₁ + ⋯ + Y_n`. -/
theorem isTop_sum_eq [Fintype α] {x : α → ℝ} {S : Finset α} (hS : IsTop x S) :
    ∑ a ∈ S, x a = ∑ k : Fin S.card, orderStat (k + 1) x := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_equiv (rfl : Fintype.card α = _) x
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  set T : Finset α := (Finset.univ : Finset (Fin S.card)).map
    ((Fin.castLEEmb hle).trans e.toEmbedding) with hT
  have hTc : T.card = S.card := by rw [hT, Finset.card_map]; simp
  have hmem : ∀ a, a ∈ T ↔ (e.symm a : ℕ) < S.card := fun a => by
    rw [hT, Finset.mem_map]
    constructor
    · rintro ⟨k, -, rfl⟩
      simp
    · intro h
      exact ⟨⟨e.symm a, h⟩, Finset.mem_univ _, by simp⟩
  have hTt : IsTop x T := fun s hs t ht => by
    rw [hmem] at hs ht
    have := he (show e.symm s ≤ e.symm t from Fin.le_def.2 (by omega))
    simpa using this
  rw [le_antisymm (hTt.sum_le (Or.inl hTc.symm)) (hS.sum_le (Or.inl hTc)), hT, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (orderStat_eq_of_antitone e he (Fin.castLE hle k)).symm

/-! ### Total values -/

variable {K : ℕ}

/-- Krishna, p. 185: the total value `x_1 + ⋯ + x_n` of `n` units with the marginal values `x`. For
a bid vector it is the amount that the bidder is willing to pay for `n` units (p. 174). -/
noncomputable def totalValue (x : Fin K → ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin K, if (k : ℕ) < n then x k else 0

theorem totalValue_zero (x : Fin K → ℝ) : totalValue x 0 = 0 := by simp [totalValue]

/-- One more unit adds its marginal value. -/
theorem totalValue_succ (x : Fin K → ℝ) (k : Fin K) :
    totalValue x (k + 1) = totalValue x k + x k := by
  have h : ∀ l : Fin K, (if (l : ℕ) < k + 1 then x l else 0) =
      (if (l : ℕ) < k then x l else 0) + if l = k then x l else 0 := by
    intro l
    by_cases hl : l = k
    · subst hl; simp
    · have : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
      by_cases h' : (l : ℕ) < k
      · simp [hl, h', Nat.lt_succ_of_lt h']
      · have h2 : ¬ (l : ℕ) < k + 1 := by omega
        simp [hl, h', h2]
  unfold totalValue
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem totalValue_eq_sum_filter (x : Fin K → ℝ) (n : ℕ) :
    totalValue x n = ∑ k ∈ Finset.univ.filter fun k : Fin K => (k : ℕ) < n, x k :=
  (Finset.sum_filter _ _).symm

/-- The total value as a sum over the units `1, …, n`. -/
theorem totalValue_eq_sum_fin (x : Fin K → ℝ) {n : ℕ} (hn : n ≤ K) :
    totalValue x n = ∑ k : Fin n, x (Fin.castLE hn k) := by
  rw [totalValue_eq_sum_filter]
  refine (Finset.sum_bij (fun k _ => Fin.castLE hn k) (fun k _ => ?_) (fun k _ l _ h => ?_)
    (fun k hk => ?_) fun k _ => rfl).symm
  · simp
  · exact Fin.castLE_injective hn h
  · exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩

theorem totalValue_mono_left {x y : Fin K → ℝ} (h : ∀ k, x k ≤ y k) (n : ℕ) :
    totalValue x n ≤ totalValue y n :=
  Finset.sum_le_sum fun k _ => by split_ifs; exacts [h k, le_rfl]

theorem totalValue_nonneg {x : Fin K → ℝ} (h : ∀ k, 0 ≤ x k) (n : ℕ) : 0 ≤ totalValue x n :=
  Finset.sum_nonneg fun k _ => by split_ifs; exacts [h k, le_rfl]

theorem measurable_totalValue (n : ℕ) : Measurable fun x : Fin K → ℝ => totalValue x n :=
  Finset.measurable_sum _ fun k _ => by
    split_ifs
    exacts [measurable_pi_apply k, measurable_const]

/-- The change in surplus from `m` to `n` units at the prices `p` for the units. -/
theorem totalValue_sub_totalValue (x p : Fin K → ℝ) (n : ℕ) :
    totalValue x n - totalValue p n = totalValue (fun k => x k - p k) n := by
  rw [totalValue, totalValue, totalValue, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The surplus from `n` units is maximal at a number `n` such that the marginal surplus is
nonnegative on the first `n` units and nonpositive on the others. -/
theorem totalValue_le_of_sign {y : Fin K → ℝ} {n : ℕ} (h1 : ∀ k : Fin K, (k : ℕ) < n → 0 ≤ y k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → y k ≤ 0) (m : ℕ) : totalValue y m ≤ totalValue y n :=
  Finset.sum_le_sum fun k _ => by
    split_ifs with hm hn hn
    · exact le_rfl
    · exact h2 k (not_lt.1 hn)
    · exact h1 k hn
    · exact le_rfl

/-! ### Efficient allocations -/

variable {ι : Type*} [Fintype ι]

/-- The total value of the allocation in which bidder `i` gets `q i` units. -/
noncomputable def allocWelfare (x : ι → Fin K → ℝ) (q : ι → ℕ) : ℝ := ∑ i, totalValue (x i) (q i)

/-- Krishna, pp. 188-189: an allocation `q` of all `K` units is **efficient** at the marginal values
`x` if no allocation of at most `K` units has a higher total value. -/
structure IsEfficientAlloc (x : ι → Fin K → ℝ) (q : ι → ℕ) : Prop where
  sum_eq : ∑ i, q i = K
  opt : ∀ q' : ι → ℕ, ∑ i, q' i ≤ K → allocWelfare x q' ≤ allocWelfare x q

open Classical in
/-- The bids for the first `q i` units of every bidder `i`. -/
noncomputable def firstUnits (K : ℕ) (q : ι → ℕ) : Finset (ι × Fin K) :=
  Finset.univ.filter fun c => (c.2 : ℕ) < q c.1

theorem mem_firstUnits {q : ι → ℕ} {c : ι × Fin K} : c ∈ firstUnits K q ↔ (c.2 : ℕ) < q c.1 := by
  simp [firstUnits]

theorem sum_firstUnits (x : ι → Fin K → ℝ) (q : ι → ℕ) :
    ∑ c ∈ firstUnits K q, x c.1 c.2 = allocWelfare x q := by
  rw [firstUnits, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

theorem units_firstUnits [DecidableEq ι] {q : ι → ℕ} {i : ι} (h : q i ≤ K) :
    units (firstUnits K q) i = q i := by
  rw [← card_wonUnits]
  have : wonUnits (firstUnits K q) i = Finset.univ.filter fun k : Fin K => (k : ℕ) < q i := by
    ext k; simp [wonUnits, mem_firstUnits]
  rw [this, Fin.card_filter_val_lt]
  omega

theorem card_firstUnits {q : ι → ℕ} (h : ∀ i, q i ≤ K) : (firstUnits K q).card = ∑ i, q i := by
  classical
  rw [← sum_units]
  exact Finset.sum_congr rfl fun i _ => units_firstUnits (h i)

theorem card_firstUnits_le (q : ι → ℕ) : (firstUnits K q).card ≤ ∑ i, q i := by
  classical
  rw [← sum_units]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← card_wonUnits]
  have : wonUnits (firstUnits K q) i = Finset.univ.filter fun k : Fin K => (k : ℕ) < q i := by
    ext k; simp [wonUnits, mem_firstUnits]
  rw [this, Fin.card_filter_val_lt]
  omega

/-- Awarding every bidder his first units instead of the units in `S` gives a set of winning bids
again, with the same number of units for everybody. -/
theorem IsWinning.firstUnits [DecidableEq ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) : IsWinning b (firstUnits K (units S)) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · rw [card_firstUnits (units_le S), sum_units, hS.card]
  · rw [mem_firstUnits] at hs ht
    obtain ⟨l, hl, hlS⟩ := exists_won_ge hs
    obtain ⟨l', hl', hlS'⟩ := exists_lost_le (not_lt.1 ht)
    exact (hb _ hl').trans ((hS.le _ hlS _ hlS').trans (hb _ hl))

/-- **p. 188** (Krishna): awarding the units to the `K` highest marginal values is efficient. -/
theorem IsWinning.isEfficientAlloc [DecidableEq ι] {x : ι → Fin K → ℝ}
    (hx : ∀ j, Antitone (x j)) (h0 : ∀ j k, 0 ≤ x j k) {S : Finset (ι × Fin K)}
    (hS : IsWinning x S) : IsEfficientAlloc x (units S) := by
  refine ⟨by rw [sum_units, hS.card], fun q hq => ?_⟩
  have h := hS.firstUnits hx
  rw [← sum_firstUnits, ← sum_firstUnits]
  refine IsTop.sum_le (x := fun c : ι × Fin K => x c.1 c.2) (fun s hs t ht => h.le s hs t ht)
    (Or.inr ⟨?_, fun c => h0 c.1 c.2⟩)
  rw [h.card]
  exact (card_firstUnits_le q).trans hq

/-- **p. 189** (Krishna): efficiency demands that the units go to the `K` highest marginal
values. -/
theorem IsEfficientAlloc.isWinning {x : ι → Fin K → ℝ} (hx : ∀ j, Antitone (x j)) {q : ι → ℕ}
    (h : IsEfficientAlloc x q) : IsWinning x (firstUnits K q) := by
  classical
  have hqK : ∀ i, q i ≤ K := fun i =>
    h.sum_eq ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  refine ⟨by rw [card_firstUnits hqK, h.sum_eq], ?_⟩
  rintro ⟨i, k⟩ hs ⟨j, l⟩ ht
  rw [mem_firstUnits] at hs ht
  simp only [not_lt] at hs ht ⊢
  by_contra hlt
  rw [not_le] at hlt
  have hij : i ≠ j := fun hij => by
    subst hij
    exact absurd (hx i (show k ≤ l from Fin.le_def.2 (by omega))) (not_le.2 hlt)
  have hqj : q j < K := lt_of_le_of_lt ht l.2
  -- move one unit from `i` to `j`
  set q' : ι → ℕ := Function.update (Function.update q i (q i - 1)) j (q j + 1) with hq'
  have hi : q' i = q i - 1 := by rw [hq', Function.update_of_ne hij, Function.update_self]
  have hj : q' j = q j + 1 := by rw [hq', Function.update_self]
  have ho : ∀ m, m ≠ i → m ≠ j → q' m = q m := fun m hm hm' => by
    rw [hq', Function.update_of_ne hm', Function.update_of_ne hm]
  have hsplit : ∀ (M : Type) [AddCommMonoid M] (f : ι → M),
      ∑ m, f m = f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
    intro M _ f
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∀ m ∈ (Finset.univ.erase i).erase j, q' m = q m := fun m hm =>
    ho m (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
  have hsum : ∑ m, q' m ≤ K := by
    have h1 := hsplit ℕ q
    have h2 := hsplit ℕ q'
    have h3 : ∑ m ∈ (Finset.univ.erase i).erase j, q' m =
      ∑ m ∈ (Finset.univ.erase i).erase j, q m := Finset.sum_congr rfl hrest
    rw [hi, hj, h3] at h2
    have := h.sum_eq
    omega
  have hw := h.opt q' hsum
  rw [allocWelfare, allocWelfare, hsplit ℝ, hsplit ℝ, hi, hj,
    Finset.sum_congr rfl fun m hm => by rw [hrest m hm]] at hw
  have h1 := totalValue_succ (x i) ⟨q i - 1, by have := hqK i; omega⟩
  have h2 := totalValue_succ (x j) ⟨q j, hqj⟩
  simp only at h1 h2
  rw [show q i - 1 + 1 = q i by omega] at h1
  have h3 := hx i (show k ≤ ⟨q i - 1, by have := hqK i; omega⟩ from
    Fin.le_def.2 (by simp only; omega))
  have h4 := hx j (show (⟨q j, hqj⟩ : Fin K) ≤ l from Fin.le_def.2 ht)
  linarith

/-- **p. 189** (Krishna): with decreasing nonnegative marginal values, an allocation is efficient
iff the units go to the `K` highest marginal values, that is, iff it is what the bidders get at
some set of `K` highest values. -/
theorem isEfficientAlloc_iff [DecidableEq ι] {x : ι → Fin K → ℝ} (hx : ∀ j, Antitone (x j))
    (h0 : ∀ j k, 0 ≤ x j k) (q : ι → ℕ) :
    IsEfficientAlloc x q ↔ ∃ S, IsWinning x S ∧ units S = q := by
  constructor
  · intro h
    refine ⟨_, h.isWinning hx, funext fun i => units_firstUnits ?_⟩
    exact h.sum_eq ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  · rintro ⟨S, hS, rfl⟩
    exact hS.isEfficientAlloc hx h0

/-! ### Externalities -/

variable [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
/-- What the others get in total at a set of winning bids: the sum of the `K - n` highest competing
bids, if bidder `i` gets `n` units. -/
theorem sum_others_eq {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j) =
      totalValue (competing b i) (K - units S i) := by
  have hT := hS.firstUnits hb
  set T := firstUnits K (units S)
  have hui : units T i = units S i := units_firstUnits (units_le S i)
  have hc := card_rivalWins T i
  rw [hT.card, hui] at hc
  have h1 : ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j) =
      ∑ c ∈ rivalWins T i, b c.1 c.2 := by
    rw [rivalWins, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp)
        fun j => totalValue (b j) (units S j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold totalValue
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T, mem_firstUnits]
  have htop : IsTop (fun c : {j // j ≠ i} × Fin K => b c.1 c.2) (rivalWins T i) :=
    fun s hs t ht => hT.le _ (Finset.mem_filter.1 hs).2 (t.1.1, t.2)
      fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [h1, isTop_sum_eq (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2) htop,
    totalValue_eq_sum_fin _ (Nat.sub_le K _)]
  have hc' : (rivalWins T i).card = K - units S i := by omega
  exact Fintype.sum_equiv (finCongr hc') _ _ fun k => rfl

/-- The highest total value that the others can derive from `K` units is the sum of the competing
bids. -/
theorem isGreatest_others {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)} (totalValue (competing b i) K) := by
  have hne : Nonempty {j // j ≠ i} := let ⟨j, hj⟩ := exists_ne i; ⟨⟨j, hj⟩⟩
  obtain ⟨R, hR⟩ := exists_isWinning fun (j : {j // j ≠ i}) => b j
  have hsub : ∀ (M : Type) [AddCommMonoid M] (f : ι → M),
      ∑ j ∈ Finset.univ.erase i, f j = ∑ j : {j // j ≠ i}, f j := fun M _ f =>
    Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp) f
  have hRe := IsWinning.isEfficientAlloc (x := fun j : {j // j ≠ i} => b j) (fun j => hb j)
    (fun j k => h0 j k) hR
  have hval : allocWelfare (fun j : {j // j ≠ i} => b j) (units R) =
      totalValue (competing b i) K := by
    have hR' := IsWinning.firstUnits (b := fun j : {j // j ≠ i} => b j) (fun j => hb j) hR
    rw [← sum_firstUnits, isTop_sum_eq (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2)
      (fun s hs t ht => hR'.le s hs t ht), totalValue_eq_sum_fin _ le_rfl]
    exact Fintype.sum_equiv (finCongr hR'.card) _ _ fun k => rfl
  constructor
  · have hq : ∀ j : {j // j ≠ i}, (if h : (j : ι) ≠ i then units R ⟨j, h⟩ else 0) = units R j :=
      fun j => dite_eq_left_of_eq_true (eq_true j.2)
    refine ⟨fun j => if h : j ≠ i then units R ⟨j, h⟩ else 0, ?_, ?_⟩
    · rw [hsub, Finset.sum_congr rfl fun j _ => hq j]
      exact hRe.sum_eq.le
    · rw [hsub, ← hval]
      exact Finset.sum_congr rfl fun j _ => congrArg (totalValue (b j)) (hq j).symm
  · rintro w ⟨q, hq, rfl⟩
    rw [hsub] at hq ⊢
    rw [← hval]
    exact hRe.opt (fun j => q j) hq

/-- **p. 179** (Krishna): suppose bidder `i` gets `n` units at the bids `b`. If he were absent, the
others could get a total value (according to their bids) of `W`. The amount
`c_K + c_{K-1} + ⋯ + c_{K-n+1}` is the difference between `W` and what the others get when `i` is
present: the externality that `i` exerts on them. -/
theorem externality {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)}
      (totalValue (fun k => competing b i (Fin.rev k)) (units S i) +
        ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j)) := by
  have hu := units_le S i
  have h : totalValue (fun k => competing b i (Fin.rev k)) (units S i) +
      totalValue (competing b i) (K - units S i) = totalValue (competing b i) K := by
    have h1 : totalValue (fun k => competing b i (Fin.rev k)) (units S i) =
        ∑ k : Fin K, if K - units S i ≤ (k : ℕ) then competing b i k else 0 := by
      unfold totalValue
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
      have hk := k.2
      have : (k : ℕ) < units S i ↔ K - units S i ≤ ((Fin.rev k : Fin K) : ℕ) := by
        rw [Fin.val_rev]; omega
      simp only [this, Fin.revPerm_apply]
    rw [h1, totalValue, totalValue, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    by_cases h' : (k : ℕ) < K - units S i
    · simp [h', not_le.2 h', hk]
    · simp [h', not_lt.1 h', hk]
  rw [sum_others_eq hb hS, h]
  exact isGreatest_others hb h0 i

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Discriminatory, uniform-price and Vickrey auctions

Krishna, *Auction Theory*, §12.1.1-§12.1.3 (pp. 176-179).

* `MultiunitFormat ι K`: a standard auction of `K` units: the `K` highest bids win (with the tie
  rule of `WinningBids`), and `pay b i n` is what bidder `i` pays at the bids `b` if he gets `n`
  units.
* `discriminatory`, `uniformPrice`, `vickrey`: the three pricing rules.
* `MultiunitFormat.payoff A b i v`: bidder `i`'s expected profit at the bids `b` if `n` units are
  worth `v n` to him, the expectation being over the tie rule. The function `v` is arbitrary, so
  that values may be private or interdependent. `payoff_eq_sum`: the payoff in terms of the
  probabilities `unitProb b i n` of getting `n` units.
* `BidVec K`: nonnegative decreasing vectors, the possible bids. `MultiunitFormat.game`: the auction
  as a game of incomplete information with values `v i x n` that may depend on all signals `x`.
  `MultiunitFormat.privateGame`: his own marginal values depend on his signal only.
* `claim_12_discriminatory_one`, `claim_12_uniform_one`, `claim_12_vickrey_one`: with one unit these
  are the first- and second-price auctions of Chapter 2.
* `claim_12_externality`: the Vickrey payment is an externality.
* `claim_12_payment_order`: at the *same* bids the discriminatory payment is the highest and the
  Vickrey payment the lowest (p. 176 warns that this does not rank equilibrium revenues).
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Formats -/

/-- A **standard auction** of `K` identical units (Krishna, p. 176): the `K` highest bids win. The
pricing rule `pay b i n` is what bidder `i` pays if the bids are `b` and he gets `n` units. -/
structure MultiunitFormat (ι : Type*) (K : ℕ) where
  pay : (ι → Fin K → ℝ) → ι → ℕ → ℝ

variable {ι : Type*} {K : ℕ}

variable (ι K) in
/-- **Discriminatory auction** (Krishna, p. 176): a bidder pays the sum of his winning bids,
`b_1 + ⋯ + b_n`. -/
noncomputable def discriminatory : MultiunitFormat ι K where
  pay b i n := totalValue (b i) n

variable [Fintype ι]

variable (ι K) in
/-- **Uniform-price auction** (Krishna, pp. 177-178): all units are sold at the highest losing
bid. -/
noncomputable def uniformPrice : MultiunitFormat ι K where
  pay b _ n := n * clearingPrice b

variable [DecidableEq ι]

variable (ι K) in
/-- **Vickrey auction** (Krishna, pp. 178-179): a bidder pays `c_K` for the first unit, `c_{K-1}`
for the second unit, and so on, where `c` is the vector of competing bids. -/
noncomputable def vickrey : MultiunitFormat ι K where
  pay b i n := totalValue (fun k => competing b i (Fin.rev k)) n

/-- **p. 179 and (13.3)** (Krishna): a bidder who wins `n` units in a Vickrey auction pays
`∑_{k=1}^n c_{K-n+k}`, the sum of the `n` lowest competing bids. -/
theorem equation_13_3 (b : ι → Fin K → ℝ) (i : ι) {n : ℕ} (hn : n ≤ K) :
    (vickrey ι K).pay b i n =
      ∑ k : Fin n, competing b i ⟨K - n + k, by have := k.2; omega⟩ := by
  change totalValue (fun k => competing b i (Fin.rev k)) n = _
  rw [totalValue_eq_sum_fin _ hn]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  congr 1
  ext
  have := k.2
  simp only [Fin.val_rev, Fin.val_castLE, Fin.revPerm_apply]
  omega

namespace MultiunitFormat

variable (A : MultiunitFormat ι K)

/-- The expected payment of bidder `i` at the bids `b`, given the tie rule. -/
noncomputable def payment (b : ι → Fin K → ℝ) (i : ι) : ℝ :=
  tieAverage b fun S => A.pay b i (units S i)

/-- The expected profit of bidder `i` at the bids `b` if `n` units are worth `v n` to him. -/
noncomputable def payoff (b : ι → Fin K → ℝ) (i : ι) (v : ℕ → ℝ) : ℝ :=
  tieAverage b fun S => v (units S i) - A.pay b i (units S i)

/-- The seller's revenue at the bids `b`. -/
noncomputable def revenueAt (b : ι → Fin K → ℝ) : ℝ := ∑ i, A.payment b i

end MultiunitFormat

/-- The probability that bidder `i` gets exactly `n` units at the bids `b`. -/
noncomputable def unitProb (b : ι → Fin K → ℝ) (i : ι) (n : ℕ) : ℝ :=
  tieAverage b fun S => if units S i = n then 1 else 0

theorem unitProb_nonneg (b : ι → Fin K → ℝ) (i : ι) (n : ℕ) : 0 ≤ unitProb b i n := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => ?_)
  split_ifs <;> norm_num

/-- The expectation of a function of the number of units that bidder `i` gets. -/
theorem tieAverage_units (b : ι → Fin K → ℝ) (i : ι) (g : ℕ → ℝ) :
    tieAverage b (fun S => g (units S i)) =
      ∑ n ∈ Finset.range (K + 1), unitProb b i n * g n := by
  simp only [unitProb, ← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left_of_eq_true]
  exact eq_true (Finset.mem_range.2 (Nat.lt_succ_of_le (units_le S i)))

theorem sum_unitProb [Nonempty ι] (b : ι → Fin K → ℝ) (i : ι) :
    ∑ n ∈ Finset.range (K + 1), unitProb b i n = 1 := by
  have h := tieAverage_units b i fun _ => 1
  simp only [mul_one] at h
  rw [← h]
  obtain ⟨S, hS⟩ := exists_isWinning b
  have hc : ((winningSets b).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨S, mem_winningSets.2 hS⟩).ne'
  rw [tieAverage, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]

/-- The payoff in terms of the probabilities of getting `n` units. -/
theorem MultiunitFormat.payoff_eq_sum (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι)
    (v : ℕ → ℝ) :
    A.payoff b i v = ∑ n ∈ Finset.range (K + 1), unitProb b i n * (v n - A.pay b i n) :=
  tieAverage_units b i fun n => v n - A.pay b i n

theorem MultiunitFormat.payment_eq_sum (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι) :
    A.payment b i = ∑ n ∈ Finset.range (K + 1), unitProb b i n * A.pay b i n :=
  tieAverage_units b i fun n => A.pay b i n

/-- Expected profit is the expected value of the units less the expected payment. -/
theorem MultiunitFormat.payoff_eq_sub (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι)
    (v : ℕ → ℝ) : A.payoff b i v = tieAverage b (fun S => v (units S i)) - A.payment b i :=
  tieAverage_sub b _ _

/-- If bidder `i` gets `n` units however ties are broken, the payoff is `v n` less the payment. -/
theorem MultiunitFormat.payoff_eq_of_units [Nontrivial ι] (A : MultiunitFormat ι K)
    {b : ι → Fin K → ℝ} {i : ι} {n : ℕ} (h : ∀ S, IsWinning b S → units S i = n) (v : ℕ → ℝ) :
    A.payoff b i v = v n - A.pay b i n :=
  tieAverage_eq fun S hS => by rw [h S hS]

/-- In all three auctions a bidder who gets no unit pays nothing. -/
theorem pay_zero (b : ι → Fin K → ℝ) (i : ι) :
    (discriminatory ι K).pay b i 0 = 0 ∧ (uniformPrice ι K).pay b i 0 = 0 ∧
      (vickrey ι K).pay b i 0 = 0 :=
  ⟨totalValue_zero _, by simp [uniformPrice], totalValue_zero _⟩

/-! ### Measurability -/

omit [DecidableEq ι] [Fintype ι] in
theorem measurableSet_isWinning [Finite ι] (S : Finset (ι × Fin K)) :
    MeasurableSet {b : ι → Fin K → ℝ | IsWinning b S} := by
  have hbid : ∀ c : ι × Fin K, Measurable fun b : ι → Fin K → ℝ => b c.1 c.2 := fun c =>
    (measurable_pi_apply c.2).comp (measurable_pi_apply c.1)
  have : {b : ι → Fin K → ℝ | IsWinning b S} = {_b | S.card = K} ∩
      ⋂ s : ι × Fin K, ⋂ t : ι × Fin K, ⋂ (_ : s ∈ S), ⋂ (_ : t ∉ S),
        {b : ι → Fin K → ℝ | b t.1 t.2 ≤ b s.1 s.2} := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.card, fun s t hs ht => h.le s hs t ht⟩,
      fun h => ⟨h.1, fun s hs t ht => h.2 s t hs ht⟩⟩
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (hbid t) (hbid s))

omit [DecidableEq ι] in
/-- Averages over the tie rule are measurable functions of the bids. -/
theorem measurable_tieAverage {β : Type*} [MeasurableSpace β] {g : β → ι → Fin K → ℝ}
    (hg : Measurable g) {f : β → Finset (ι × Fin K) → ℝ} (hf : ∀ S, Measurable fun x => f x S) :
    Measurable fun x => tieAverage (g x) (f x) := by
  classical
  have hs : ∀ S, MeasurableSet {x | IsWinning (g x) S} := fun S =>
    hg (measurableSet_isWinning S)
  have h1 : ∀ x, tieAverage (g x) (f x) =
      (∑ S : Finset (ι × Fin K), if IsWinning (g x) S then (1 : ℝ) else 0)⁻¹ *
        ∑ S : Finset (ι × Fin K), if IsWinning (g x) S then f x S else 0 := fun x => by
    have : winningSets (g x) = Finset.univ.filter fun S => IsWinning (g x) S := by
      ext S; simp [mem_winningSets]
    rw [tieAverage, this, Finset.sum_filter, Finset.card_filter]
    push_cast
    rfl
  simp only [h1]
  refine (Finset.measurable_sum _ fun S _ => ?_).inv.mul (Finset.measurable_sum _ fun S _ => ?_)
  · exact Measurable.ite (hs S) measurable_const measurable_const
  · exact Measurable.ite (hs S) (hf S) measurable_const

theorem measurable_unitProb (i : ι) (n : ℕ) :
    Measurable fun b : ι → Fin K → ℝ => unitProb b i n :=
  measurable_tieAverage measurable_id fun _ => measurable_const

/-- The pricing rule is measurable in the bids. -/
def MultiunitFormat.IsMeasurable (A : MultiunitFormat ι K) : Prop :=
  ∀ i n, Measurable fun b => A.pay b i n

/-- The payoff is measurable in the bids and the values of the units. -/
theorem MultiunitFormat.IsMeasurable.payoff {A : MultiunitFormat ι K} (h : A.IsMeasurable) (i : ι)
    {β : Type*} [MeasurableSpace β] {g : β → ι → Fin K → ℝ} (hg : Measurable g) {v : β → ℕ → ℝ}
    (hv : ∀ n, Measurable fun x => v x n) : Measurable fun x => A.payoff (g x) i (v x) :=
  measurable_tieAverage hg fun _ => (hv _).sub ((h i _).comp hg)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_bid (i : ι) (k : Fin K) : Measurable fun b : ι → Fin K → ℝ => b i k :=
  (measurable_pi_apply k).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
theorem measurable_clearingPrice : Measurable (clearingPrice : (ι → Fin K → ℝ) → ℝ) :=
  (measurable_orderStat (K + 1)).comp
    (measurable_pi_iff.2 fun c : ι × Fin K => measurable_bid c.1 c.2)

theorem measurable_competing (i : ι) (k : Fin K) :
    Measurable fun b : ι → Fin K → ℝ => competing b i k :=
  (measurable_orderStat _).comp
    (measurable_pi_iff.2 fun c : {j // j ≠ i} × Fin K => measurable_bid c.1.1 c.2)

omit [Fintype ι] [DecidableEq ι] in
theorem discriminatory_isMeasurable : (discriminatory ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
omit [DecidableEq ι] in
theorem uniformPrice_isMeasurable : (uniformPrice ι K).IsMeasurable := fun _ _ =>
  measurable_const.mul measurable_clearingPrice

theorem vickrey_isMeasurable : (vickrey ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_iff.2 fun k => measurable_competing i (Fin.rev k))

/-! ### The auctions as games -/

/-- A **bid vector** (Krishna, p. 174): `K` nonnegative bids with `b_1 ≥ b_2 ≥ ⋯ ≥ b_K`. Vectors of
marginal values are of the same form (p. 185). -/
abbrev BidVec (K : ℕ) := {b : Fin K → ℝ // Antitone b ∧ ∀ k, 0 ≤ b k}

/-- A standard auction as a game of incomplete information: the signals have any joint distribution,
and `n` units are worth `v i x n` to bidder `i` at the signals `x`. -/
noncomputable def MultiunitFormat.game (A : MultiunitFormat ι K) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : SignalStructure X) (v : ι → (∀ j, X j) → ℕ → ℝ) :
    IncompleteGame (fun _ : ι => BidVec K) X where
  signals := S
  payoff i b x := A.payoff (fun j => (b j).1) i (v i x)

/-- A standard auction with **private values** (Krishna, p. 185): bidder `i`'s signal `x i`
determines the vector `val i (x i)` of his marginal values. (The signal is this vector itself if
`val i` is the identity or an inclusion.) The signals of different bidders have any joint
distribution. -/
noncomputable def MultiunitFormat.privateGame (A : MultiunitFormat ι K) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    IncompleteGame (fun _ : ι => BidVec K) X :=
  A.game S fun i x => totalValue (val i (x i)).1

/-! ### Comparison of the payments -/

/-- **p. 179** (Krishna): in a Vickrey auction every bidder pays the externality he exerts on the
others: the highest total value, according to their bids, that the others could derive from the
`K` units if he were absent, less what they get when he is present. -/
theorem claim_12_externality [Nontrivial ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)}
      ((vickrey ι K).pay b i (units S i) +
        ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j)) :=
  externality hb h0 hS i

/-- **p. 176** (Krishna): if the *same* bids are submitted in all three auctions, every bidder pays
the most in the discriminatory and the least in the Vickrey auction. As the text warns, this says
nothing about revenues in equilibrium. -/
theorem claim_12_payment_order [Nontrivial ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (vickrey ι K).pay b i (units S i) ≤ (uniformPrice ι K).pay b i (units S i) ∧
      (uniformPrice ι K).pay b i (units S i) ≤ (discriminatory ι K).pay b i (units S i) := by
  have hu := units_le S i
  have hconst : (uniformPrice ι K).pay b i (units S i) =
      totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
    rw [totalValue_eq_sum_fin _ hu]
    simp [uniformPrice]
  rw [hconst]
  rcases Nat.eq_zero_or_pos (units S i) with h0 | hpos
  · simp [h0, totalValue_zero, vickrey, discriminatory]
  have hK : 0 < K := by omega
  have key : ∀ (x y : Fin K → ℝ), (∀ k : Fin K, (k : ℕ) < units S i → x k ≤ y k) →
      totalValue x (units S i) ≤ totalValue y (units S i) := fun x y h =>
    Finset.sum_le_sum fun k _ => by
      split_ifs with hk
      · exact h k hk
      · exact le_rfl
  obtain ⟨-, h2, -⟩ := hS.clearingPrice_spec hK
  obtain ⟨h3, h4⟩ := claim_12_price_a hb hS (i := i) (k := ⟨units S i - 1, by omega⟩)
    (by simp only; omega)
  constructor
  · refine key _ _ fun k hk => ?_
    have h5 : competing b i (Fin.rev ⟨units S i - 1, by omega⟩) ≤ clearingPrice b := by
      rcases Nat.lt_or_ge (units S i) K with h | h
      · exact (le_max_right _ _).trans_eq (h3 ⟨units S i, h⟩ (by simp only; omega)).symm
      · exact (h4 (by simp only; omega)).ge
    refine (competing_antitone b i (Fin.rev_le_rev.2 ?_)).trans h5
    exact Fin.le_def.2 (by simp only; omega)
  · refine key _ _ fun k hk => ?_
    obtain ⟨l, hl, hlS⟩ := exists_won_ge hk
    exact (h2 _ hlS).trans (hb i hl)

/-! ### One unit -/

omit [DecidableEq ι] in
/-- With one unit, the sets of winning bids are the highest bids. -/
theorem isWinning_one_iff {b : ι → Fin 1 → ℝ} (h0 : ∀ j, 0 ≤ b j 0) (S : Finset (ι × Fin 1)) :
    IsWinning b S ↔ ∃ j ∈ PrivateValues.winners 0 fun j => b j 0, S = {(j, 0)} := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j, k⟩, hS⟩ := Finset.card_eq_one.1 h.card
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine ⟨j, PrivateValues.mem_winners.2 ⟨h0 j, fun l => ?_⟩, hS⟩
    by_cases hl : l = j
    · rw [hl]
    · exact h.le (j, 0) (by simp [hS]) (l, 0) (by simp [hS, hl])
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Finset.card_singleton _, fun s hs t _ => ?_⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    have := (PrivateValues.mem_winners.1 hj).2 t.1
    rwa [Subsingleton.elim t.2 0]

omit [DecidableEq ι] in
/-- With one unit the tie rule is that of Chapter 2: every highest bidder gets the unit with equal
probability. -/
theorem tieAverage_one (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (f : Finset (ι × Fin 1) → ℝ) :
    tieAverage b f = ∑ j, PrivateValues.winProb 0 (fun j => b j 0) j * f {(j, 0)} := by
  classical
  classical
  set W := PrivateValues.winners 0 fun j => b j 0 with hW
  have hinj : Set.InjOn (fun j : ι => ({(j, 0)} : Finset (ι × Fin 1))) W := fun j _ l _ h => by
    have := Finset.singleton_injective h
    exact (Prod.ext_iff.1 this).1
  have himg : winningSets b = W.image fun j => {(j, 0)} := by
    ext S
    rw [mem_winningSets, isWinning_one_iff h0, Finset.mem_image]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩
  rw [tieAverage, himg, Finset.card_image_of_injOn hinj, Finset.sum_image hinj, Finset.mul_sum]
  have h1 : ∀ j, PrivateValues.winProb 0 (fun j => b j 0) j * f {(j, 0)} =
      if j ∈ W then (W.card : ℝ)⁻¹ * f {(j, 0)} else 0 := fun j => by
    by_cases hj : j ∈ W
    · rw [PrivateValues.winProb_of_mem hj, ← hW]; simp [hj]
    · rw [PrivateValues.winProb_of_notMem hj]; simp [hj]
  simp only [h1, Finset.sum_ite_mem, Finset.univ_inter]

/-- With one unit a bidder's expected payoff is a sum over winning and losing. -/
theorem payoff_one [Nonempty ι] (A : MultiunitFormat ι 1) (b : ι → Fin 1 → ℝ)
    (h0 : ∀ j, 0 ≤ b j 0) (i : ι) (v : ℕ → ℝ) :
    A.payoff b i v = PrivateValues.winProb 0 (fun j => b j 0) i * (v 1 - A.pay b i 1) +
      (1 - PrivateValues.winProb 0 (fun j => b j 0) i) * (v 0 - A.pay b i 0) := by
  have hu : ∀ j, units ({(j, 0)} : Finset (ι × Fin 1)) i = if j = i then 1 else 0 := fun j => by
    by_cases h : j = i <;> simp [units, Finset.filter_singleton, h]
  rw [MultiunitFormat.payoff, tieAverage_one b h0]
  simp only [hu]
  have h1 := PrivateValues.sum_winProb (r := 0) (b := fun j => b j 0)
    ⟨Classical.arbitrary ι, h0 _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 ⊢
  simp only [↓reduceIte]
  congr 1
  rw [show 1 - PrivateValues.winProb 0 (fun j => b j 0) i =
    ∑ j ∈ Finset.univ.erase i, PrivateValues.winProb 0 (fun j => b j 0) j by linarith,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]

/-- **p. 177** (Krishna): with a single unit for sale the discriminatory auction is the first-price
auction. -/
theorem claim_12_discriminatory_one [Nonempty ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (discriminatory ι 1).payoff b i v =
      (PrivateValues.firstPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.firstPrice_payoff, hv, (pay_zero b i).1]
  have : (discriminatory ι 1).pay b i 1 = b i 0 := by simp [discriminatory, totalValue]
  rw [this]
  ring

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- With one unit the highest losing bid is the second-highest bid. -/
theorem clearingPrice_one (b : ι → Fin 1 → ℝ) : clearingPrice b = orderStat 2 fun j => b j 0 := by
  classical
  have h := orderStat_comp_equiv (Equiv.prodUnique ι (Fin 1)) 2 fun j => b j 0
  rw [← h, clearingPrice]
  congr 1
  funext c
  rw [Subsingleton.elim c.2 0]
  rfl

/-- With one unit the competing bid is the highest bid of the others. -/
theorem competing_one (b : ι → Fin 1 → ℝ) (i : ι) :
    competing b i 0 = PrivateValues.highestRival (fun j => b j 0) i := by
  have h := orderStat_comp_equiv (Equiv.prodUnique {j // j ≠ i} (Fin 1)) 1
    fun j : {j // j ≠ i} => b j 0
  rw [PrivateValues.highestRival, ← h, competing]
  congr 1
  funext c
  rw [Subsingleton.elim c.2 0]
  rfl

/-- **p. 179** (Krishna): with a single unit for sale the Vickrey auction is the second-price
auction. -/
theorem claim_12_vickrey_one [Nontrivial ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (vickrey ι 1).payoff b i v =
      (PrivateValues.secondPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.secondPrice_payoff, hv, (pay_zero b i).2.2]
  have : (vickrey ι 1).pay b i 1 = PrivateValues.highestRival (fun j => b j 0) i := by
    rw [← competing_one]
    simp [vickrey, totalValue]
  obtain ⟨j, -, hj⟩ := PrivateValues.exists_highestRival_eq (fun j => b j 0) i
  rw [this, max_eq_right (hj ▸ h0 j)]
  ring

/-- **p. 178** (Krishna): with a single unit for sale the uniform-price auction is the second-price
auction. -/
theorem claim_12_uniform_one [Nontrivial ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (uniformPrice ι 1).payoff b i v =
      (PrivateValues.secondPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.secondPrice_payoff, hv, (pay_zero b i).2.1]
  by_cases hi : i ∈ PrivateValues.winners 0 fun j => b j 0
  · have : (uniformPrice ι 1).pay b i 1 = PrivateValues.highestRival (fun j => b j 0) i := by
      rw [PrivateValues.highestRival_eq_orderStat_two (PrivateValues.mem_winners.1 hi).2,
        ← clearingPrice_one]
      simp [uniformPrice]
    obtain ⟨j, -, hj⟩ := PrivateValues.exists_highestRival_eq (fun j => b j 0) i
    rw [this, max_eq_right (hj ▸ h0 j)]
    ring
  · rw [PrivateValues.winProb_of_notMem hi]
    ring

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payments as areas

Krishna, *Auction Theory*, pp. 176, 179 and 181, and Figure 12.3.

* `claim_12_discriminatory_area`: the payment in a discriminatory auction for `n` units is the area
  under the own demand function up to `n` units, `∫_0^∞ min(n, d^i(p)) dp`.
* `claim_12_vickrey_area`: the payment in a Vickrey auction for `n` units is the area under the
  (inverse) residual supply function up to `n` units, `∫_0^∞ max(n - s^{-i}(p), 0) dp`.
* `claim_12_uniform_area`: the payment in a uniform-price auction is the area of the rectangle with
  the sides `n` and `p`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} {K : ℕ}

theorem integral_unit_step {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun p : ℝ => (Set.Iic y).indicator (fun _ => (1 : ℝ)) p) (Set.Ioi 0) ∧
      ∫ p in Set.Ioi (0 : ℝ), (Set.Iic y).indicator (fun _ => (1 : ℝ)) p = y := by
  have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic y) = ENNReal.ofReal y := by
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
      Real.volume_Ioc, sub_zero]
  constructor
  · refine (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const ?_)
    rw [h1]; exact ENNReal.ofReal_ne_top
  · rw [integral_indicator_const _ measurableSet_Iic, measureReal_def, h1,
      ENNReal.toReal_ofReal hy, smul_eq_mul, mul_one]

/-- The area under the step function with the steps `y`, up to `n` units. -/
theorem integral_steps {y : Fin K → ℝ} (hy : ∀ k, 0 ≤ y k) {n : ℕ} {g : ℝ → ℝ}
    (hg : ∀ p, g p = ((Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ p ≤ y k).card : ℝ)) :
    ∫ p in Set.Ioi (0 : ℝ), g p = totalValue y n := by
  have h1 : ∀ p, g p = ∑ k ∈ Finset.univ.filter fun k : Fin K => (k : ℕ) < n,
      (Set.Iic (y k)).indicator (fun _ => (1 : ℝ)) p := fun p => by
    rw [hg, ← Finset.filter_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : p ≤ y k
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h)]; simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Iic.1 h'))]; simp only [h, ↓reduceIte]
  simp only [h1]
  rw [integral_finsetSum _ fun k _ => (integral_unit_step (hy k)).1, totalValue_eq_sum_filter]
  exact Finset.sum_congr rfl fun k _ => (integral_unit_step (hy k)).2

/-- The number of the first `n` units below a threshold `m`. -/
theorem card_initial {n m : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < m).card = min n m := by
  have h : (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < m) =
      Finset.univ.filter fun k : Fin K => (k : ℕ) < min n m := by
    ext k; simp
  rw [h, Fin.card_filter_val_lt]
  omega

/-- **p. 176** (Krishna): in the discriminatory auction a bidder pays the area under his own demand
function up to the number `n` of units that he wins. -/
theorem claim_12_discriminatory_area {b : ι → Fin K → ℝ} {i : ι} (hb : Antitone (b i))
    (h0 : ∀ k, 0 ≤ b i k) {n : ℕ} (hn : n ≤ K) :
    (discriminatory ι K).pay b i n =
      ∫ p in Set.Ioi (0 : ℝ), ((min n (demand (b i) p) : ℕ) : ℝ) := by
  refine (integral_steps h0 fun p => ?_).symm
  rw [← card_initial hn]
  simp only [lt_demand_iff hb]

variable [Fintype ι]

/-- **p. 177**, Figure 12.3 (Krishna): in the uniform-price auction a bidder pays the area of the
rectangle with the sides `n` and the highest losing bid. -/
theorem claim_12_uniform_area {b : ι → Fin K → ℝ} (h0 : 0 ≤ clearingPrice b) (i : ι) (n : ℕ) :
    (uniformPrice ι K).pay b i n = ∫ _p in Set.Ioc 0 (clearingPrice b), (n : ℝ) := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0,
    smul_eq_mul, mul_comm]
  rfl

variable [DecidableEq ι] [Nontrivial ι]

/-- **pp. 179 and 181** (Krishna): in the Vickrey auction, and so in the Ausubel auction, a bidder
pays the area under the residual supply function facing him, up to the number `n` of units that he
wins. -/
theorem claim_12_vickrey_area {b : ι → Fin K → ℝ} (h0 : ∀ j k, 0 ≤ b j k) (i : ι) {n : ℕ}
    (hn : n ≤ K) : (vickrey ι K).pay b i n =
      ∫ p in Set.Ioi (0 : ℝ), ((n - residualSupply b i p : ℕ) : ℝ) := by
  refine (integral_steps (fun k => competing_nonneg h0 i _) fun p => ?_).symm
  have h1 : (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ p ≤ competing b i (Fin.rev k)) =
      (Finset.univ.filter fun k : Fin K => (k : ℕ) < n) \
        Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < residualSupply b i p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_and, not_lt,
      ← not_lt (a := competing b i (Fin.rev k)), ← lt_residualSupply_iff b i k p]
    tauto
  rw [h1, Finset.card_sdiff_of_subset fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k,
    (Finset.mem_filter.1 hk).2.1⟩, card_initial hn, Fin.card_filter_val_lt]
  congr 1
  omega

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The numerical example of Chapter 12

Krishna, *Auction Theory*, §12.1 (pp. 175-179): six units, three bidders with the bids
`(50, 47, 40, 32, 15, 5)`, `(42, 28, 20, 12, 7, 3)` and `(45, 35, 24, 14, 9, 6)`.

Bidder 1 of the text is bidder `0` here. The winning bids, the vectors of competing bids, the
market-clearing price, the payments of all bidders in the three auctions, and the residual supply
functions of Figures 12.3 and 12.4 are computed exactly.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-- The bids of the example as natural numbers. -/
def exampleBidsNat : Fin 3 → Fin 6 → ℕ :=
  ![![50, 47, 40, 32, 15, 5], ![42, 28, 20, 12, 7, 3], ![45, 35, 24, 14, 9, 6]]

/-- Krishna, p. 175: the bids of the example. -/
def exampleBids : Fin 3 → Fin 6 → ℝ := fun i k => exampleBidsNat i k

theorem exampleBids_antitone (i : Fin 3) : Antitone (exampleBids i) := fun k l hkl => by
  have : ∀ i : Fin 3, ∀ k l : Fin 6, k ≤ l → exampleBidsNat i l ≤ exampleBidsNat i k := by decide
  exact Nat.cast_le.2 (this i k l hkl)

theorem exampleBids_nonneg (i : Fin 3) (k : Fin 6) : 0 ≤ exampleBids i k := Nat.cast_nonneg _

/-- The winning bids of the example. -/
def exampleWinners : Finset (Fin 3 × Fin 6) := {(0, 0), (0, 1), (2, 0), (1, 0), (0, 2), (2, 1)}

/-- **p. 175** (Krishna): the six highest bids are `b_1^1, b_2^1, b_1^3, b_1^2, b_3^1, b_2^3`. There
are no ties, so there is no other set of winning bids. -/
theorem example_12_winning (S : Finset (Fin 3 × Fin 6)) :
    IsWinning exampleBids S ↔ S = exampleWinners := by
  have h1 : ∀ c : Fin 3 × Fin 6, (35 : ℝ) < exampleBids c.1 c.2 ↔ 35 < exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  have h2 : ∀ c : Fin 3 × Fin 6, (35 : ℝ) ≤ exampleBids c.1 c.2 ↔ 35 ≤ exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  rw [isWinning_iff_of_threshold (q := 35) (by simp only [h1]; decide) (by simp only [h2]; decide)]
  simp only [h1, h2]
  constructor
  · rintro ⟨hc, -, h⟩
    refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) (by rw [hc]; decide)
    have : ∀ c : Fin 3 × Fin 6, 35 ≤ exampleBidsNat c.1 c.2 → c ∈ exampleWinners := by decide
    exact this c (h c hc')
  · rintro rfl
    decide

/-- **p. 175** (Krishna): bidder 1 is awarded three units, bidder 2 one, and bidder 3 two. -/
theorem example_12_units {S : Finset (Fin 3 × Fin 6)} (h : IsWinning exampleBids S) :
    units S = ![3, 1, 2] := by
  rw [example_12_winning] at h
  subst h
  decide

/-- The vectors of competing bids of the example, as natural numbers. -/
def exampleCompetingNat : Fin 3 → Fin 6 → ℕ :=
  ![![45, 42, 35, 28, 24, 20], ![50, 47, 45, 40, 35, 32], ![50, 47, 42, 40, 32, 28]]

/-- **p. 178** (Krishna): the vectors of competing bids. For bidder 1 it is
`(45, 42, 35, 28, 24, 20)`. -/
theorem example_12_competing (i : Fin 3) (k : Fin 6) :
    competing exampleBids i k = exampleCompetingNat i k := by
  refine orderStat_eq_of_card (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids (K := 6) i)) ?_ ?_
  · simp only [exampleBids, Nat.cast_le]
    revert i k
    decide
  · simp only [exampleBids, Nat.cast_lt]
    revert i k
    decide

/-- **p. 178** (Krishna): the market-clearing price is `32`. -/
theorem example_12_price : clearingPrice exampleBids = 32 := by
  have h1 : ∀ c : Fin 3 × Fin 6, (32 : ℝ) < exampleBids c.1 c.2 ↔ 32 < exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  have h2 : ∀ c : Fin 3 × Fin 6, (32 : ℝ) ≤ exampleBids c.1 c.2 ↔ 32 ≤ exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  refine orderStat_eq_of_card (by omega) (by decide) ?_ ?_
  · simp only [h2]; decide
  · simp only [h1]; decide

/-- The payments in the example, for all three auctions and all three bidders. -/
theorem example_12_payment (A : MultiunitFormat (Fin 3) 6) (i : Fin 3) :
    A.payment exampleBids i = A.pay exampleBids i ((![3, 1, 2] : Fin 3 → ℕ) i) :=
  tieAverage_eq fun S hS => by rw [example_12_units hS]

/-- **p. 176** (Krishna): in the discriminatory auction bidder 1 pays `50 + 47 + 40 = 137`. Bidder 2
pays `42` and bidder 3 pays `80`. -/
theorem example_12_discriminatory :
    (discriminatory (Fin 3) 6).payment exampleBids 0 = 137 ∧
      (discriminatory (Fin 3) 6).payment exampleBids 1 = 42 ∧
        (discriminatory (Fin 3) 6).payment exampleBids 2 = 80 := by
  simp only [example_12_payment, discriminatory, totalValue, Fin.sum_univ_six, exampleBids,
    exampleBidsNat]
  norm_num

/-- **p. 178** (Krishna): in the uniform-price auction bidder 1 pays `3 · 32 = 96`. Bidder 2 pays
`32` and bidder 3 pays `64`. -/
theorem example_12_uniform :
    (uniformPrice (Fin 3) 6).payment exampleBids 0 = 96 ∧
      (uniformPrice (Fin 3) 6).payment exampleBids 1 = 32 ∧
        (uniformPrice (Fin 3) 6).payment exampleBids 2 = 64 := by
  simp only [example_12_payment, uniformPrice, example_12_price]
  norm_num

/-- **p. 179** (Krishna): in the Vickrey auction bidder 1 pays `b_3^2 + b_3^3 + b_2^2`, which is
`20 + 24 + 28 = 72`. Bidder 2 pays `32` and bidder 3 pays `28 + 32 = 60`. -/
theorem example_12_vickrey :
    (vickrey (Fin 3) 6).payment exampleBids 0 = 72 ∧
      (vickrey (Fin 3) 6).payment exampleBids 1 = 32 ∧
        (vickrey (Fin 3) 6).payment exampleBids 2 = 60 := by
  simp only [example_12_payment, vickrey, totalValue, Fin.sum_univ_six, example_12_competing,
    exampleCompetingNat, Fin.rev]
  norm_num

/-- **p. 179** (Krishna): if bidder 1 were absent, two of his three units would go to bidder 2 and
one to bidder 3: the others would then get three units each instead of one and two. -/
theorem example_12_absent :
    IsEfficientAlloc (fun i : Fin 2 => exampleBids i.succ) ![3, 3] := by
  rw [isEfficientAlloc_iff (fun i => exampleBids_antitone _) fun i => exampleBids_nonneg _]
  refine ⟨{(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)}, ⟨by decide, ?_⟩, by decide⟩
  simp only [exampleBids, Nat.cast_le]
  decide

/-- The residual supply functions of the example, (12.2), in terms of natural numbers. -/
theorem example_12_residualSupply (i : Fin 3) (p : ℕ) :
    residualSupply exampleBids i p =
      6 - (Finset.univ.filter fun k => p ≤ exampleCompetingNat i k).card := by
  rw [(equation_12_3 exampleBids i p).1, demand_eq_card]
  simp only [example_12_competing, Nat.cast_le]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A clock for multiunit auctions

Krishna, *Auction Theory*, §12.2 (pp. 179-182). The three open auctions of the text are run by one
clock procedure.

* At every moment each bidder holds some of his `K` claims `(i, k)`, one for each unit. The state
  (`UnitClock`) is the public history: which claims have been closed, at what price, and the
  current price.
* `plan s c` is the price at which the holder of claim `c` intends to close it if nothing else
  happens after the state `s`. After every event everybody can revise his plans.
* `clockStep`: the clock moves on to the lowest planned price, and all claims with this planned
  price are closed. A plan below the current price is carried out at the current price.
* `clockPath plan s₀ t`: the state after `t` events. `stopRound plan s₀ m`: the first event after
  which at most `m` claims are open.

In the ascending auctions closing a claim means reducing one's demand by a unit. In the descending
auction the clock measures the *negative* of the price, and closing a claim means buying a unit.

`clockPath_const`: if some claims have fixed plans `y`, then they are closed at the prices `y`. If
all claims have fixed plans, the claims open before and after the event at the price `q` are those
with `y ≥ q` and those with `y > q`.
-/

namespace Krishna.MultiunitPrivate

variable {ι : Type*} {K : ℕ}

/-- The public history of a multiunit clock auction: the price at which each claim has been closed
(`none` for open claims), and the current price. -/
structure UnitClock (ι : Type*) (K : ℕ) where
  exit : ι × Fin K → Option ℝ
  price : ℝ

variable (ι K) in
/-- The start of the auction at the price `p`: all claims are open. -/
def clockStart (p : ℝ) : UnitClock ι K := ⟨fun _ => none, p⟩

/-- The price at which claim `c` will be closed if nothing else happens after the state `s`. -/
noncomputable def closingPlan (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K)
    (c : ι × Fin K) : ℝ := max s.price (plan s c)

variable [Fintype ι]

open Classical in
/-- The open claims. -/
noncomputable def openClaims (s : UnitClock ι K) : Finset (ι × Fin K) :=
  Finset.univ.filter fun c => s.exit c = none

theorem mem_openClaims {s : UnitClock ι K} {c : ι × Fin K} :
    c ∈ openClaims s ↔ s.exit c = none := by
  simp [openClaims]

theorem openClaims_start (p : ℝ) : openClaims (clockStart ι K p) = Finset.univ := by
  ext c; simp [mem_openClaims, clockStart]

open Classical in
/-- The price of the next event: the lowest planned price of an open claim. -/
noncomputable def nextPrice (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K) : ℝ :=
  if h : (openClaims s).Nonempty then (openClaims s).inf' h (closingPlan plan s) else s.price

open Classical in
/-- The state after the next event: all open claims with the lowest planned price are closed. -/
noncomputable def clockStep (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K) :
    UnitClock ι K where
  exit c := if c ∈ openClaims s ∧ closingPlan plan s c = nextPrice plan s then
    some (nextPrice plan s) else s.exit c
  price := nextPrice plan s

/-- The state after `t` events. -/
noncomputable def clockPath (plan : UnitClock ι K → ι × Fin K → ℝ) (s₀ : UnitClock ι K) :
    ℕ → UnitClock ι K
  | 0 => s₀
  | t + 1 => clockStep plan (clockPath plan s₀ t)

/-- The first event after which at most `m` claims are open. -/
noncomputable def stopRound (plan : UnitClock ι K → ι × Fin K → ℝ) (s₀ : UnitClock ι K) (m : ℕ) :
    ℕ := sInf {t | (openClaims (clockPath plan s₀ t)).card ≤ m}

/-! ### One event -/

variable (plan : UnitClock ι K → ι × Fin K → ℝ)

theorem nextPrice_le {s : UnitClock ι K} {c : ι × Fin K} (h : c ∈ openClaims s) :
    nextPrice plan s ≤ closingPlan plan s c := by
  have hne : (openClaims s).Nonempty := ⟨c, h⟩
  simp only [nextPrice, hne, ↓reduceDIte]
  exact Finset.inf'_le _ h

theorem exists_nextPrice {s : UnitClock ι K} (h : (openClaims s).Nonempty) :
    ∃ c ∈ openClaims s, nextPrice plan s = closingPlan plan s c := by
  simp only [nextPrice, h, ↓reduceDIte]
  exact Finset.exists_mem_eq_inf' h _

/-- A price planned by the holder of an open claim, such that no open claim is to be closed
earlier. -/
theorem nextPrice_eq {s : UnitClock ι K} {c : ι × Fin K} {q : ℝ} (hc : c ∈ openClaims s)
    (hq : closingPlan plan s c = q) (h : ∀ d ∈ openClaims s, q ≤ closingPlan plan s d) :
    nextPrice plan s = q := by
  obtain ⟨d, hd, hdq⟩ := exists_nextPrice plan ⟨c, hc⟩
  exact le_antisymm (hq ▸ nextPrice_le plan hc) (hdq ▸ h d hd)

/-- The price never moves back. -/
theorem price_le_nextPrice (s : UnitClock ι K) : s.price ≤ nextPrice plan s := by
  rcases (openClaims s).eq_empty_or_nonempty with h | h
  · simp [nextPrice, h]
  · obtain ⟨c, -, hc⟩ := exists_nextPrice plan h
    exact hc ▸ le_max_left _ _

theorem mem_openClaims_step {s : UnitClock ι K} {c : ι × Fin K} :
    c ∈ openClaims (clockStep plan s) ↔
      c ∈ openClaims s ∧ closingPlan plan s c ≠ nextPrice plan s := by
  classical
  by_cases h : c ∈ openClaims s ∧ closingPlan plan s c = nextPrice plan s
  · rw [mem_openClaims]
    simp [clockStep, h]
  · have : (clockStep plan s).exit c = s.exit c := by simp only [clockStep, h, ↓reduceIte]
    rw [mem_openClaims, this, ← mem_openClaims]
    tauto

theorem openClaims_step_subset (s : UnitClock ι K) :
    openClaims (clockStep plan s) ⊆ openClaims s := fun _ hc =>
  ((mem_openClaims_step plan).1 hc).1

/-- Every event closes a claim, as long as there are open claims. -/
theorem card_openClaims_step_lt {s : UnitClock ι K} (h : (openClaims s).Nonempty) :
    (openClaims (clockStep plan s)).card < (openClaims s).card := by
  obtain ⟨c, hc, hq⟩ := exists_nextPrice plan h
  exact Finset.card_lt_card ⟨openClaims_step_subset plan s, fun h' =>
    ((mem_openClaims_step plan).1 (h' hc)).2 hq.symm⟩

/-- A claim closed by an event is recorded with the price of the event. -/
theorem exit_step_of_closed {s : UnitClock ι K} {c : ι × Fin K} (h : c ∈ openClaims s)
    (h' : c ∉ openClaims (clockStep plan s)) :
    (clockStep plan s).exit c = some (nextPrice plan s) := by
  rw [mem_openClaims_step] at h'
  have : closingPlan plan s c = nextPrice plan s := by tauto
  simp [clockStep, h, this]

/-- The record of a closed claim does not change. -/
theorem exit_step_of_notMem {s : UnitClock ι K} {c : ι × Fin K} (h : c ∉ openClaims s) :
    (clockStep plan s).exit c = s.exit c := by
  simp [clockStep, h]

/-! ### The path of the clock -/

variable (s₀ : UnitClock ι K)

theorem clockPath_succ (t : ℕ) :
    clockPath plan s₀ (t + 1) = clockStep plan (clockPath plan s₀ t) := rfl

theorem clockPath_price_mono : Monotone fun t => (clockPath plan s₀ t).price :=
  monotone_nat_of_le_succ fun t => price_le_nextPrice plan (clockPath plan s₀ t)

theorem openClaims_path_anti : Antitone fun t => openClaims (clockPath plan s₀ t) :=
  antitone_nat_of_succ_le fun t => openClaims_step_subset plan (clockPath plan s₀ t)

/-- After `t` events at least `t` claims are closed, or all are. -/
theorem card_openClaims_path_le (t : ℕ) :
    (openClaims (clockPath plan s₀ t)).card ≤ Fintype.card (ι × Fin K) - t := by
  induction t with
  | zero => exact Finset.card_le_univ _
  | succ t ih =>
    rcases (openClaims (clockPath plan s₀ t)).eq_empty_or_nonempty with h | h
    · have := Finset.card_le_card (openClaims_step_subset plan (clockPath plan s₀ t))
      rw [h, Finset.card_empty] at this
      rw [clockPath_succ]
      omega
    · have := card_openClaims_step_lt plan h
      rw [clockPath_succ]
      omega

/-- The auction ends: at some point at most `m` claims are open. -/
theorem stopRound_spec (m : ℕ) :
    (openClaims (clockPath plan s₀ (stopRound plan s₀ m))).card ≤ m := by
  have hne : {t | (openClaims (clockPath plan s₀ t)).card ≤ m}.Nonempty :=
    ⟨Fintype.card (ι × Fin K), by
      have := card_openClaims_path_le plan s₀ (Fintype.card (ι × Fin K))
      rw [Nat.sub_self] at this
      exact this.trans (Nat.zero_le m)⟩
  exact Nat.sInf_mem hne

/-- Before the end more than `m` claims are open. -/
theorem lt_card_of_lt_stopRound {m t : ℕ} (h : t < stopRound plan s₀ m) :
    m < (openClaims (clockPath plan s₀ t)).card := not_le.1 fun h' => Nat.notMem_of_lt_sInf h h'

/-- If more than `m` claims are open before event `t + 1` and at most `m` after it, the auction ends
with this event. -/
theorem stopRound_eq {m t : ℕ} (h1 : m < (openClaims (clockPath plan s₀ t)).card)
    (h2 : (openClaims (clockPath plan s₀ (t + 1))).card ≤ m) : stopRound plan s₀ m = t + 1 := by
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra h
  have h3 := stopRound_spec plan s₀ m
  have h4 := Finset.card_le_card
    (openClaims_path_anti plan s₀ (show stopRound plan s₀ m ≤ t by omega))
  simp only at h4
  omega

/-- There is an event if more than `m` claims are open at the start. -/
theorem stopRound_pos {m : ℕ} (h : m < (openClaims s₀).card) : 0 < stopRound plan s₀ m := by
  by_contra h'
  have h3 := stopRound_spec plan s₀ m
  rw [show stopRound plan s₀ m = 0 by omega] at h3
  exact absurd h3 (not_le.2 h)

/-! ### Fixed plans -/

variable {plan s₀}

/-- Suppose the claims in `J` are all open at the start and their holders plan to close them at the
prices `y`, whatever happens, and `y` is not below the starting price. Then at any time, open
claims in `J` have `y` at least equal to the current price; a claim in `J` closed by event
`t + 1` is closed at the price `y`; and closed claims in `J` have `y` at most equal to the current
price. -/
theorem clockPath_const {J : Set (ι × Fin K)} {y : ι × Fin K → ℝ}
    (hplan : ∀ s, ∀ c ∈ J, plan s c = y c) (hstart : ∀ c ∈ J, s₀.price ≤ y c)
    (hopen : ∀ c ∈ J, c ∈ openClaims s₀) (t : ℕ) :
    (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) → (clockPath plan s₀ t).price ≤ y c) ∧
      (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
        c ∉ openClaims (clockPath plan s₀ (t + 1)) →
          y c = (clockPath plan s₀ (t + 1)).price) ∧
      ∀ c ∈ J, c ∉ openClaims (clockPath plan s₀ t) →
        y c ≤ (clockPath plan s₀ t).price ∧ (clockPath plan s₀ t).exit c = some (y c) := by
  have hclose : ∀ t, (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      (clockPath plan s₀ t).price ≤ y c) → ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
        closingPlan plan (clockPath plan s₀ t) c = y c := fun t h c hc hco => by
    rw [closingPlan, hplan _ c hc, max_eq_right (h c hc hco)]
  have h1 : ∀ t, ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      (clockPath plan s₀ t).price ≤ y c := by
    intro t
    induction t with
    | zero => exact fun c hc _ => hstart c hc
    | succ t ih =>
      intro c hc hco
      rw [clockPath_succ] at hco
      have h := (mem_openClaims_step plan).1 hco
      exact (nextPrice_le plan h.1).trans_eq (hclose t ih c hc h.1)
  have h2 : ∀ t, ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      c ∉ openClaims (clockPath plan s₀ (t + 1)) → y c = (clockPath plan s₀ (t + 1)).price := by
    intro t c hc hco hcn
    rw [clockPath_succ, mem_openClaims_step] at hcn
    rw [← hclose t (h1 t) c hc hco]
    by_contra h
    exact hcn ⟨hco, h⟩
  refine ⟨h1 t, h2 t, ?_⟩
  induction t with
  | zero => exact fun c hc h => absurd (hopen c hc) h
  | succ t ih =>
    intro c hc hcn
    by_cases hco : c ∈ openClaims (clockPath plan s₀ t)
    · have h := h2 t c hc hco hcn
      refine ⟨h.le, ?_⟩
      rw [h]
      exact exit_step_of_closed plan hco hcn
    · obtain ⟨h3, h4⟩ := ih c hc hco
      refine ⟨h3.trans (clockPath_price_mono plan s₀ (Nat.le_succ t)), ?_⟩
      rw [← h4]
      exact exit_step_of_notMem plan hco

/-- If all plans are fixed at `y`, the claims that are open before the event at the price `q` are
those with `y ≥ q`, and those open after it are the ones with `y > q`. -/
theorem clockPath_const_all {p : ℝ} {y : ι × Fin K → ℝ} (hplan : ∀ s c, plan s c = y c)
    (hstart : ∀ c, p ≤ y c) {t : ℕ}
    (hne : (openClaims (clockPath plan (clockStart ι K p) t)).Nonempty) :
    (∀ c, c ∈ openClaims (clockPath plan (clockStart ι K p) t) ↔
        (clockPath plan (clockStart ι K p) (t + 1)).price ≤ y c) ∧
      ∀ c, c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)) ↔
        (clockPath plan (clockStart ι K p) (t + 1)).price < y c := by
  have hc := fun t => clockPath_const (J := Set.univ) (s₀ := clockStart ι K p)
    (fun s c _ => hplan s c) (fun c _ => hstart c)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  -- the claims that are open after an event
  have h2 : ∀ t, ∀ c, (clockPath plan (clockStart ι K p) (t + 1)).price < y c →
      c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)) := fun t c h => by
    by_contra hcn
    exact absurd ((hc (t + 1)).2.2 c trivial hcn).1 (not_le.2 h)
  have hprice : ∀ c ∈ openClaims (clockPath plan (clockStart ι K p) t),
      closingPlan plan (clockPath plan (clockStart ι K p) t) c = y c := fun c hco => by
    rw [closingPlan, hplan, max_eq_right ((hc t).1 c trivial hco)]
  have h3 : ∀ c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)),
      (clockPath plan (clockStart ι K p) (t + 1)).price < y c := fun c hco => by
    have h := (mem_openClaims_step plan).1 hco
    have h4 := nextPrice_le plan h.1
    have h5 := h.2
    rw [hprice c h.1] at h4 h5
    exact lt_of_le_of_ne h4 h5.symm
  refine ⟨fun c => ⟨fun hco => ?_, fun h => ?_⟩, fun c => ⟨h3 c, h2 t c⟩⟩
  · exact (nextPrice_le plan hco).trans_eq (hprice c hco)
  · by_contra hcn
    obtain ⟨d, hd, hdq⟩ := exists_nextPrice plan hne
    rw [hprice d hd] at hdq
    -- a closed claim was closed at an earlier price
    cases t with
    | zero =>
      refine hcn ?_
      change c ∈ openClaims (clockStart ι K p)
      rw [openClaims_start]
      exact Finset.mem_univ c
    | succ t =>
      have h6 := ((hc (t + 1)).2.2 c trivial hcn).1
      have h7 : (clockPath plan (clockStart ι K p) (t + 1)).price < y d := by
        have h := (mem_openClaims_step plan).1 hd
        have h8 := nextPrice_le plan h.1
        have h9 := h.2
        have h10 : closingPlan plan (clockPath plan (clockStart ι K p) t) d = y d := by
          rw [closingPlan, hplan, max_eq_right ((hc t).1 d trivial h.1)]
        rw [h10] at h8 h9
        exact lt_of_le_of_ne h8 h9.symm
      have h11 : (clockPath plan (clockStart ι K p) (t + 1 + 1)).price = y d := hdq
      linarith

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The multiunit Dutch, English and Ausubel auctions

Krishna, *Auction Theory*, §12.2 (pp. 179-182).

A strategy (`ClockStrategy`) gives after every public history the prices at which the bidder plans
to give up (ascending auctions) or to buy (Dutch auction) his units, as long as nothing else
happens. It can depend on everything that has been observed.

* **English auction**: the price rises from `0`, and demands fall, until at most `K` units are
  demanded. If demand falls from above `K` to below `K` at the last price, because several units
  are given up at the same time, the missing units go to claims given up at this price, chosen at
  random. All units are sold at the last price.
* **Ausubel auction**: the same clock, but whenever the residual supply facing a bidder increases,
  he is sold the additional units at the current price.
* **Dutch auction**: the price falls from `top`, and units are sold at the price at which they are
  claimed, until all `K` units are sold. If more units are claimed at the last price than are
  left, the claims to be honoured are chosen at random.

The outcome equivalences of p. 180 hold for any values: if every bidder follows a bid vector, the
sets of winning claims are those of the sealed-bid auction, with the same probabilities, and so
are the payments: `claim_12_english`, `claim_12_ausubel`, `claim_12_dutch`. `ausubelPay_eq` is the
key fact on the Ausubel auction, for arbitrary strategies of bidder `i`.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ}

/-! ### Strategies and sales -/

variable (ι K) in
/-- A strategy in a clock auction: after every public history, the vector of prices at which the
bidder plans to give up (ascending clock) or to buy (descending clock) his units if nothing else
happens. -/
abbrev ClockStrategy := UnitClock ι K → BidVec K

/-- The strategy of behaving according to the bid vector `b` whatever happens (Krishna, p. 180). -/
def constStrategy (b : BidVec K) : ClockStrategy ι K := fun _ => b

/-- The plans of the bidders in an ascending auction. -/
def ascendingPlan (σ : ι → ClockStrategy ι K) (s : UnitClock ι K) (c : ι × Fin K) : ℝ :=
  (σ c.1 s).1 c.2

/-- The state of the descending auction in terms of prices. The clock of `UnitClock` measures the
negative of the price. -/
def UnitClock.mirror (s : UnitClock ι K) : UnitClock ι K :=
  ⟨fun c => (s.exit c).map fun z => -z, -s.price⟩

/-- The plans of the bidders in a descending auction, in terms of the negative of the price. -/
def descendingPlan (σ : ι → ClockStrategy ι K) (s : UnitClock ι K) (c : ι × Fin K) : ℝ :=
  -(σ c.1 s.mirror).1 c.2

/-- The expectation of `f S` when the set `S` of winning claims is drawn from `W` with equal
probabilities. -/
noncomputable def saleAverage (W : Finset (Finset (ι × Fin K))) (f : Finset (ι × Fin K) → ℝ) : ℝ :=
  (W.card : ℝ)⁻¹ * ∑ S ∈ W, f S

theorem saleAverage_congr {W : Finset (Finset (ι × Fin K))} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S ∈ W, f S = g S) : saleAverage W f = saleAverage W g := by
  rw [saleAverage, saleAverage, Finset.sum_congr rfl h]

theorem saleAverage_le {W : Finset (Finset (ι × Fin K))} (hW : W.Nonempty)
    {f : Finset (ι × Fin K) → ℝ} {a : ℝ} (h : ∀ S ∈ W, f S ≤ a) : saleAverage W f ≤ a := by
  have hc : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 hW
  have h1 : ∑ S ∈ W, f S ≤ W.card * a := by
    have := Finset.sum_le_card_nsmul W f a h
    rwa [nsmul_eq_mul] at this
  rw [saleAverage, inv_mul_le_iff₀ hc]
  exact h1

theorem saleAverage_eq {W : Finset (Finset (ι × Fin K))} (hW : W.Nonempty)
    {f : Finset (ι × Fin K) → ℝ} {a : ℝ} (h : ∀ S ∈ W, f S = a) : saleAverage W f = a := by
  have hc : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hW).ne'
  rw [saleAverage_congr h, saleAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

variable [Fintype ι]

/-- The tie rule of the sealed-bid auctions as an average over the sets of winning bids. -/
theorem tieAverage_eq_saleAverage (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) :
    tieAverage b f = saleAverage (winningSets b) f := rfl

/-! ### Ascending auctions -/

/-- The state of an ascending auction after `t` events. The price starts at `0`. -/
noncomputable def ascendingPath (σ : ι → ClockStrategy ι K) (t : ℕ) : UnitClock ι K :=
  clockPath (ascendingPlan σ) (clockStart ι K 0) t

/-- The number of events in an ascending auction: it ends when at most `K` units are demanded. -/
noncomputable def ascendingEnd (σ : ι → ClockStrategy ι K) : ℕ :=
  stopRound (ascendingPlan σ) (clockStart ι K 0) K

open Classical in
/-- The possible sets of winning claims in an ascending auction: `K` claims that include all those
that are still open at the end and otherwise only claims given up at the last price. -/
noncomputable def ascendingSales (σ : ι → ClockStrategy ι K) : Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => S.card = K ∧
    openClaims (ascendingPath σ (ascendingEnd σ)) ⊆ S ∧
      S ⊆ openClaims (ascendingPath σ (ascendingEnd σ - 1))

theorem mem_ascendingSales {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)} :
    S ∈ ascendingSales σ ↔ S.card = K ∧
      openClaims (ascendingPath σ (ascendingEnd σ)) ⊆ S ∧
        S ⊆ openClaims (ascendingPath σ (ascendingEnd σ - 1)) := by
  simp [ascendingSales]

/-- The price at which an ascending auction ends. -/
noncomputable def endPrice (σ : ι → ClockStrategy ι K) : ℝ :=
  (ascendingPath σ (ascendingEnd σ)).price

theorem zero_lt_ascendingEnd [Nontrivial ι] (hK : 0 < K) (σ : ι → ClockStrategy ι K) :
    0 < ascendingEnd σ := by
  refine stopRound_pos _ _ ?_
  rw [openClaims_start, Finset.card_univ]
  exact succ_le_card_bids hK

/-- There is always a possible set of winning claims. -/
theorem ascendingSales_nonempty [Nontrivial ι] (hK : 0 < K) (σ : ι → ClockStrategy ι K) :
    (ascendingSales σ).Nonempty := by
  have h0 := zero_lt_ascendingEnd hK σ
  have h1 := stopRound_spec (ascendingPlan σ) (clockStart ι K 0) K
  have h2 := lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (m := K)
    (t := ascendingEnd σ - 1) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq
    (openClaims_path_anti (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_le (ascendingEnd σ) 1))
    h1 h2.le
  exact ⟨S, mem_ascendingSales.2 ⟨hS3, hS1, hS2⟩⟩

variable [DecidableEq ι]

/-- **The English auction** (Krishna, p. 180): the expected profit of bidder `i` if `n` units are
worth `v n` to him. All units are sold at the price at which the auction ends. -/
noncomputable def englishPayoff (σ : ι → ClockStrategy ι K) (i : ι) (v : ℕ → ℝ) : ℝ :=
  saleAverage (ascendingSales σ) fun S => v (units S i) - units S i * endPrice σ

/-- Krishna, pp. 181-182: the units that bidder `i` has clinched in the state `s`: the residual
supply, that is, `K` less the number of units claimed by the others. -/
noncomputable def clinched (s : UnitClock ι K) (i : ι) : ℕ :=
  K - (rivalWins (openClaims s) i).card

/-- **The Ausubel auction** (Krishna, pp. 180-181): the payment of bidder `i` if he gets `n` units
in the end. At every event he is sold the units by which the residual supply facing him increases,
at the price of this event. At the last event he is sold what is missing to `n`. -/
noncomputable def ausubelPay (σ : ι → ClockStrategy ι K) (i : ι) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (ascendingEnd σ - 1), (ascendingPath σ (t + 1)).price *
      ((clinched (ascendingPath σ (t + 1)) i : ℝ) - clinched (ascendingPath σ t) i) +
    endPrice σ * ((n : ℝ) - clinched (ascendingPath σ (ascendingEnd σ - 1)) i)

/-- The expected profit of bidder `i` in the Ausubel auction if `n` units are worth `v n` to
him. -/
noncomputable def ausubelPayoff (σ : ι → ClockStrategy ι K) (i : ι) (v : ℕ → ℝ) : ℝ :=
  saleAverage (ascendingSales σ) fun S => v (units S i) - ausubelPay σ i (units S i)

theorem rivalWins_mono {S T : Finset (ι × Fin K)} (h : S ⊆ T) (i : ι) :
    rivalWins S i ⊆ rivalWins T i := fun _ hc =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hc).2⟩

/-- **p. 182** (Krishna): a clinched unit is won: whatever happens in the remainder of the auction,
bidder `i` gets at least the units that he has clinched before the last event. -/
theorem clinched_le_units {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)}
    (hS : S ∈ ascendingSales σ) (i : ι) {t : ℕ} (ht : t < ascendingEnd σ) :
    clinched (ascendingPath σ t) i ≤ units S i := by
  obtain ⟨hc, -, h2⟩ := mem_ascendingSales.1 hS
  have h3 := openClaims_path_anti (ascendingPlan σ) (clockStart ι K 0)
    (show t ≤ ascendingEnd σ - 1 by omega)
  have h4 := Finset.card_le_card (rivalWins_mono (h2.trans h3) i)
  have h5 := card_rivalWins S i
  rw [hc] at h5
  change K - (rivalWins (openClaims (ascendingPath σ t)) i).card ≤ _
  change _ ≤ (rivalWins (openClaims (ascendingPath σ t)) i).card at h4
  omega

/-- In the course of the auction (until the last event) a bidder still demands more units than he
has clinched. -/
theorem clinched_lt_units_open {σ : ι → ClockStrategy ι K} (i : ι) {t : ℕ}
    (ht : t < ascendingEnd σ) (hpos : 0 < clinched (ascendingPath σ t) i) :
    clinched (ascendingPath σ t) i < units (openClaims (ascendingPath σ t)) i := by
  have h1 := lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) ht
  have h2 := card_rivalWins (openClaims (ascendingPath σ t)) i
  unfold clinched at hpos ⊢
  change K < (openClaims (ascendingPath σ t)).card at h1
  omega

/-- The increase of the total value over units with the same marginal value. -/
theorem totalValue_sub_of_const {g : Fin K → ℝ} {p : ℝ} {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ K)
    (h : ∀ k : Fin K, m ≤ (k : ℕ) → (k : ℕ) < n → g k = p) :
    totalValue g n - totalValue g m = p * ((n : ℝ) - m) := by
  induction n, hmn using Nat.le_induction with
  | base => ring
  | succ n hmn ih =>
    have h1 := totalValue_succ g ⟨n, hn⟩
    have h2 := ih (Nat.le_of_succ_le hn) fun k hk hk' => h k hk (Nat.lt_succ_of_lt hk')
    rw [h ⟨n, hn⟩ hmn (Nat.lt_succ_self n)] at h1
    simp only at h1
    push_cast
    linarith

variable [Nontrivial ι]

/-- At the start nothing is clinched. -/
theorem clinched_start (p : ℝ) (i : ι) : clinched (clockStart ι K p) i = 0 := by
  have h : rivalWins (openClaims (clockStart ι K p)) i = Finset.univ := by
    ext c; simp [rivalWins, openClaims_start]
  rw [clinched, h, Finset.card_univ]
  exact Nat.sub_eq_zero_of_le (le_card_rivalBids i)

/-- The price of unit `k`: if the others follow the bid vectors `y` and at the event `t + 1` the
number of their open claims falls from at least `K - k` to less, then this happens at the price
`c_{K-k}`. -/
theorem competing_eq_price {σ : ι → ClockStrategy ι K} {y : ι → BidVec K} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = constStrategy (y j)) (k : Fin K) {t : ℕ}
    (h1 : K - k ≤ (rivalWins (openClaims (ascendingPath σ t)) i).card)
    (h2 : (rivalWins (openClaims (ascendingPath σ (t + 1))) i).card < K - k) :
    competing (fun j => (y j).1) i (Fin.rev k) = (ascendingPath σ (t + 1)).price := by
  have hc := fun t => clockPath_const (plan := ascendingPlan σ) (s₀ := clockStart ι K 0)
    (J := {c | c.1 ≠ i}) (y := fun c => (y c.1).1 c.2)
    (fun s c hc => by rw [ascendingPlan, hσ c.1 hc]; rfl) (fun c _ => (y c.1).2.2 c.2)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  have hk := k.2
  have hrev : ((Fin.rev k : Fin K) : ℕ) + 1 = K - k := by rw [Fin.val_rev]; omega
  have hcard : ((Fin.rev k : Fin K) : ℕ) + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) :=
    (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids i)
  refine orderStat_eq_of_card (by omega) hcard ?_ ?_
  · rw [hrev]
    refine h1.trans (Finset.card_le_card fun c hco => ?_)
    have hco' := (Finset.mem_filter.1 hco).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hcn : (c.1.1, c.2) ∈ openClaims (ascendingPath σ (t + 1))
    · exact (hc (t + 1)).1 (c.1.1, c.2) c.1.2 hcn
    · exact ((hc t).2.1 (c.1.1, c.2) c.1.2 hco' hcn).ge
  · rw [hrev]
    refine lt_of_le_of_lt (Finset.card_le_card fun c hco => ?_) h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hcn
    exact absurd ((hc (t + 1)).2.2 (c.1.1, c.2) c.1.2 hcn).1
      (not_le.2 (Finset.mem_filter.1 hco).2)

/-- **p. 181** (Krishna): the pricing rule of the Ausubel auction is that of the Vickrey auction. If
the others follow the bid vectors `y`, then whatever strategy bidder `i` follows, if he gets `n`
units he pays `c_K + ⋯ + c_{K-n+1}`, where `c` is the vector of competing bids at `y`. -/
theorem ausubelPay_eq {σ : ι → ClockStrategy ι K} {y : ι → BidVec K} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = constStrategy (y j)) {S : Finset (ι × Fin K)}
    (hS : S ∈ ascendingSales σ) (hK : 0 < K) :
    ausubelPay σ i (units S i) = (vickrey ι K).pay (fun j => (y j).1) i (units S i) := by
  set g : Fin K → ℝ := fun k => competing (fun j => (y j).1) i (Fin.rev k) with hg
  have hle : ∀ t, clinched (ascendingPath σ t) i ≤ K := fun t => Nat.sub_le _ _
  have hmono : ∀ t, clinched (ascendingPath σ t) i ≤ clinched (ascendingPath σ (t + 1)) i :=
    fun t => Nat.sub_le_sub_left (Finset.card_le_card (rivalWins_mono
      (openClaims_step_subset (ascendingPlan σ) (ascendingPath σ t)) i)) K
  have hsum : ∀ m, ∑ t ∈ Finset.range m, (ascendingPath σ (t + 1)).price *
      ((clinched (ascendingPath σ (t + 1)) i : ℝ) - clinched (ascendingPath σ t) i) =
        totalValue g (clinched (ascendingPath σ m) i) := by
    intro m
    induction m with
    | zero =>
      rw [show ascendingPath σ 0 = clockStart ι K 0 from rfl, clinched_start, totalValue_zero,
        Finset.sum_range_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← totalValue_sub_of_const (g := g) (hmono m) (hle _)]
      · ring
      · intro k h1 h2
        unfold clinched at h1 h2
        exact competing_eq_price hσ k (by omega) (by omega)
  have h0 := zero_lt_ascendingEnd hK σ
  have hcl := clinched_le_units hS i (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨hc, h2, -⟩ := mem_ascendingSales.1 hS
  have h3 := Finset.card_le_card (rivalWins_mono h2 i)
  have h4 := card_rivalWins S i
  rw [hc] at h4
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  rw [ausubelPay, hsum, endPrice, ← totalValue_sub_of_const (g := g) hcl (units_le S i)]
  · change _ = totalValue g (units S i)
    ring
  · intro k h5 h6
    unfold clinched at h5
    rw [← hend]
    refine competing_eq_price hσ k (by omega) ?_
    rw [hend]
    omega

omit [DecidableEq ι] in
/-- If every bidder follows a bid vector, the possible sets of winning claims in the ascending
auction are the sets of winning bids of the sealed-bid auctions, and the price at the end is the
highest losing bid. -/
theorem ascending_const (hK : 0 < K) (b : ι → BidVec K) :
    ascendingSales (fun j => constStrategy (b j)) = winningSets (fun j => (b j).1) ∧
      endPrice (fun j => constStrategy (b j)) = clearingPrice fun j => (b j).1 := by
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_ascendingEnd hK σ
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  have h1 : (openClaims (ascendingPath σ (ascendingEnd σ))).card ≤ K :=
    stopRound_spec (ascendingPlan σ) (clockStart ι K 0) K
  have h2 : K < (openClaims (ascendingPath σ (ascendingEnd σ - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨h3, h4⟩ := clockPath_const_all (plan := ascendingPlan σ) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2)
    (t := ascendingEnd σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le K) h2))
  rw [hend] at h3 h4
  have h3' : openClaims (ascendingPath σ (ascendingEnd σ - 1)) =
      Finset.univ.filter fun c : ι × Fin K => endPrice σ ≤ (b c.1).1 c.2 := by
    ext c; rw [Finset.mem_filter]; exact (h3 c).trans (by simp [endPrice, ascendingPath])
  have h4' : openClaims (ascendingPath σ (ascendingEnd σ)) =
      Finset.univ.filter fun c : ι × Fin K => endPrice σ < (b c.1).1 c.2 := by
    ext c; rw [Finset.mem_filter]; exact (h4 c).trans (by simp [endPrice, ascendingPath])
  rw [h3'] at h2
  rw [h4'] at h1
  constructor
  · ext S
    rw [mem_ascendingSales, mem_winningSets, h3', h4',
      isWinning_iff_of_threshold (b := fun j => (b j).1) h1 h2.le]
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact (orderStat_eq_of_card (by omega) (succ_le_card_bids hK) h2 (Nat.lt_succ_of_le h1)).symm

/-- **p. 180** (Krishna): the multiunit English auction is outcome equivalent to the uniform-price
auction. If the bidders behave according to the bid vectors `b`, the same sets of claims win with
the same probabilities as in the sealed-bid auction, at the same price; so payoffs are equal
whatever the units are worth. -/
theorem claim_12_english (hK : 0 < K) (b : ι → BidVec K) (i : ι) (v : ℕ → ℝ) :
    englishPayoff (fun j => constStrategy (b j)) i v =
      (uniformPrice ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, h2⟩ := ascending_const hK b
  rw [englishPayoff, h1, h2]
  rfl

/-- **p. 180** (Krishna): the Ausubel auction is outcome equivalent to the Vickrey auction. -/
theorem claim_12_ausubel (hK : 0 < K) (b : ι → BidVec K) (i : ι) (v : ℕ → ℝ) :
    ausubelPayoff (fun j => constStrategy (b j)) i v =
      (vickrey ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, -⟩ := ascending_const hK b
  rw [ausubelPayoff, saleAverage_congr fun S hS => by
    rw [ausubelPay_eq (y := b) (fun j _ => rfl) hS hK], h1]
  rfl

/-! ### The Dutch auction -/


/-- The state of the Dutch auction with starting price `top` after `t` purchases, in terms of the
negative of the price. -/
noncomputable def descendingPath (top : ℝ) (σ : ι → ClockStrategy ι K) (t : ℕ) : UnitClock ι K :=
  clockPath (descendingPlan σ) (clockStart ι K (-top)) t

/-- The number of events in the Dutch auction: it ends when at least `K` units have been claimed,
that is, when at most `N K - K` claims are left. -/
noncomputable def descendingEnd (top : ℝ) (σ : ι → ClockStrategy ι K) : ℕ :=
  stopRound (descendingPlan σ) (clockStart ι K (-top)) (Fintype.card (ι × Fin K) - K)

open Classical in
/-- The possible sets of winning claims in the Dutch auction: `K` claims that include all units
bought before the last price and otherwise only units claimed at the last price. -/
noncomputable def dutchSales (top : ℝ) (σ : ι → ClockStrategy ι K) :
    Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => S.card = K ∧
    (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ ⊆ S ∧
      S ⊆ (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ

omit [Nontrivial ι] in
theorem mem_dutchSales {top : ℝ} {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)} :
    S ∈ dutchSales top σ ↔ S.card = K ∧
      (∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ - 1)) → c ∈ S) ∧
        ∀ c ∈ S, c ∉ openClaims (descendingPath top σ (descendingEnd top σ)) := by
  classical
  simp [dutchSales, Finset.subset_iff]

/-- The price at which the unit of claim `c` was bought. -/
noncomputable def purchasePrice (top : ℝ) (σ : ι → ClockStrategy ι K) (c : ι × Fin K) : ℝ :=
  -((descendingPath top σ (descendingEnd top σ)).exit c).getD 0

/-- What bidder `i` pays in the Dutch auction if the claims in `S` win: every unit is paid at the
price at which it was bought. -/
noncomputable def dutchPay (top : ℝ) (σ : ι → ClockStrategy ι K)
    (S : Finset (ι × Fin K)) (i : ι) : ℝ := ∑ c ∈ S with c.1 = i, purchasePrice top σ c

/-- **The multiunit Dutch auction** (Krishna, pp. 179-180): the expected profit of bidder `i` if `n`
units are worth `v n` to him. -/
noncomputable def dutchPayoff (top : ℝ) (σ : ι → ClockStrategy ι K) (i : ι)
    (v : ℕ → ℝ) : ℝ :=
  saleAverage (dutchSales top σ) fun S => v (units S i) - dutchPay top σ S i

omit [DecidableEq ι] [Nontrivial ι] in
theorem zero_lt_descendingEnd [Nonempty ι] (hK : 0 < K) (top : ℝ) (σ : ι → ClockStrategy ι K) :
    0 < descendingEnd top σ := by
  refine stopRound_pos _ _ ?_
  rw [openClaims_start, Finset.card_univ]
  have h : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  omega

omit [Nontrivial ι] in
/-- There is always a possible set of winning claims. -/
theorem dutchSales_nonempty [Nonempty ι] (hK : 0 < K) (top : ℝ) (σ : ι → ClockStrategy ι K) :
    (dutchSales top σ).Nonempty := by
  classical
  have h0 := zero_lt_descendingEnd hK top σ
  have h1 := stopRound_spec (descendingPlan σ) (clockStart ι K (-top))
    (Fintype.card (ι × Fin K) - K)
  have h2 := lt_card_of_lt_stopRound (descendingPlan σ) (clockStart ι K (-top))
    (t := descendingEnd top σ - 1) (Nat.sub_lt h0 Nat.one_pos)
  have h : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  have h3 : (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ ⊆
      (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ :=
    Finset.compl_subset_compl.2 (openClaims_path_anti (descendingPlan σ)
      (clockStart ι K (-top)) (Nat.sub_le (descendingEnd top σ) 1))
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq (n := K) h3
    (by rw [Finset.card_compl]; unfold descendingPath; omega)
    (by rw [Finset.card_compl]; unfold descendingPath descendingEnd; omega)
  refine ⟨S, ?_⟩
  simp only [dutchSales, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hS3, hS1, hS2⟩

omit [Fintype ι] [Nontrivial ι] in
/-- For a winning set, the sum of bidder `i`'s winning bids is the sum of his highest bids. -/
theorem IsWinning.sum_own {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    ∑ c ∈ S with c.1 = i, b c.1 c.2 = totalValue (b i) (units S i) := by
  have hu := units_le S i
  have h1 : ∑ c ∈ S with c.1 = i, b c.1 c.2 = ∑ k ∈ wonUnits S i, b i k := by
    refine (Finset.sum_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun k _ l _ h => ?_)
      (fun c hc => ?_) fun k _ => rfl).symm
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2, rfl⟩
    · exact (Prod.ext_iff.1 h).2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      subst h2
      exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  have h2 : IsTop (b i) (wonUnits S i) := fun s hs t ht =>
    hS.le (i, s) (Finset.mem_filter.1 hs).2 (i, t)
      fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h3 : IsTop (b i) (Finset.univ.filter fun k : Fin K => (k : ℕ) < units S i) :=
    fun s hs t ht => hb i (Fin.le_def.2 (by
      have := (Finset.mem_filter.1 hs).2
      have : ¬ (t : ℕ) < units S i := fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega))
  have h4 : (Finset.univ.filter fun k : Fin K => (k : ℕ) < units S i).card =
      (wonUnits S i).card := by
    rw [card_wonUnits, Fin.card_filter_val_lt]; omega
  rw [h1, totalValue_eq_sum_filter]
  exact le_antisymm (h3.sum_le (Or.inl h4.symm)) (h2.sum_le (Or.inl h4))

omit [Nontrivial ι] in
/-- If every bidder follows a bid vector with bids up to the starting price, the possible sets of
winning claims in the Dutch auction are the sets of winning bids of the sealed-bid auctions, and
each unit is bought at the bid for it. -/
theorem dutch_const [Nonempty ι] (hK : 0 < K) {top : ℝ} (b : ι → BidVec K)
    (htop : ∀ j k, (b j).1 k ≤ top) :
    dutchSales top (fun j => constStrategy (b j)) = winningSets (fun j => (b j).1) ∧
      ∀ S ∈ dutchSales top (fun j => constStrategy (b j)), ∀ c ∈ S,
        purchasePrice top (fun j => constStrategy (b j)) c = (b c.1).1 c.2 := by
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_descendingEnd hK top σ
  have hend : descendingEnd top σ - 1 + 1 = descendingEnd top σ := by omega
  have h1 : (openClaims (descendingPath top σ (descendingEnd top σ))).card ≤
      Fintype.card (ι × Fin K) - K := stopRound_spec (descendingPlan σ) (clockStart ι K (-top)) _
  have h2 : Fintype.card (ι × Fin K) - K <
      (openClaims (descendingPath top σ (descendingEnd top σ - 1))).card :=
    lt_card_of_lt_stopRound (descendingPlan σ) (clockStart ι K (-top)) (Nat.sub_lt h0 Nat.one_pos)
  have hN : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  obtain ⟨h3, h4⟩ := clockPath_const_all (plan := descendingPlan σ) (p := -top)
    (y := fun c => -(b c.1).1 c.2) (fun s c => rfl) (fun c => neg_le_neg (htop c.1 c.2))
    (t := descendingEnd top σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h2))
  rw [hend] at h3 h4
  set q := (descendingPath top σ (descendingEnd top σ)).price with hq
  have h3' : ∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ - 1)) ↔
      -q < (b c.1).1 c.2 := fun c => by
    rw [descendingPath, h3 c]
    change ¬ q ≤ _ ↔ _
    rw [not_le]
    exact neg_lt
  have h4' : ∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ)) ↔
      -q ≤ (b c.1).1 c.2 := fun c => by
    rw [descendingPath, h4 c]
    change ¬ q < _ ↔ _
    rw [not_lt]
    exact neg_le
  classical
  have h5 : (Finset.univ.filter fun c : ι × Fin K => -q < (b c.1).1 c.2).card ≤ K := by
    have : (Finset.univ.filter fun c : ι × Fin K => -q < (b c.1).1 c.2) =
        (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ := by
      ext c; rw [Finset.mem_compl, h3']; simp
    rw [this, Finset.card_compl]
    omega
  have h6 : K ≤ (Finset.univ.filter fun c : ι × Fin K => -q ≤ (b c.1).1 c.2).card := by
    have : (Finset.univ.filter fun c : ι × Fin K => -q ≤ (b c.1).1 c.2) =
        (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ := by
      ext c; rw [Finset.mem_compl, h4']; simp
    rw [this, Finset.card_compl]
    omega
  refine ⟨?_, fun S hS c hc => ?_⟩
  · ext S
    rw [mem_dutchSales, mem_winningSets,
      isWinning_iff_of_threshold (b := fun j => (b j).1) h5 h6]
    simp only [h3', h4']
  · have hcn := (mem_dutchSales.1 hS).2.2 c hc
    have := ((clockPath_const (J := Set.univ) (plan := descendingPlan σ)
      (s₀ := clockStart ι K (-top)) (y := fun c => -(b c.1).1 c.2) (fun s c _ => rfl)
      (fun c _ => neg_le_neg (htop c.1 c.2))
      (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c)
      (descendingEnd top σ)).2.2 c trivial hcn).2
    change ((descendingPath top σ (descendingEnd top σ)).exit c) = _ at this
    rw [purchasePrice, this, Option.getD_some, neg_neg]

omit [Nontrivial ι] in
/-- **p. 180** (Krishna): the multiunit Dutch auction is outcome equivalent to the discriminatory
auction. If the bidders behave according to the bid vectors `b`, buying the `k`-th unit when the
price reaches `b_k`, the same sets of claims win with the same probabilities as in the sealed-bid
auction, and everybody pays the same. The starting price must be at least as high as all bids. -/
theorem claim_12_dutch [Nonempty ι] (hK : 0 < K) {top : ℝ} (b : ι → BidVec K)
    (htop : ∀ j k, (b j).1 k ≤ top) (i : ι) (v : ℕ → ℝ) :
    dutchPayoff top (fun j => constStrategy (b j)) i v =
      (discriminatory ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, h2⟩ := dutch_const hK b htop
  rw [dutchPayoff, saleAverage_congr (g := fun S =>
    v (units S i) - (discriminatory ι K).pay (fun j => (b j).1) i (units S i)) fun S hS => ?_, h1]
  · rfl
  · have hS' : IsWinning (fun j => (b j).1) S := mem_winningSets.1 (h1 ▸ hS)
    congr 1
    change dutchPay top _ S i = totalValue (b i).1 (units S i)
    rw [← hS'.sum_own (fun j => (b j).2.1) i, dutchPay]
    exact Finset.sum_congr rfl fun c hc => h2 S hS c (Finset.mem_filter.1 hc).1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The course of the Ausubel auction in the example

Krishna, *Auction Theory*, pp. 180-182 and Figure 12.4.

The text reads off the units sold at the price `p` from the residual supply `s^{-i}(p)`. By (12.1)
and (12.2) a bidder whose bid is `p` still demands the unit at the price `p`, so that `s^{-i}` jumps
only just above `p`, and `s^{-1}(20) = 0`, not `1` as on p. 181
(`example_12_residualSupply_printed_false`). The numbers of the text are the values of the residual
supply just above the respective price, `supplyAbove` (`example_12_supplyAbove`,
`residualSupply_eventually`), and this is what is clinched in the auction (`clinched_const`).

`example_12_ausubel`: the prices `20`, `24`, `28`, `32` are reached one after the other, with the
sales that are described in the text, and the auction is over at `32`. `example_12_ausubel_payment`:
the bidders pay `72`, `32` and `60` as in the Vickrey auction.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-- The residual supply facing bidder `i` just above the price `p`: `K` less the number of the other
bidders' bids that exceed `p`. -/
noncomputable def supplyAbove (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) : ℕ :=
  K - (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => p < b c.1 c.2).card

/-- `supplyAbove b i p` is the limit from the right of the residual supply (12.2) at `p`. -/
theorem residualSupply_eventually (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    ∀ᶠ q in nhdsWithin p (Set.Ioi p), residualSupply b i q = supplyAbove b i p := by
  have h1 : ∀ᶠ q in nhdsWithin p (Set.Ioi p), ∀ c : {j // j ≠ i} × Fin K,
      p < b c.1 c.2 → q ≤ b c.1 c.2 := by
    rw [Filter.eventually_all]
    intro c
    by_cases hc : p < b c.1 c.2
    · filter_upwards [Ioo_mem_nhdsGT hc] with q hq _
      exact hq.2.le
    · exact Filter.Eventually.of_forall fun q h => absurd h hc
  filter_upwards [h1, self_mem_nhdsWithin] with q hq hpq
  rw [residualSupply, sum_demand_others, supplyAbove]
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => lt_of_lt_of_le hpq h, hq c⟩

theorem residualSupply_le_supplyAbove (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    residualSupply b i p ≤ supplyAbove b i p := by
  rw [residualSupply, sum_demand_others, supplyAbove]
  exact Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ c, (Finset.mem_filter.1 hc).2.le⟩) K

/-- Below the price `p` at most `s^{-i}(p)` units are clinched. -/
theorem supplyAbove_le_residualSupply (b : ι → Fin K → ℝ) (i : ι) {p q : ℝ} (h : q < p) :
    supplyAbove b i q ≤ residualSupply b i p := by
  rw [residualSupply, sum_demand_others, supplyAbove]
  exact Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ c, h.trans_le (Finset.mem_filter.1 hc).2⟩) K

/-- **pp. 181-182** (Krishna): if the bidders follow bid vectors, then after an event at the price
`p` every bidder has clinched as many units as the residual supply just above `p`. -/
theorem clinched_const (b : ι → BidVec K) (i : ι) {t : ℕ}
    (hne : (openClaims (ascendingPath (fun j => constStrategy (b j)) t)).Nonempty) :
    clinched (ascendingPath (fun j => constStrategy (b j)) (t + 1)) i =
      supplyAbove (fun j => (b j).1) i
        (ascendingPath (fun j => constStrategy (b j)) (t + 1)).price := by
  obtain ⟨-, h⟩ := clockPath_const_all (plan := ascendingPlan fun j => constStrategy (b j)) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2) (t := t) hne
  rw [clinched, supplyAbove]
  congr 2
  ext c
  simp only [rivalWins, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h (c.1.1, c.2)

omit [DecidableEq ι] in
/-- If the bidders follow bid vectors, there is an event at every bid up to the final price, and it
is not later than the last event. -/
theorem exists_event [Nontrivial ι] (hK : 0 < K) (b : ι → BidVec K) (c : ι × Fin K)
    (hc : (b c.1).1 c.2 ≤ clearingPrice fun j => (b j).1) :
    ∃ t < ascendingEnd fun j => constStrategy (b j),
      (openClaims (ascendingPath (fun j => constStrategy (b j)) t)).Nonempty ∧
        (ascendingPath (fun j => constStrategy (b j)) (t + 1)).price = (b c.1).1 c.2 := by
  classical
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_ascendingEnd hK σ
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  have h2 : K < (openClaims (ascendingPath σ (ascendingEnd σ - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨-, h4⟩ := clockPath_const_all (plan := ascendingPlan σ) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2)
    (t := ascendingEnd σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le K) h2))
  rw [hend] at h4
  have h5 : c ∉ openClaims (ascendingPath σ (ascendingEnd σ)) := fun h =>
    absurd ((h4 c).1 h) (not_lt.2 (hc.trans (ascending_const hK b).2.ge))
  have hex : ∃ t, c ∉ openClaims (ascendingPath σ t) := ⟨_, h5⟩
  classical
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have h6 := Nat.find_spec hex
    rw [h] at h6
    exact h6 (by change c ∈ openClaims (clockStart ι K 0); simp [openClaims_start])
  have h7 : c ∈ openClaims (ascendingPath σ t) := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  have h8 : c ∉ openClaims (ascendingPath σ (t + 1)) := ht ▸ Nat.find_spec hex
  refine ⟨t, ?_, ⟨c, h7⟩, ?_⟩
  · have := Nat.find_min' hex h5
    omega
  · exact ((clockPath_const (J := Set.univ) (s₀ := clockStart ι K 0) (plan := ascendingPlan σ)
      (y := fun c => (b c.1).1 c.2) (fun s c _ => rfl) (fun c _ => (b c.1).2.2 c.2)
      (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t).2.1 c trivial h7 h8).symm

/-! ### The example -/

/-- The bids of the example as elements of the set of bid vectors. -/
def exampleBidVec (i : Fin 3) : BidVec 6 :=
  ⟨exampleBids i, exampleBids_antitone i, exampleBids_nonneg i⟩

/-- **pp. 181-182** (Krishna): "`s^{-1}(20) = 1`", "`s^{-1}(24) = 2`", "`s^{-1}(28) = 3`",
"`s^{-3}(28) = 1`", "`s^{-2}(32) = 1`" and "`s^{-3}(32) = 2`" are all false for the residual supply
as defined by (12.1) and (12.2). The values are `0, 1, 2, 0, 0, 1`. -/
theorem example_12_residualSupply_printed_false :
    residualSupply exampleBids 0 20 = 0 ∧ residualSupply exampleBids 0 24 = 1 ∧
      residualSupply exampleBids 0 28 = 2 ∧ residualSupply exampleBids 2 28 = 0 ∧
        residualSupply exampleBids 1 32 = 0 ∧ residualSupply exampleBids 2 32 = 1 := by
  have h := example_12_residualSupply
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (h 0 20).trans (by decide)
  · exact_mod_cast (h 0 24).trans (by decide)
  · exact_mod_cast (h 0 28).trans (by decide)
  · exact_mod_cast (h 2 28).trans (by decide)
  · exact_mod_cast (h 1 32).trans (by decide)
  · exact_mod_cast (h 2 32).trans (by decide)

/-- The residual supply just above a price in the example, in terms of natural numbers. -/
theorem supplyAbove_example (i : Fin 3) (p : ℕ) :
    supplyAbove exampleBids i p = 6 - (Finset.univ.filter fun c : {j // j ≠ i} × Fin 6 =>
      p < exampleBidsNat c.1 c.2).card := by
  simp only [supplyAbove, exampleBids, Nat.cast_lt]

/-- **pp. 181-182** (Krishna): the numbers of units clinched by bidders 1, 2, 3 at the prices `20`,
`24`, `28` and `32`: `(1, 0, 0)`, `(2, 0, 0)`, `(3, 0, 1)` and `(3, 1, 2)`. -/
theorem example_12_supplyAbove :
    (∀ i, supplyAbove exampleBids i 20 = (![1, 0, 0] : Fin 3 → ℕ) i) ∧
      (∀ i, supplyAbove exampleBids i 24 = (![2, 0, 0] : Fin 3 → ℕ) i) ∧
        (∀ i, supplyAbove exampleBids i 28 = (![3, 0, 1] : Fin 3 → ℕ) i) ∧
          ∀ i, supplyAbove exampleBids i 32 = (![3, 1, 2] : Fin 3 → ℕ) i := by
  have h := supplyAbove_example
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (h i 20).trans (by revert i; decide)
  · exact_mod_cast (h i 24).trans (by revert i; decide)
  · exact_mod_cast (h i 28).trans (by revert i; decide)
  · exact_mod_cast (h i 32).trans (by revert i; decide)

/-- **pp. 181-182** (Krishna), Figure 12.4: the course of the Ausubel auction. Nothing is clinched
at prices below `20`; the units clinched change only at the prices `20`, `24`, `28` and `32`, which
are all reached; the totals clinched by the three bidders are then `(1, 0, 0)`, `(2, 0, 0)`, `(3, 0,
1)` and `(3, 1, 2)`; and `32` is the final price. -/
theorem example_12_ausubel :
    let σ : Fin 3 → ClockStrategy (Fin 3) 6 := fun j => constStrategy (exampleBidVec j)
    (∀ t < ascendingEnd σ, ∀ i, clinched (ascendingPath σ (t + 1)) i =
      if (ascendingPath σ (t + 1)).price < 20 then 0
      else if (ascendingPath σ (t + 1)).price < 24 then (![1, 0, 0] : Fin 3 → ℕ) i
      else if (ascendingPath σ (t + 1)).price < 28 then (![2, 0, 0] : Fin 3 → ℕ) i
      else if (ascendingPath σ (t + 1)).price < 32 then (![3, 0, 1] : Fin 3 → ℕ) i
      else (![3, 1, 2] : Fin 3 → ℕ) i) ∧
    (∀ p ∈ ({20, 24, 28, 32} : Set ℝ), ∃ t < ascendingEnd σ,
      (ascendingPath σ (t + 1)).price = p) ∧
    endPrice σ = 32 := by
  intro σ
  have hend : endPrice σ = 32 :=
    (ascending_const (by norm_num) exampleBidVec).2.trans example_12_price
  obtain ⟨s20, s24, s28, s32⟩ := example_12_supplyAbove
  refine ⟨fun t ht i => ?_, fun p hp => ?_, hend⟩
  · have hne : (openClaims (ascendingPath σ t)).Nonempty := Finset.card_pos.1
      (lt_of_le_of_lt (Nat.zero_le _)
        (lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart (Fin 3) 6 0) ht))
    have hle : (ascendingPath σ (t + 1)).price ≤ 32 := hend ▸
      clockPath_price_mono (ascendingPlan σ) (clockStart (Fin 3) 6 0) (Nat.succ_le_of_lt ht)
    have h := clinched_const exampleBidVec i hne
    change clinched (ascendingPath σ (t + 1)) i = supplyAbove exampleBids i _ at h
    change _ = supplyAbove exampleBids i (ascendingPath σ (t + 1)).price at h
    rw [h]
    generalize (ascendingPath σ (t + 1)).price = p at hle
    have hmono : ∀ p q : ℝ, p ≤ q → supplyAbove exampleBids i p ≤ supplyAbove exampleBids i q :=
      fun p q hpq => Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hpq.trans_lt (Finset.mem_filter.1 hc).2⟩) 6
    -- between two of the prices the residual supply does not change
    have hstep : ∀ (m n : ℕ), (∀ i : Fin 3, 6 - (Finset.univ.filter fun c =>
        n ≤ exampleCompetingNat i c).card = 6 - (Finset.univ.filter fun c :
          {j // j ≠ i} × Fin 6 => m < exampleBidsNat c.1 c.2).card) → (m : ℝ) ≤ p → p < n →
            supplyAbove exampleBids i p = supplyAbove exampleBids i m := fun m n hmn h1 h2 => by
      refine le_antisymm ?_ (hmono _ _ h1)
      refine (supplyAbove_le_residualSupply _ _ h2).trans_eq ?_
      rw [example_12_residualSupply, supplyAbove_example, hmn i]
    split_ifs with h1 h2 h3 h4
    · refine Nat.eq_zero_of_le_zero ((supplyAbove_le_residualSupply _ _ h1).trans_eq ?_)
      have h20 : ∀ i : Fin 3, 6 - (Finset.univ.filter fun k =>
          20 ≤ exampleCompetingNat i k).card = 0 := by decide
      exact_mod_cast (example_12_residualSupply i 20).trans (h20 i)
    · rw [← s20 i]
      exact_mod_cast hstep 20 24 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s24 i]
      exact_mod_cast hstep 24 28 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s28 i]
      exact_mod_cast hstep 28 32 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s32 i, le_antisymm hle (not_lt.1 h4)]
  · have key : ∀ (c : Fin 3 × Fin 6) (n : ℕ), exampleBidsNat c.1 c.2 = n → n ≤ 32 →
        ∃ t < ascendingEnd σ, (ascendingPath σ (t + 1)).price = (n : ℝ) := by
      intro c n hc hn
      have h1 : (exampleBidVec c.1).1 c.2 = (n : ℝ) := by
        change ((exampleBidsNat c.1 c.2 : ℕ) : ℝ) = n
        rw [hc]
      obtain ⟨t, ht, -, hp⟩ := exists_event (by norm_num) exampleBidVec c (by
        refine le_of_eq_of_le h1 (le_of_le_of_eq ?_ example_12_price.symm)
        exact_mod_cast hn)
      exact ⟨t, ht, hp.trans h1⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact_mod_cast key (1, 2) 20 (by decide) (by norm_num)
    · exact_mod_cast key (2, 2) 24 (by decide) (by norm_num)
    · exact_mod_cast key (1, 1) 28 (by decide) (by norm_num)
    · exact_mod_cast key (0, 3) 32 (by decide) (by norm_num)

/-- **pp. 181-182** (Krishna): in the Ausubel auction bidders 1, 2, 3 get `3`, `1`, `2` units, and
they pay `72`, `32` and `60`, the same as in the Vickrey auction. -/
theorem example_12_ausubel_payment {S : Finset (Fin 3 × Fin 6)}
    (hS : S ∈ ascendingSales fun j => constStrategy (exampleBidVec j)) :
    units S = ![3, 1, 2] ∧
      ausubelPay (fun j => constStrategy (exampleBidVec j)) 0 (units S 0) = 72 ∧
        ausubelPay (fun j => constStrategy (exampleBidVec j)) 1 (units S 1) = 32 ∧
          ausubelPay (fun j => constStrategy (exampleBidVec j)) 2 (units S 2) = 60 := by
  have hpay := fun i => ausubelPay_eq (y := exampleBidVec) (i := i) (fun j _ => rfl) hS
    (by norm_num)
  rw [(ascending_const (by norm_num) exampleBidVec).1, mem_winningSets] at hS
  have hu := example_12_units hS
  obtain ⟨h0, h1, h2⟩ := example_12_vickrey
  rw [example_12_payment] at h0 h1 h2
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hpay 0, hu]; exact h0
  · rw [hpay 1, hu]; exact h1
  · rw [hpay 2, hu]; exact h2

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Other auction formats

Krishna, *Auction Theory*, p. 179 (a variant of the uniform pricing rule) and p. 184 (voucher
auctions).

* `averagePrice`: all units are sold at the average of all winning bids. `claim_12_average_revenue`:
  for given bids the revenue is that of the discriminatory auction.
* `voucherShare`: `θ_i = b_i / ∑ b_j`. `claim_12_voucher`: every bidder with a positive bid gets a
  positive share, and the shares add up to one. `claim_12_lottery`: `θ_i` is the probability of
  winning a lottery in which bidder `i` has `b_i` tickets.
* `claim_12_voucher_inefficient`: if the bids are the values, a bidder with a lower value than
  others gets a positive share, which is not efficient.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι]

/-! ### The average of the winning bids as the price -/

/-- **p. 179** (Krishna): the average of all winning bids. (The sum of the winning bids does not
depend on how ties are broken, see `averageBid_mul`.) -/
noncomputable def averageBid (b : ι → Fin K → ℝ) : ℝ :=
  tieAverage b (fun S => ∑ c ∈ S, b c.1 c.2) / K

variable (ι K) in
/-- **p. 179** (Krishna): the variant of the uniform-price auction in which all units are sold at
the average of all winning bids. -/
noncomputable def averagePrice : MultiunitFormat ι K where
  pay b _ n := n * averageBid b

variable [DecidableEq ι] [Nontrivial ι]

omit [DecidableEq ι] in
theorem averageBid_mul (hK : 0 < K) {b : ι → Fin K → ℝ} {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) : averageBid b * K = ∑ c ∈ S, b c.1 c.2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [averageBid, div_mul_cancel₀ _ hK']
  refine tieAverage_eq fun T hT => ?_
  have h1 := isTop_sum_eq (x := fun c : ι × Fin K => b c.1 c.2) hS.2
  have h2 := isTop_sum_eq (x := fun c : ι × Fin K => b c.1 c.2) hT.2
  rw [h1, h2, hT.1, hS.1]

/-- For given bids, the auction in which the price is the average of the winning bids has the same
revenue as the discriminatory auction: the sum of all winning bids. -/
theorem claim_12_average_revenue (hK : 0 < K) {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) :
    (averagePrice ι K).revenueAt b = averageBid b * K ∧
      (discriminatory ι K).revenueAt b = averageBid b * K := by
  constructor
  · rw [MultiunitFormat.revenueAt]
    simp only [MultiunitFormat.payment]
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S hS => ?_
    change ∑ i, (units S i : ℝ) * averageBid b = _
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_units, hS.1, mul_comm]
  · rw [MultiunitFormat.revenueAt]
    simp only [MultiunitFormat.payment]
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S hS => ?_
    rw [averageBid_mul hK hS, ← Finset.sum_fiberwise S (fun c => c.1)]
    exact Finset.sum_congr rfl fun i _ => (hS.sum_own hb i).symm

/-! ### Voucher auctions -/

omit [Nontrivial ι] [DecidableEq ι]

/-- **p. 184** (Krishna): the share `θ_i = b_i / ∑_j b_j` of bidder `i` in a voucher auction. -/
noncomputable def voucherShare (b : ι → ℝ) (i : ι) : ℝ := b i / ∑ j, b j

/-- **p. 184** (Krishna): "everybody wins": every bidder with a positive bid gets a positive share.
The shares add up to one if at least one bid is positive. -/
theorem claim_12_voucher {b : ι → ℝ} (h0 : ∀ j, 0 ≤ b j) {i : ι} (hi : 0 < b i) :
    0 < voucherShare b i ∧ ∑ j, voucherShare b j = 1 := by
  have h : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finset.mem_univ i, hi⟩
  refine ⟨div_pos hi h, ?_⟩
  simp only [voucherShare]
  rw [← Finset.sum_div, div_self h.ne']

/-- **p. 184** (Krishna): voucher auctions are equivalent to a lottery. If bidder `j` has `b j`
tickets and each ticket is drawn with the same probability, the probability that bidder `i` has the
winning ticket is `θ_i`. -/
theorem claim_12_lottery [DecidableEq ι] (b : ι → ℕ) (i : ι) :
    ((Finset.univ.filter fun c : (j : ι) × Fin (b j) => c.1 = i).card : ℝ) /
        Fintype.card ((j : ι) × Fin (b j)) = voucherShare (fun j => (b j : ℝ)) i := by
  have h : (Finset.univ.filter fun c : (j : ι) × Fin (b j) => c.1 = i).card = b i := by
    rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun h => absurd h hj
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [h, Fintype.card_sigma, voucherShare]
  simp

/-- **p. 184** (Krishna): voucher auctions are inefficient. If everybody bids his value per share,
not all values are equal and all are positive, then the value that is realised, `∑ θ_j x_j`, is
lower than the highest value `x_i`. -/
theorem claim_12_voucher_inefficient {x : ι → ℝ} (h0 : ∀ j, 0 < x j) {i l : ι}
    (hi : ∀ j, x j ≤ x i) (hl : x l < x i) : ∑ j, voucherShare x j * x j < x i := by
  obtain ⟨-, hsum⟩ := claim_12_voucher (fun j => (h0 j).le) (h0 i)
  calc ∑ j, voucherShare x j * x j < ∑ j, voucherShare x j * x i :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hi j)
          (claim_12_voucher (fun j => (h0 j).le) (h0 j)).1.le)
          ⟨l, Finset.mem_univ l, mul_lt_mul_of_pos_left hl
            (claim_12_voucher (fun j => (h0 j).le) (h0 l)).1⟩
    _ = x i := by rw [← Finset.sum_mul, hsum, one_mul]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Truthful bidding in the Vickrey auction

Krishna, *Auction Theory*, §13.2 (pp. 187-189).

* `vickrey_payoff_eq`, `vickrey_payoff_truthful`: the profit in a Vickrey auction is the sum of
  `x_k - p_k` over the units won, where `p_k = c_{K-k+1}` is the price of the `k`-th unit; bidding
  truthfully wins exactly the units on which there is something to be gained.
* `proposition_13_1`: bidding one's values is a weakly dominant strategy, for any joint distribution
  of the signals and for asymmetric bidders. `proposition_13_1_exPost`: truthful bidding is an ex
  post equilibrium.
* `proposition_13_2`: the resulting allocation is efficient for all values and however ties are
  broken.
* `claim_13_prices_monotone`, `claim_13_prices_printed_false`: the prices of the successive units
  are increasing if the `k`-th unit costs `c_{K-k+1}`, but not with the formula on p. 187.
* `example_13_unfair`, `claim_13_unfair`: of two bidders who win the same number of units the one
  with the higher bids pays less.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Two general facts -/

/-- Suppose a profile is optimal for everybody whatever the signals. If the payoffs at the profile
are measurable, nonnegative, and bounded for each signal of the player, then the profile is a
Bayesian-Nash equilibrium, and so an ex post equilibrium. No assumption is needed on the payoffs
after deviations. -/
theorem noRegret_isExPost {ι : Type*} [DecidableEq ι] {A X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {G : IncompleteGame A X} {α : ∀ i, X i → A i}
    (h : G.NoRegret α) (hm : ∀ i, Measurable fun x => G.payoff i (playAt α x) x)
    (h0 : ∀ i x, 0 ≤ G.payoff i (playAt α x) x) {C : ∀ i, X i → ℝ}
    (hC : ∀ i x, G.payoff i (playAt α x) x ≤ C i (x i)) : G.IsExPost α := by
  refine ⟨fun i t a => ?_, h⟩
  have hown := (G.post_spec i).own t
  have := ((G.post_spec i).markov).isProbabilityMeasure t
  rw [G.interim_self]
  have hint : Integrable (fun x => G.payoff i (playAt α x) x) (G.post i t) := by
    refine Integrable.of_bound (hm i).aestronglyMeasurable (C i t) ?_
    filter_upwards [hown] with x hx
    rw [Real.norm_of_nonneg (h0 i x), ← hx]
    exact hC i x
  by_cases hd : Integrable (G.devPayoff α i a) (G.post i t)
  · exact integral_mono hd hint fun x => h i x a
  · rw [IncompleteGame.interim, integral_undef hd]
    exact integral_nonneg fun x => h0 i x

variable {K : ℕ}

/-- A sum over the first `m` units differs strictly from the largest one if a unit with nonzero
surplus is wrongly included or excluded. -/
theorem totalValue_lt_of_sign {y : Fin K → ℝ} {n m : ℕ} (h1 : ∀ k : Fin K, (k : ℕ) < n → 0 ≤ y k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → y k ≤ 0) {k : Fin K}
    (hk : 0 < y k ∧ m ≤ k ∨ y k < 0 ∧ (k : ℕ) < m) : totalValue y m < totalValue y n := by
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · split_ifs with h3 h4 h4
    · exact le_rfl
    · exact h2 l (not_lt.1 h4)
    · exact h1 l h4
    · exact le_rfl
  · rcases hk with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : (k : ℕ) < n := by
        by_contra h
        exact absurd (h2 k (not_lt.1 h)) (not_le.2 h3)
      simp only [h5, not_lt.2 h4, ↓reduceIte]
      exact h3
    · have h5 : ¬ (k : ℕ) < n := fun h => absurd (h1 k h) (not_le.2 h3)
      simp only [h5, h4, ↓reduceIte]
      exact h3

/-! ### The profit in a Vickrey auction -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
/-- The profit of a bidder with values `x` in a Vickrey auction: on each unit won he gains his
marginal value less the price of this unit. -/
theorem vickrey_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (vickrey ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - competing b i (Fin.rev k)) (units S i) :=
  tieAverage_congr fun _ _ => totalValue_sub_totalValue _ _ _

/-- **p. 188** (Krishna, proof of Proposition 13.1): if bidder `i` bids his values and wins `n`
units, the values of the first `n` units are at least equal to their prices, and those of the
other units are at most equal to their prices. -/
theorem claim_13_truthful_signs {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (∀ k : Fin K, (k : ℕ) < units S i → 0 ≤ b i k - competing b i (Fin.rev k)) ∧
      ∀ k : Fin K, units S i ≤ (k : ℕ) → b i k - competing b i (Fin.rev k) ≤ 0 :=
  ⟨fun _ hk => sub_nonneg.2 (hS.competing_le hb hk),
    fun _ hk => sub_nonpos.2 (hS.le_competing hb hk)⟩

/-- The profit from truthful bidding does not depend on how ties are broken. -/
theorem vickrey_payoff_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (vickrey ι K).payoff b i (totalValue (b i)) =
      totalValue (fun k => b i k - competing b i (Fin.rev k)) (units S i) := by
  rw [vickrey_payoff_eq]
  refine tieAverage_eq fun T hT => ?_
  have h1 := claim_13_truthful_signs hb hS i
  have h2 := claim_13_truthful_signs hb hT i
  exact le_antisymm (totalValue_le_of_sign h1.1 h1.2 _) (totalValue_le_of_sign h2.1 h2.2 _)

/-- **p. 188** (Krishna, proof of Proposition 13.1): with the values `x`, no number of units gives a
higher profit at the prices `c_K, c_{K-1}, …` than truthful bidding does. -/
theorem vickrey_le_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι) (m : ℕ) :
    totalValue (fun k => b i k - competing b i (Fin.rev k)) m ≤
      (vickrey ι K).payoff b i (totalValue (b i)) := by
  obtain ⟨S, hS⟩ := exists_isWinning b
  rw [vickrey_payoff_truthful hb hS i]
  have h1 := claim_13_truthful_signs hb hS i
  exact totalValue_le_of_sign h1.1 h1.2 m

/-- The profit from truthful bidding is nonnegative and at most the value of all units. -/
theorem vickrey_truthful_bounds (b : ι → BidVec K) (i : ι) :
    0 ≤ (vickrey ι K).payoff (fun j => (b j).1) i (totalValue (b i).1) ∧
      (vickrey ι K).payoff (fun j => (b j).1) i (totalValue (b i).1) ≤ totalValue (b i).1 K := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  constructor
  · have h := vickrey_le_truthful hb i 0
    rwa [totalValue_zero] at h
  · refine tieAverage_le fun S _ => ?_
    have h1 : 0 ≤ (vickrey ι K).pay (fun j => (b j).1) i (units S i) :=
      totalValue_nonneg (fun k => competing_nonneg (fun j => (b j).2.2) i _) _
    have h2 : totalValue (b i).1 (units S i) ≤ totalValue (b i).1 K :=
      Finset.sum_le_sum fun k _ => by
        have := (b i).2.2 k
        split_ifs <;> first | exact le_rfl | exact this | exact absurd k.2 ‹_›
    linarith

/-- If all rivals bid `p` for all units, all competing bids are `p`. -/
theorem competing_const {b : ι → Fin K → ℝ} {i : ι} {p : ℝ} (h : ∀ j, j ≠ i → ∀ k, b j k = p)
    (k : Fin K) : competing b i k = p := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := (k : ℕ) + 1) (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  exact hc.trans (h c.1 c.1.2 c.2)

/-! ### Propositions 13.1 and 13.2 -/

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Truthful bidding in the Vickrey auction is optimal whatever the others bid. -/
theorem vickrey_isAlwaysOptimal (S : SignalStructure X) (val : ∀ i, X i → BidVec K) (i : ι) :
    ((vickrey ι K).privateGame S val).IsAlwaysOptimal i (val i) := by
  intro x a b
  change (vickrey ι K).payoff (fun j => (Function.update a i b j).1) i _ ≤
    (vickrey ι K).payoff (fun j => (Function.update a i (val i (x i)) j).1) i _
  set c : ι → Fin K → ℝ := fun j => (Function.update a i (val i (x i)) j).1 with hc
  have hci : c i = (val i (x i)).1 := by simp [hc]
  have hcomp : competing (fun j => (Function.update a i b j).1) i = competing c i :=
    competing_congr fun j hj => by simp [hc, hj]
  rw [vickrey_payoff_eq, hcomp, ← hci]
  exact tieAverage_le fun T _ =>
    vickrey_le_truthful (fun j => (Function.update a i (val i (x i)) j).2.1) i _

/-- **Proposition 13.1** (Krishna, p. 188): in a Vickrey auction it is a weakly dominant strategy to
bid one's marginal values, `β^V(x) = x`. The signals may have any joint distribution, and bidders
may be asymmetric. Weak dominance is meant in the sense of Appendix F: truthful bidding is never
worse than another strategy, whatever the others bid, and for every other strategy there are bids of
the others against which it is strictly better. -/
theorem proposition_13_1 (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    ((vickrey ι K).privateGame S val).IsDominantEq val := by
  intro i
  rw [IncompleteGame.isDominant_iff]
  refine ⟨vickrey_isAlwaysOptimal S val i, fun α' hne => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
  -- a profile of signals in which bidder `i` has the signal `t`
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  set v := val i t with hv
  set a := α' t with ha
  obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ v.1 k := by
    by_contra h
    push Not at h
    exact ht (Subtype.ext (funext h))
  set p : ℝ := (a.1 k + v.1 k) / 2 with hp
  have hp0 : 0 ≤ p := by
    have h1 := a.2.2 k
    have h2 := v.2.2 k
    linarith
  set r : BidVec K := ⟨fun _ => p, fun _ _ _ => le_rfl, fun _ => hp0⟩ with hr
  refine ⟨Function.update x₀ i t, fun _ => r, ?_⟩
  rw [Function.update_self]
  change (vickrey ι K).payoff (fun j => (Function.update (fun _ => r) i a j).1) i
      (totalValue (val i (Function.update x₀ i t i)).1) ≠
    (vickrey ι K).payoff (fun j => (Function.update (fun _ => r) i v j).1) i
      (totalValue (val i (Function.update x₀ i t i)).1)
  rw [Function.update_self, ← hv]
  refine ne_of_lt ?_
  set ba : ι → Fin K → ℝ := fun j => (Function.update (fun _ => r) i a j).1 with hba
  set bv : ι → Fin K → ℝ := fun j => (Function.update (fun _ => r) i v j).1 with hbv
  have hbaA : ∀ j, Antitone (ba j) := fun j => (Function.update (fun _ => r) i a j).2.1
  have hbvA : ∀ j, Antitone (bv j) := fun j => (Function.update (fun _ => r) i v j).2.1
  have hbai : ba i = a.1 := by simp [hba]
  have hbvi : bv i = v.1 := by simp [hbv]
  have hca : ∀ l, competing ba i l = p := competing_const fun j hj l => by simp [hba, hj, hr]
  have hcv : ∀ l, competing bv i l = p := competing_const fun j hj l => by simp [hbv, hj, hr]
  obtain ⟨T, hT⟩ := exists_isWinning bv
  have hsgn := claim_13_truthful_signs hbvA hT i
  have h1 := vickrey_payoff_truthful hbvA hT i
  simp only [hbvi, hcv] at hsgn h1
  rw [h1, vickrey_payoff_eq]
  simp only [hca]
  obtain ⟨T', hT', hle⟩ := exists_tieAverage_le ba fun S =>
    totalValue (fun k => v.1 k - p) (units S i)
  refine hle.trans_lt (totalValue_lt_of_sign hsgn.1 hsgn.2 (k := k) ?_)
  rcases lt_or_gt_of_ne hk with h | h
  · refine Or.inl ⟨by linarith, ?_⟩
    by_contra hlt
    have := hT'.competing_le hbaA (not_le.1 hlt)
    rw [hca, hbai] at this
    linarith
  · refine Or.inr ⟨by linarith, ?_⟩
    by_contra hlt
    have := hT'.le_competing hbaA (not_lt.1 hlt)
    rw [hca, hbai] at this
    linarith

/-- Truthful bidding in the Vickrey auction is an **ex post equilibrium**, and in particular a
Bayesian-Nash equilibrium, whatever the joint distribution of the signals. -/
theorem proposition_13_1_exPost (S : SignalStructure X) (val : ∀ i, X i → BidVec K)
    (hval : ∀ i, Measurable (val i)) : ((vickrey ι K).privateGame S val).IsExPost val := by
  have hbid : Measurable fun x : ∀ j, X j => fun j => (val j (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((hval j).comp (measurable_pi_apply j))
  refine noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal fun i =>
    vickrey_isAlwaysOptimal S val i) (fun i => ?_)
    (fun i x => (vickrey_truthful_bounds (fun j => val j (x j)) i).1)
    (C := fun i t => totalValue (val i t).1 K)
    (fun i x => (vickrey_truthful_bounds (fun j => val j (x j)) i).2)
  exact vickrey_isMeasurable.payoff i hbid fun n =>
    (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)

omit [Nontrivial ι] [(i : ι) → MeasurableSpace (X i)] in
/-- **Proposition 13.2** (Krishna, p. 188): in the equilibrium of the Vickrey auction in which
everybody bids his values, the units are allocated efficiently, for all signals and however ties
are broken: no allocation of at most `K` units gives a higher total value. -/
theorem proposition_13_2 (val : ∀ i, X i → BidVec K) (x : ∀ j, X j) {S : Finset (ι × Fin K)}
    (hS : IsWinning (fun j => (playAt val x j).1) S) :
    IsEfficientAlloc (fun j => (val j (x j)).1) (units S) :=
  IsWinning.isEfficientAlloc (fun j => (val j (x j)).2.1) (fun j => (val j (x j)).2.2) hS

/-! ### The prices of the successive units -/

/-- **p. 187** (Krishna), corrected: the price of the `k`-th unit, `c_{K-k+1}`, increases with
`k`. -/
theorem claim_13_prices_monotone (b : ι → Fin K → ℝ) (i : ι) :
    Monotone fun k => competing b i (Fin.rev k) := fun _ _ h =>
  competing_antitone b i (Fin.rev_le_rev.2 h)

omit [Nontrivial ι] in
/-- With two bidders the competing bids of one are the bids of the other. -/
theorem competing_of_two {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i j : ι} (hij : j ≠ i)
    (h : ∀ l, l = i ∨ l = j) (k : Fin K) : competing b i k = b j k := by
  have hu : ∀ l : {l // l ≠ i}, l = ⟨j, hij⟩ := fun l =>
    Subtype.ext ((h l).resolve_left l.2)
  have : Unique {l // l ≠ i} := ⟨⟨⟨j, hij⟩⟩, hu⟩
  have h1 := orderStat_eq_of_antitone (Equiv.uniqueProd (Fin K) {l // l ≠ i}).symm
    (x := fun c : {l // l ≠ i} × Fin K => b c.1 c.2) (fun m n hmn => by
      simp only [Equiv.uniqueProd_symm_apply]
      exact hb _ hmn) k
  rw [competing, h1]
  simp only [Equiv.uniqueProd_symm_apply]
  rw [hu default]

/-- **p. 187** (Krishna), as printed, is false: with `p_k = c_{K-n+k}` for the `k`-th of `n` units
the prices are *decreasing* in `k`. For example, if a bidder wins two units against the bids
`(2, 1)`, the formula gives `p_1 = c_1 = 2` and `p_2 = c_2 = 1`. -/
theorem claim_13_prices_printed_false :
    ∃ b : Fin 2 → Fin 2 → ℝ, (∀ j, Antitone (b j)) ∧ (∀ S, IsWinning b S → units S 0 = 2) ∧
      ¬ Monotone fun k : Fin 2 => competing b 0 ⟨2 - 2 + k, by omega⟩ := by
  have hb : ∀ j, Antitone ((![![4, 3], ![2, 1]] : Fin 2 → Fin 2 → ℝ) j) := fun j => by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases j <;> fin_cases k <;> norm_num
  have hc := fun k => competing_of_two hb (i := 0) (j := 1) (by decide) (by decide) k
  refine ⟨_, hb, ?_, fun h => ?_⟩
  · rw [claim_12_units_iff _ hb 0 le_rfl]
    refine ⟨fun k hk => ?_, fun k hk => absurd hk k.2.ne⟩
    obtain rfl : k = 1 := Fin.ext (by simpa using hk)
    rw [hc]
    norm_num [Fin.rev]
  · have := h (show (0 : Fin 2) ≤ 1 by decide)
    simp only [hc] at this
    norm_num at this

/-! ### Payments of the two bidders -/

/-- **p. 189** (Krishna): two bidders with the values `(10, 6)` and `(9, 2)`. In the Vickrey auction
each wins one unit; bidder 1 pays `2` and bidder 2 pays `6`. -/
theorem example_13_unfair :
    (∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S = ![1, 1]) ∧
      (vickrey (Fin 2) 2).payment ![![10, 6], ![9, 2]] 0 = 2 ∧
        (vickrey (Fin 2) 2).payment ![![10, 6], ![9, 2]] 1 = 6 := by
  have hb : ∀ j, Antitone ((![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) j) := fun j => by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases j <;> fin_cases k <;> norm_num
  have h0 := fun k => competing_of_two hb (i := 0) (j := 1) (by decide) (by decide) k
  have h1 := fun k => competing_of_two hb (i := 1) (j := 0) (by decide) (by decide) k
  have hu0 : ∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S 0 = 1 := by
    rw [claim_12_units_iff _ hb 0 (by norm_num)]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [h0]; norm_num [Fin.rev]
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [h0]; norm_num [Fin.rev]
  have hu1 : ∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S 1 = 1 := by
    rw [claim_12_units_iff _ hb 1 (by norm_num)]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [h1]; norm_num [Fin.rev]
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [h1]; norm_num [Fin.rev]
  refine ⟨fun S hS => funext fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · exact hu0 S hS
    · exact hu1 S hS
  · refine tieAverage_eq fun S hS => ?_
    rw [hu0 S hS]
    simp [vickrey, totalValue, Fin.sum_univ_two, h0, Fin.rev]
  · refine tieAverage_eq fun S hS => ?_
    rw [hu1 S hS]
    simp [vickrey, totalValue, Fin.sum_univ_two, h1, Fin.rev]

/-- **p. 189** (Krishna): if bidder `i`'s bids are at least as high as bidder `j`'s, the competing
bids faced by `j` are at least as high as those faced by `i`. -/
theorem claim_13_competing_le {b : ι → Fin K → ℝ} {i j : ι} (h : ∀ k, b j k ≤ b i k) (k : Fin K) :
    competing b i k ≤ competing b j k := by
  -- exchange the roles of `i` and `j` among the rivals
  have e : ∀ l : {l // l ≠ i}, Equiv.swap i j l ≠ j := fun l hl => l.2 (by
    have := congrArg (Equiv.swap i j) hl
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this)
  let E : {l // l ≠ i} ≃ {l // l ≠ j} :=
    { toFun := fun l => ⟨Equiv.swap i j l, e l⟩
      invFun := fun l => ⟨Equiv.swap i j l, fun hl => l.2 (by
        have := congrArg (Equiv.swap i j) hl
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)⟩
      left_inv := fun l => Subtype.ext (Equiv.swap_apply_self i j l)
      right_inv := fun l => Subtype.ext (Equiv.swap_apply_self i j l) }
  have h1 := orderStat_comp_equiv (E.prodCongr (Equiv.refl (Fin K))) (k + 1)
    fun c : {l // l ≠ j} × Fin K => b c.1 c.2
  rw [competing, competing, ← h1]
  refine orderStat_mono (by omega) ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c => ?_
  change b c.1 c.2 ≤ b (Equiv.swap i j c.1) c.2
  by_cases hc : (c.1 : ι) = j
  · rw [hc, Equiv.swap_apply_right]
    exact h c.2
  · rw [Equiv.swap_apply_of_ne_of_ne c.1.2 hc]

/-- **p. 189** (Krishna): if bidder `i`'s bids are at least as high as bidder `j`'s and both win `n`
units in a Vickrey auction, then `j` pays at least as much as `i`. -/
theorem claim_13_unfair {b : ι → Fin K → ℝ} {i j : ι} (h : ∀ k, b j k ≤ b i k) (n : ℕ) :
    (vickrey ι K).pay b i n ≤ (vickrey ι K).pay b j n :=
  totalValue_mono_left (fun k => claim_13_competing_le h (Fin.rev k)) n

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of the Ausubel auction

Krishna, *Auction Theory*, §12.2.3 (pp. 180-182) and §13.1-§13.2 (pp. 186-188).

* `ausubelGame`, `englishGame` and `dutchGame` are the open auctions as games of
  incomplete information, with arbitrary (also interdependent) values.
* `claim_13_ausubel`: if every bidder reduces his demand according to his true demand function, this
  is an ex post equilibrium of the Ausubel auction with private values, against all strategies
  that react to the history. `claim_13_ausubel_efficient`: the allocation is efficient.
* `claim_13_vickrey_ausubel`: every equilibrium of the Vickrey auction with private values is
  outcome equivalent to an equilibrium of the Ausubel auction.
* `claim_12_footnote_3`: if the residual supply facing a bidder jumps by more than one unit when the
  price passes `p`, two bids of the other bidders are equal to `p`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### The open auctions as games -/

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The Ausubel auction as a game of incomplete information; `n` units are worth `v i x n` to bidder
`i` at the signals `x`. -/
noncomputable def ausubelGame (S : SignalStructure X) (v : ι → (∀ j, X j) → ℕ → ℝ) :
    IncompleteGame (fun _ : ι => ClockStrategy ι K) X where
  signals := S
  payoff i σ x := ausubelPayoff σ i (v i x)

/-- The multiunit English auction as a game of incomplete information. -/
noncomputable def englishGame (S : SignalStructure X) (v : ι → (∀ j, X j) → ℕ → ℝ) :
    IncompleteGame (fun _ : ι => ClockStrategy ι K) X where
  signals := S
  payoff i σ x := englishPayoff σ i (v i x)

/-- The multiunit Dutch auction with starting price `top` as a game of incomplete information. -/
noncomputable def dutchGame (top : ℝ) (S : SignalStructure X) (v : ι → (∀ j, X j) → ℕ → ℝ) :
    IncompleteGame (fun _ : ι => ClockStrategy ι K) X where
  signals := S
  payoff i σ x := dutchPayoff top σ i (v i x)

/-- The values of the units in the case of private values. -/
noncomputable def privateValue (val : ∀ i, X i → BidVec K) (i : ι) (x : ∀ j, X j) : ℕ → ℝ :=
  totalValue (val i (x i)).1

/-! ### The Ausubel auction -/

variable [Nontrivial ι]

/-- The profit in the Ausubel auction against bidders who follow bid vectors: whatever strategy a
bidder with the values `x` follows, his profit is at most the profit from truthful bidding in the
Vickrey auction. -/
theorem ausubelPayoff_le (hK : 0 < K) {σ : ι → ClockStrategy ι K} {y : ι → BidVec K} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = constStrategy (y j)) :
    ausubelPayoff σ i (totalValue (y i).1) ≤
      (vickrey ι K).payoff (fun j => (y j).1) i (totalValue (y i).1) := by
  refine saleAverage_le (ascendingSales_nonempty hK σ) fun S hS => ?_
  rw [ausubelPay_eq hσ hS hK]
  change _ - totalValue _ _ ≤ _
  rw [totalValue_sub_totalValue]
  exact vickrey_le_truthful (b := fun j => (y j).1) (fun j => (y j).2.1) i _

/-- **p. 188** (Krishna): in the Ausubel auction with private values it is an equilibrium for every
bidder to reduce his demand according to his true demand function. It is even an ex post
equilibrium: whatever the values are, no strategy, however it reacts to the observed history,
does better against bidders who do so. The signals may have any joint distribution. -/
theorem claim_13_ausubel (hK : 0 < K) (S : SignalStructure X) (val : ∀ i, X i → BidVec K)
    (hval : ∀ i, Measurable (val i)) :
    (ausubelGame S (privateValue val)).IsExPost fun i t => constStrategy (val i t) := by
  have hpay : ∀ i (x : ∀ j, X j), (ausubelGame S (privateValue val)).payoff i
      (playAt (fun i t => constStrategy (val i t)) x) x =
        (vickrey ι K).payoff (fun j => (val j (x j)).1) i (totalValue (val i (x i)).1) :=
    fun i x => claim_12_ausubel hK (fun j => val j (x j)) i _
  have hbid : Measurable fun x : ∀ j, X j => fun j => (val j (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((hval j).comp (measurable_pi_apply j))
  refine noRegret_isExPost (fun i x a => ?_) (fun i => ?_) (fun i x => ?_)
    (C := fun i t => totalValue (val i t).1 K) fun i x => ?_
  · rw [hpay]
    exact ausubelPayoff_le (y := fun j => val j (x j)) hK fun j hj =>
      Function.update_of_ne hj _ _
  · simp only [hpay]
    exact vickrey_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · rw [hpay]
    exact (vickrey_truthful_bounds (fun j => val j (x j)) i).1
  · rw [hpay]
    exact (vickrey_truthful_bounds (fun j => val j (x j)) i).2

/-- **p. 188** (Krishna): the allocation in this equilibrium of the Ausubel auction is efficient for
all values, however units are rationed at the last price. -/
theorem claim_13_ausubel_efficient (hK : 0 < K) (x : ι → BidVec K) {S : Finset (ι × Fin K)}
    (hS : S ∈ ascendingSales fun j => constStrategy (x j)) :
    IsEfficientAlloc (fun j => (x j).1) (units S) := by
  rw [(ascending_const hK x).1, mem_winningSets] at hS
  exact hS.isEfficientAlloc (fun j => (x j).2.1) fun j => (x j).2.2

/-- **pp. 186-187** (Krishna): with private values every equilibrium `β` of the Vickrey auction is
outcome equivalent to an equilibrium of the Ausubel auction, namely to that in which everybody
follows the bid vector `β_i(x_i)` whatever happens. The equality of the outcomes is
`ascending_const` and `ausubelPay_eq`; here the payoffs are compared. -/
theorem claim_13_vickrey_ausubel (hK : 0 < K) (S : SignalStructure X)
    (val : ∀ i, X i → BidVec K) {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) (h : ((vickrey ι K).privateGame S val).IsBNE β) :
    (ausubelGame S (privateValue val)).IsBNE (fun i t => constStrategy (β i t)) ∧
      ∀ i x, (ausubelGame S (privateValue val)).payoff i
        (playAt (fun i t => constStrategy (β i t)) x) x =
          ((vickrey ι K).privateGame S val).payoff i (playAt β x) x := by
  have hpay : ∀ i (x : ∀ j, X j), (ausubelGame S (privateValue val)).payoff i
      (playAt (fun i t => constStrategy (β i t)) x) x =
        ((vickrey ι K).privateGame S val).payoff i (playAt β x) x :=
    fun i x => claim_12_ausubel hK (fun j => β j (x j)) i _
  refine ⟨fun i t σ => ?_, hpay⟩
  set G := (vickrey ι K).privateGame S val with hG
  set H : IncompleteGame (fun _ : ι => ClockStrategy ι K) X := ausubelGame S (privateValue val)
    with hH
  have hown : ∀ᵐ x ∂(S.post i t), x i = t := (S.post_spec i).own t
  have := ((S.post_spec i).markov).isProbabilityMeasure t
  -- the payoff from truthful bidding against `β`
  set b : (∀ j, X j) → ι → BidVec K := fun x => Function.update (playAt β x) i (val i t) with hb
  have hbi : ∀ x, b x i = val i t := fun x => Function.update_self _ _ _
  have htr : ∀ᵐ x ∂(S.post i t), G.devPayoff β i (val i t) x =
      (vickrey ι K).payoff (fun j => (b x j).1) i (totalValue (b x i).1) := by
    filter_upwards [hown] with x hx
    change (vickrey ι K).payoff (fun j => (b x j).1) i (totalValue (val i (x i)).1) = _
    rw [hx, hbi]
  have hbm : Measurable fun x => fun j => (b x j).1 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [hbi]
      exact measurable_const
    · have : (fun x => (b x j).1) = fun x => (β j (x j)).1 := by
        funext x
        simp only [hb, Function.update_of_ne hj]
        rfl
      rw [this]
      exact measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j))
  have hint : Integrable (G.devPayoff β i (val i t)) (S.post i t) := by
    refine Integrable.congr ?_ (htr.mono fun x hx => hx.symm)
    refine Integrable.of_bound (C := totalValue (val i t).1 K) ?_ (Filter.Eventually.of_forall
      fun x => ?_)
    · have h2 : Measurable fun x => (vickrey ι K).payoff (fun j => (b x j).1) i
          (totalValue (b x i).1) :=
        vickrey_isMeasurable.payoff (v := fun x => totalValue (b x i).1) i hbm fun n =>
          (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbm)
      exact h2.aestronglyMeasurable
    · have h1 := vickrey_truthful_bounds (b x) i
      rw [Real.norm_of_nonneg h1.1]
      exact h1.2.trans_eq (by rw [hbi])
  have h0 : 0 ≤ G.interim β i t (val i t) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [htr] with x hx
    rw [hx]
    exact (vickrey_truthful_bounds (b x) i).1
  have h1 : H.interim (fun i t => constStrategy (β i t)) i t σ ≤ G.interim β i t (val i t) := by
    by_cases hd : Integrable (H.devPayoff (fun i t => constStrategy (β i t)) i σ) (S.post i t)
    · refine integral_mono_ae hd hint ?_
      filter_upwards [htr, hown] with x hx hxi
      rw [hx]
      change ausubelPayoff _ i (totalValue (val i (x i)).1) ≤ _
      rw [hxi, ← hbi x]
      refine ausubelPayoff_le hK fun j hj => ?_
      simp only [hb, Function.update_of_ne hj]
      rfl
    · rw [IncompleteGame.interim]
      exact (integral_undef hd).trans_le h0
  refine h1.trans ((h i t (val i t)).trans_eq ?_)
  rw [IncompleteGame.interim_self, IncompleteGame.interim_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hpay i x).symm)

omit [Nontrivial ι] in
/-- **p. 181, footnote 3** (Krishna): if the residual supply facing bidder `i` is larger by at least
two units at prices just above `p` than at `p`, then there are two equal bids of the others, namely
two bids equal to `p`. -/
theorem claim_12_footnote_3 {b : ι → Fin K → ℝ} {i : ι} {p : ℝ}
    (h : ∀ q, p < q → residualSupply b i p + 2 ≤ residualSupply b i q) :
    ∃ c d : {j // j ≠ i} × Fin K, c ≠ d ∧ b c.1 c.2 = p ∧ b d.1 d.2 = p := by
  classical
  set T := Finset.univ.filter fun c : {j // j ≠ i} × Fin K => b c.1 c.2 = p with hT
  suffices 1 < T.card by
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 this
    exact ⟨c, d, hcd, (Finset.mem_filter.1 hc).2, (Finset.mem_filter.1 hd).2⟩
  -- a price above `p` below which there is no further bid
  obtain ⟨q, hq, hgap⟩ : ∃ q, p < q ∧
      ∀ c : {j // j ≠ i} × Fin K, p < b c.1 c.2 → q ≤ b c.1 c.2 := by
    set U := Finset.univ.filter fun c : {j // j ≠ i} × Fin K => p < b c.1 c.2 with hU
    by_cases hne : U.Nonempty
    · refine ⟨U.inf' hne fun c => b c.1 c.2, ?_, fun c hc => ?_⟩
      · rw [Finset.lt_inf'_iff]
        exact fun c hc => (Finset.mem_filter.1 hc).2
      · exact Finset.inf'_le (fun c : {j // j ≠ i} × Fin K => b c.1 c.2)
          (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)
    · exact ⟨p + 1, by linarith, fun c hc =>
        absurd ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩⟩ hne⟩
  have h1 := h q hq
  unfold residualSupply at h1
  rw [sum_demand_others, sum_demand_others] at h1
  have h2 : (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => p ≤ b c.1 c.2).card ≤
      T.card + (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => q ≤ b c.1 c.2).card := by
    refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_union]
    rcases (Finset.mem_filter.1 hc).2.eq_or_lt with h3 | h3
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ c, h3.symm⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ c, hgap c h3⟩)
  omega

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The open auctions are not strategically equivalent to the sealed-bid auctions

Krishna, *Auction Theory*, §12.2 and Figure 12.5 (pp. 180-182).

If all bidders follow bid vectors, each open auction has the same outcome as its sealed-bid
counterpart (`claim_12_dutch`, `claim_12_english`, `claim_12_ausubel`). But a strategy can react to
what the others have done. So with two units and two bidders none of the three pairs is
strategically equivalent, whatever the distribution of the signals, even if values are known:

* `claim_12_dutch_not_strategic`: a bidder can buy at half the price at which the first unit was
  sold; his profit then takes infinitely many values, while against a fixed bid vector of his own
  the discriminatory auction has finitely many outcomes.
* `claim_12_ausubel_not_strategic`: the same for the profit of the rival of a bidder who gives up a
  unit as soon as the rival does.
* `claim_12_english_not_strategic`: by one strategy a bidder can win two units at the price `5`
  against one opponent and one unit at the price `1` against another one.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Computing an event -/

/-- An event of the clock at the price `q`. -/
theorem clockStep_eq {ι : Type*} {K : ℕ} [Fintype ι] (plan : UnitClock ι K → ι × Fin K → ℝ)
    {s : UnitClock ι K} {q : ℝ} {c : ι × Fin K} (hc : c ∈ openClaims s)
    (hq : closingPlan plan s c = q) (h : ∀ d ∈ openClaims s, q ≤ closingPlan plan s d) :
    (clockStep plan s).price = q ∧
      (∀ d, d ∈ openClaims (clockStep plan s) ↔ d ∈ openClaims s ∧ q < closingPlan plan s d) ∧
        ∀ d ∈ openClaims s, closingPlan plan s d = q → (clockStep plan s).exit d = some q := by
  have hp := nextPrice_eq plan hc hq h
  refine ⟨hp, fun d => ?_, fun d hd hdq => ?_⟩
  · rw [mem_openClaims_step, hp]
    exact ⟨fun h1 => ⟨h1.1, lt_of_le_of_ne (h d h1.1) h1.2.symm⟩, fun h1 => ⟨h1.1, h1.2.ne'⟩⟩
  · rw [← hp]
    refine exit_step_of_closed plan hd fun h1 => ?_
    rw [mem_openClaims_step, hp] at h1
    exact h1.2 hdq

/-- The bid vector `(a, b)` for two units. -/
def pairBid (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) : BidVec 2 :=
  ⟨![a, b], by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    exact hab, fun k => by
    fin_cases k
    · exact hb.trans hab
    · exact hb⟩

theorem forall_claim {P : Fin 2 × Fin 2 → Prop} :
    (∀ c, P c) ↔ P (0, 0) ∧ P (0, 1) ∧ P (1, 0) ∧ P (1, 1) := by
  constructor
  · exact fun h => ⟨h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4⟩ ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> assumption

/-! ### Ascending auctions -/

open Classical in
/-- The strategy of a bidder in an ascending auction for two units who demands both units up to the
price `100`, but gives up the second unit as soon as his opponent has given up exactly one
unit. -/
noncomputable def followingStrategy : ClockStrategy (Fin 2) 2 := fun s =>
  if s.exit (1, 1) ≠ none ∧ s.exit (1, 0) = none then pairBid 100 0 (by norm_num) le_rfl
  else pairBid 100 100 le_rfl (by norm_num)

/-- The profile of the following strategy and a bid vector. -/
noncomputable def followingProfile (y : BidVec 2) : Fin 2 → ClockStrategy (Fin 2) 2 :=
  ![followingStrategy, constStrategy y]

/-- The course of the auction if the opponent follows the bids `(a, q)` with `q < a`: at the price
`q` he gives up one unit, and then so does the follower. Each wins one unit. -/
theorem following_path {a q : ℝ} (hq : 0 ≤ q) (hqa : q < a) (ha : a < 100) :
    let σ := followingProfile (pairBid a q hqa.le hq)
    ascendingEnd σ = 2 ∧ endPrice σ = q ∧ ascendingSales σ = {{(0, 0), (1, 0)}} ∧
      openClaims (ascendingPath σ 1) = {(0, 0), (0, 1), (1, 0)} := by
  intro σ
  set P := ascendingPlan σ with hP
  have hnone : (clockStart (Fin 2) 2 0).exit (1, 1) = none := rfl
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (0, k) = 100 := fun k => by
    have : P (clockStart (Fin 2) 2 0) (0, k) = 100 := by
      change (followingStrategy (clockStart (Fin 2) 2 0)).1 k = 100
      simp only [followingStrategy, hnone, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : closingPlan P (clockStart (Fin 2) 2 0) (1, 0) = a :=
    max_eq_right (hq.trans hqa.le)
  have c2 : closingPlan P (clockStart (Fin 2) 2 0) (1, 1) = q := max_eq_right hq
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 0) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  obtain ⟨hp1, ho1, he1⟩ := clockStep_eq P (hall (1, 1)) c2 (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c2]
    exact ⟨by linarith, by linarith, hqa.le, le_rfl⟩)
  have hpath1 : ascendingPath σ 1 = clockStep P (clockStart (Fin 2) 2 0) := rfl
  have hopen1 : openClaims (ascendingPath σ 1) = {(0, 0), (0, 1), (1, 0)} := by
    ext c
    rw [hpath1, ho1]
    revert c
    rw [forall_claim, c0, c0, c1, c2]
    simp only [hall, true_and, lt_self_iff_false, false_iff]
    refine ⟨iff_of_true (by linarith) (by decide), iff_of_true (by linarith) (by decide),
      iff_of_true hqa (by decide), by decide⟩
  set s := ascendingPath σ 1 with hs
  have hprice : s.price = q := hp1
  have hx1 : s.exit (1, 1) = some q := he1 _ (hall _) c2
  have hx0 : s.exit (1, 0) = none := by
    rw [← mem_openClaims, hopen1]; decide
  have hfol : followingStrategy s = pairBid 100 0 (by norm_num) le_rfl := by
    simp [followingStrategy, hx1, hx0]
  have d0 : closingPlan P s (0, 0) = 100 := by
    change max s.price ((followingStrategy s).1 0) = 100
    rw [hfol, hprice]
    exact max_eq_right (by change q ≤ 100; linarith)
  have d1 : closingPlan P s (0, 1) = q := by
    change max s.price ((followingStrategy s).1 1) = q
    rw [hfol, hprice]
    exact max_eq_left hq
  have d2 : closingPlan P s (1, 0) = a := by
    change max s.price a = a
    rw [hprice]
    exact max_eq_right hqa.le
  obtain ⟨hp2, ho2, -⟩ := clockStep_eq P (s := s) (c := (0, 1)) (by rw [hopen1]; decide) d1
    (fun d hd => by
      rw [hopen1] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [d0]; linarith
      · rw [d1]
      · rw [d2]; exact hqa.le)
  have hopen2 : openClaims (ascendingPath σ 2) = {(0, 0), (1, 0)} := by
    ext c
    change c ∈ openClaims (clockStep P s) ↔ _
    rw [ho2, hopen1]
    revert c
    rw [forall_claim, d0, d1, d2]
    refine ⟨iff_of_true ⟨by decide, by linarith⟩ (by decide), ?_,
      iff_of_true ⟨by decide, hqa⟩ (by decide), iff_of_false (fun h => ?_) (by decide)⟩
    · exact iff_of_false (fun h => lt_irrefl _ h.2) (by decide)
    · exact absurd h.1 (by decide)
  have hend : ascendingEnd σ = 2 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 0) (t := 1) ?_ ?_
    · change 2 < (openClaims (ascendingPath σ 1)).card
      rw [hopen1]; decide
    · change (openClaims (ascendingPath σ 2)).card ≤ 2
      rw [hopen2]; decide
  refine ⟨hend, ?_, ?_, hopen1⟩
  · rw [endPrice, hend]
    exact hp2
  · ext T
    rw [mem_ascendingSales, hend, hopen2, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact (Finset.eq_of_subset_of_card_le h2 (by rw [h1]; decide)).symm
    · rintro rfl
      refine ⟨by decide, le_rfl, ?_⟩
      change _ ⊆ openClaims (ascendingPath σ 1)
      rw [hopen1]
      decide

/-- The course of the auction if the opponent gives up both units at the same price `c`: the
follower wins both units. -/
theorem following_path_equal {c : ℝ} (hc : 0 ≤ c) (hc' : c < 100) :
    let σ := followingProfile (pairBid c c le_rfl hc)
    endPrice σ = c ∧ ascendingSales σ = {{(0, 0), (0, 1)}} := by
  intro σ
  set P := ascendingPlan σ with hP
  have hnone : (clockStart (Fin 2) 2 0).exit (1, 1) = none := rfl
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (0, k) = 100 := fun k => by
    have : P (clockStart (Fin 2) 2 0) (0, k) = 100 := by
      change (followingStrategy (clockStart (Fin 2) 2 0)).1 k = 100
      simp only [followingStrategy, hnone, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : ∀ k, closingPlan P (clockStart (Fin 2) 2 0) (1, k) = c := fun k => by
    have : P (clockStart (Fin 2) 2 0) (1, k) = c := by
      change (pairBid c c le_rfl hc).1 k = c
      fin_cases k <;> rfl
    rw [closingPlan, this]
    exact max_eq_right hc
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 0) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  obtain ⟨hp1, ho1, -⟩ := clockStep_eq P (hall (1, 1)) (c1 1) (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c1]
    exact ⟨hc'.le, hc'.le, le_rfl, le_rfl⟩)
  have hopen1 : openClaims (ascendingPath σ 1) = {(0, 0), (0, 1)} := by
    ext d
    change d ∈ openClaims (clockStep P (clockStart (Fin 2) 2 0)) ↔ _
    rw [ho1]
    revert d
    rw [forall_claim, c0, c0, c1, c1]
    simp only [hall, true_and]
    refine ⟨iff_of_true hc' (by decide), iff_of_true hc' (by decide),
      iff_of_false (lt_irrefl _) (by decide), iff_of_false (lt_irrefl _) (by decide)⟩
  have hend : ascendingEnd σ = 1 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 0) (t := 0) ?_ ?_
    · change 2 < (openClaims (clockStart (Fin 2) 2 0)).card
      rw [openClaims_start]; decide
    · change (openClaims (ascendingPath σ 1)).card ≤ 2
      rw [hopen1]; decide
  refine ⟨?_, ?_⟩
  · rw [endPrice, hend]
    exact hp1
  · ext T
    rw [mem_ascendingSales, hend, hopen1, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact (Finset.eq_of_subset_of_card_le h2 (by rw [h1]; decide)).symm
    · rintro rfl
      refine ⟨by decide, le_rfl, ?_⟩
      change _ ⊆ openClaims (clockStart (Fin 2) 2 0)
      rw [openClaims_start]
      exact Finset.subset_univ _

/-- Every unit is worth `100` to bidder `0` and `10` to bidder `1`, whatever the signals are. -/
def knownValue {X : Fin 2 → Type*} (i : Fin 2) (_ : ∀ j, X j) (n : ℕ) : ℝ :=
  (![100, 10] : Fin 2 → ℝ) i * n

variable {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]

/-- **p. 180 and Figure 12.5** (Krishna): the multiunit English auction is *not* strategically
equivalent to the uniform-price auction. This is shown for two units and two bidders with known
values. (The text gives the same reason as for a single unit, information; in this example it
is information on the demand of the opponent.) -/
theorem claim_12_english_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (englishGame (K := 2) S knownValue) ((uniformPrice (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 followingStrategy
  -- the profits in the uniform-price auction in terms of the expected number of units and the price
  have hform : ∀ b : Fin 2 → BidVec 2, ∀ i, ((uniformPrice (Fin 2) 2).game S knownValue).payoff i b
      x = ((![100, 10] : Fin 2 → ℝ) i - clearingPrice fun j => (b j).1) *
        tieAverage (fun j => (b j).1) fun T => (units T i : ℝ) := by
    intro b i
    rw [mul_comm, ← tieAverage_mul_const]
    refine tieAverage_congr fun T _ => ?_
    simp only [knownValue, uniformPrice]
    ring
  have hsum : ∀ b : Fin 2 → BidVec 2, tieAverage (fun j => (b j).1) (fun T => (units T 0 : ℝ)) +
      tieAverage (fun j => (b j).1) (fun T => (units T 1 : ℝ)) = 2 := by
    intro b
    rw [← tieAverage_add]
    refine tieAverage_eq fun T hT => ?_
    have h1 := sum_units T
    rw [Fin.sum_univ_two, hT.card] at h1
    exact_mod_cast h1
  have hunits : ∀ T : Finset (Fin 2 × Fin 2), T = {(0, 0), (0, 1)} → units T 0 = 2 ∧ units T 1 = 0
    := by rintro T rfl; decide
  have hunits' : ∀ T : Finset (Fin 2 × Fin 2), T = {(0, 0), (1, 0)} →
      units T 0 = 1 ∧ units T 1 = 1 := by rintro T rfl; decide
  -- against the bids `(5, 5)` he wins both units at the price `5`
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid 5 5 le_rfl (by norm_num)))
  have hmatch : ∀ j, R j (followingProfile (pairBid 5 5 le_rfl (by norm_num)) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  obtain ⟨hp, hs⟩ := following_path_equal (c := 5) (by norm_num) (by norm_num)
  have h0 := hR.payoff 0 _ _ x hmatch
  have h1 := hR.payoff 1 _ _ x hmatch
  have e0 : (englishGame (K := 2) S knownValue).payoff 0
      (followingProfile (pairBid 5 5 le_rfl (by norm_num))) x = 190 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    rw [hp, (hunits T hT).1]
    norm_num [knownValue]
  have e1 : (englishGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 5 5 le_rfl (by norm_num))) x = 0 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    rw [hp, (hunits T hT).2]
    norm_num [knownValue]
  rw [e0, hform] at h0
  rw [e1, hform] at h1
  have h2 := hsum ![a, b]
  have hle : ∀ c : Fin 2 → BidVec 2, ∀ i,
      0 ≤ tieAverage (fun j => (c j).1) (fun T => (units T i : ℝ)) := fun c i =>
    le_tieAverage fun T _ => Nat.cast_nonneg _
  have hn0 := hle ![a, b] 0
  have hn1 := hle ![a, b] 1
  set p := clearingPrice fun j => ((![a, b] : Fin 2 → BidVec 2) j).1 with hpdef
  set m0 := tieAverage (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) (fun T => (units T 0 : ℝ))
    with hm0
  set m1 := tieAverage (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) (fun T => (units T 1 : ℝ))
    with hm1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hm1' : m1 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exfalso
      have : p = 10 := by linarith
      rw [this] at h0
      linarith
    · exact h
  have hp5 : p = 5 := by
    have : m0 = 2 := by linarith
    rw [this] at h0
    linarith
  -- so his second bid is at least `5`
  have ha5 : 5 ≤ a.1 1 := by
    obtain ⟨T, hT⟩ := exists_isWinning fun j => ((![a, b] : Fin 2 → BidVec 2) j).1
    have h3 := (hT.clearingPrice_spec (by norm_num)).2.1
    by_contra hlt
    -- bidder 1 would win a unit in every winning set
    have : ∀ T, IsWinning (fun j => ((![a, b] : Fin 2 → BidVec 2) j).1) T →
        (1 : ℝ) ≤ units T 1 := by
      intro T hT
      have h3 := (hT.clearingPrice_spec (by norm_num)).2.1
      have h4 : (0, 1) ∉ T := fun h => hlt (by
        have := h3 _ h
        rw [← hpdef, hp5] at this
        exact this)
      have h5 := sum_units T
      rw [Fin.sum_univ_two, hT.card] at h5
      have h6 : units T 0 ≤ 1 := by
        by_contra h7
        obtain ⟨l, hl, hlT⟩ := exists_won_ge (S := T) (i := 0) (k := 1) (by
          simp only [Fin.val_one]; omega)
        obtain rfl : l = 1 := le_antisymm (Fin.le_last l) hl
        exact h4 hlT
      exact_mod_cast (show 1 ≤ units T 1 by omega)
    have h7 := le_tieAverage this
    rw [← hm1, hm1'] at h7
    linarith
  -- against the bids `(6, 1)` he wins one unit at the price `1`
  obtain ⟨b', hb'⟩ := hR.left 1 (constStrategy (pairBid 6 1 (by norm_num) (by norm_num)))
  have hmatch' : ∀ j, R j (followingProfile (pairBid 6 1 (by norm_num) (by norm_num)) j)
      (![a, b'] j) := fun j => by fin_cases j <;> assumption
  obtain ⟨-, hp', hs', -⟩ := following_path (a := 6) (q := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have k0 := hR.payoff 0 _ _ x hmatch'
  have k1 := hR.payoff 1 _ _ x hmatch'
  have f0 : (englishGame (K := 2) S knownValue).payoff 0
      (followingProfile (pairBid 6 1 (by norm_num) (by norm_num))) x = 99 := by
    refine saleAverage_eq (by rw [hs']; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs', Finset.mem_singleton] at hT
    rw [hp', (hunits' T hT).1]
    norm_num [knownValue]
  have f1 : (englishGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 6 1 (by norm_num) (by norm_num))) x = 9 := by
    refine saleAverage_eq (by rw [hs']; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs', Finset.mem_singleton] at hT
    rw [hp', (hunits' T hT).2]
    norm_num [knownValue]
  rw [f0, hform] at k0
  rw [f1, hform] at k1
  have k2 := hsum ![a, b']
  have k3 := hle ![a, b'] 1
  have k4 : 0 ≤ clearingPrice fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1 := by
    obtain ⟨T, hT⟩ := exists_isWinning fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1
    obtain ⟨c, -, hc⟩ := (hT.clearingPrice_spec (by norm_num)).2.2
    rw [← hc]
    exact ((![a, b'] : Fin 2 → BidVec 2) c.1).2.2 c.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1
  set p' := clearingPrice fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1 with hpdef'
  set n0 := tieAverage (fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1) (fun T => (units T 0 : ℝ))
    with hn0'
  set n1 := tieAverage (fun j => ((![a, b'] : Fin 2 → BidVec 2) j).1) (fun T => (units T 1 : ℝ))
    with hn1'
  have hn1e : n1 = 1 := by
    have h3 : n0 = 2 - n1 := by linarith
    rw [h3] at k0
    have h4 : 5 * (n1 - 1) * (n1 * 5 + 1) * 9 = 0 := by nlinarith
    have h5 : n1 * 5 + 1 ≠ 0 := by linarith
    have h6 : (n1 - 1) = 0 := by
      by_contra h7
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h7) h5) (by norm_num)) h4
    linarith
  have hp1 : p' = 1 := by
    rw [hn1e] at k1
    linarith
  -- but he wins both units at this price
  have : n1 = 0 := by
    refine tieAverage_eq fun T hT => ?_
    have h3 := (hT.clearingPrice_spec (by norm_num)).1
    have h4 : (0, 1) ∈ T := by
      by_contra h
      have := h3 _ h
      rw [← hpdef', hp1] at this
      change a.1 1 ≤ 1 at this
      linarith
    have h5 : (0, 0) ∈ T := by
      by_contra h
      have := h3 _ h
      rw [← hpdef', hp1] at this
      change a.1 0 ≤ 1 at this
      have := a.2.1 (show (0 : Fin 2) ≤ 1 by decide)
      linarith
    have h6 : T = {(0, 0), (0, 1)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT.card]; decide)).symm
      simp [Finset.insert_subset_iff, h4, h5]
    rw [(hunits T h6).2]
    norm_num
  linarith

/-- **p. 180 and Figure 12.5** (Krishna): the Ausubel auction is *not* strategically equivalent to
the Vickrey auction. -/
theorem claim_12_ausubel_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (ausubelGame (K := 2) S knownValue) ((vickrey (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 followingStrategy
  -- the possible profits of bidder 1 in the Vickrey auction
  let F : Finset (Finset (Fin 2 × Fin 2)) → ℝ := fun W => saleAverage W fun T =>
    knownValue 1 x (units T 1) - (vickrey (Fin 2) 2).pay (fun _ => a.1) 1 (units T 1)
  refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)) ?_
  refine Set.Finite.of_finite_image (f := fun q => 10 - q)
    ((Set.finite_range F).subset ?_) (fun q _ q' _ h => by simpa using h)
  rintro _ ⟨q, hq, rfl⟩
  have hq6 : q < 6 := by linarith [hq.2]
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid 6 q hq6.le hq.1.le))
  have hmatch : ∀ j, R j (followingProfile (pairBid 6 q hq6.le hq.1.le) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  refine ⟨winningSets fun j => ((![a, b] : Fin 2 → BidVec 2) j).1, ?_⟩
  have h1 := hR.payoff 1 _ _ x hmatch
  obtain ⟨hend, hp, hs, ho⟩ := following_path hq.1.le hq6 (by norm_num)
  have e1 : (ausubelGame (K := 2) S knownValue).payoff 1
      (followingProfile (pairBid 6 q hq6.le hq.1.le)) x = 10 - q := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    have hu : units T 1 = 1 := by subst hT; decide
    have hc0 : clinched (ascendingPath (followingProfile (pairBid 6 q hq6.le hq.1.le)) 0) 1 = 0 :=
      clinched_start 0 1
    have hc1 : clinched (ascendingPath (followingProfile (pairBid 6 q hq6.le hq.1.le)) 1) 1 = 0 :=
      by rw [clinched, ho]; decide
    rw [ausubelPay, hend, hp, hu]
    simp [hc0, hc1, knownValue]
  rw [e1] at h1
  change _ = 10 - q
  rw [h1]
  refine saleAverage_congr fun T _ => ?_
  congr 1

/-! ### The Dutch auction -/

open Classical in
/-- The strategy of a bidder in the Dutch auction for two units who buys a unit at half the price
at which his opponent has bought the first one, and is not interested otherwise. -/
noncomputable def halfPriceStrategy : ClockStrategy (Fin 2) 2 := fun s =>
  pairBid (max (((s.exit (1, 0)).getD 0) / 2) 0) 0 (le_max_right _ _) le_rfl

/-- If the opponent buys the first unit at the price `p`, the bidder buys the other one at the price
`p / 2`. -/
theorem halfPrice_path {p : ℝ} (hp : 0 < p) (hp' : p < 20) :
    let σ : Fin 2 → ClockStrategy (Fin 2) 2 :=
      ![halfPriceStrategy, constStrategy (pairBid p 0 hp.le le_rfl)]
    dutchSales 20 σ = {{(0, 0), (1, 0)}} ∧ purchasePrice 20 σ (0, 0) = p / 2 := by
  intro σ
  set P := descendingPlan σ with hP
  have hall : ∀ c, c ∈ openClaims (clockStart (Fin 2) 2 (-20)) := fun c => by
    rw [openClaims_start]; exact Finset.mem_univ c
  have c0 : ∀ k, closingPlan P (clockStart (Fin 2) 2 (-20)) (0, k) = 0 := fun k => by
    have : P (clockStart (Fin 2) 2 (-20)) (0, k) = 0 := by
      change -(halfPriceStrategy (clockStart (Fin 2) 2 (-20)).mirror).1 k = 0
      simp only [halfPriceStrategy, UnitClock.mirror, clockStart, Option.map_none, Option.getD_none]
      fin_cases k <;> simp [pairBid]
    rw [closingPlan, this]
    exact max_eq_right (by norm_num [clockStart])
  have c1 : closingPlan P (clockStart (Fin 2) 2 (-20)) (1, 0) = -p :=
    max_eq_right (by change (-20 : ℝ) ≤ -p; linarith)
  have c2 : closingPlan P (clockStart (Fin 2) 2 (-20)) (1, 1) = 0 := by
    change max (-20) (-(0 : ℝ)) = 0
    norm_num
  obtain ⟨hp1, ho1, he1⟩ := clockStep_eq P (hall (1, 0)) c1 (fun d hd => by
    clear hd
    revert d
    rw [forall_claim, c0, c0, c1, c2]
    exact ⟨by linarith, by linarith, le_rfl, by linarith⟩)
  have hopen1 : openClaims (descendingPath 20 σ 1) = {(0, 0), (0, 1), (1, 1)} := by
    ext c
    change c ∈ openClaims (clockStep P (clockStart (Fin 2) 2 (-20))) ↔ _
    rw [ho1]
    revert c
    rw [forall_claim, c0, c0, c1, c2]
    simp only [hall, true_and]
    exact ⟨iff_of_true (by linarith) (by decide), iff_of_true (by linarith) (by decide),
      iff_of_false (lt_irrefl _) (by decide), iff_of_true (by linarith) (by decide)⟩
  set s := descendingPath 20 σ 1 with hs
  have hprice : s.price = -p := hp1
  have hx : s.exit (1, 0) = some (-p) := he1 _ (hall _) c1
  have hhalf : (halfPriceStrategy s.mirror).1 0 = p / 2 := by
    change max (((s.mirror.exit (1, 0)).getD 0) / 2) 0 = p / 2
    simp only [UnitClock.mirror, hx, Option.map_some, neg_neg, Option.getD_some]
    exact max_eq_left (by linarith)
  have d0 : closingPlan P s (0, 0) = -(p / 2) := by
    change max s.price (-(halfPriceStrategy s.mirror).1 0) = _
    rw [hhalf, hprice]
    exact max_eq_right (by linarith)
  have d1 : closingPlan P s (0, 1) = 0 := by
    change max s.price (-(0 : ℝ)) = _
    rw [hprice, neg_zero]
    exact max_eq_right (by linarith)
  have d2 : closingPlan P s (1, 1) = 0 := by
    change max s.price (-(0 : ℝ)) = _
    rw [hprice, neg_zero]
    exact max_eq_right (by linarith)
  obtain ⟨-, ho2, he2⟩ := clockStep_eq P (s := s) (c := (0, 0)) (by rw [hopen1]; decide) d0
    (fun d hd => by
      rw [hopen1] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [d0]
      · rw [d1]; linarith
      · rw [d2]; linarith)
  have hopen2 : openClaims (descendingPath 20 σ 2) = {(0, 1), (1, 1)} := by
    ext c
    change c ∈ openClaims (clockStep P s) ↔ _
    rw [ho2, hopen1]
    revert c
    rw [forall_claim, d0, d1, d2]
    exact ⟨iff_of_false (fun h => lt_irrefl _ h.2) (by decide),
      iff_of_true ⟨by decide, by linarith⟩ (by decide),
      iff_of_false (fun h => absurd h.1 (by decide)) (by decide),
      iff_of_true ⟨by decide, by linarith⟩ (by decide)⟩
  have hend : descendingEnd 20 σ = 2 := by
    refine stopRound_eq P (clockStart (Fin 2) 2 (-20)) (t := 1) ?_ ?_
    · change 2 < (openClaims (descendingPath 20 σ 1)).card
      rw [hopen1]; decide
    · change (openClaims (descendingPath 20 σ 2)).card ≤ 2
      rw [hopen2]; decide
  refine ⟨?_, ?_⟩
  · ext T
    rw [mem_dutchSales, hend, hopen2, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -, h3⟩
      refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [h1]; decide)
      have key : ∀ c : Fin 2 × Fin 2, c ∉ ({(0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) →
          c ∈ ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
      exact key c (h3 c hc)
    · rintro rfl
      refine ⟨by decide, fun c hc => ?_, by decide⟩
      change c ∉ openClaims (descendingPath 20 σ 1) at hc
      rw [hopen1] at hc
      revert c
      decide
  · rw [purchasePrice, hend]
    have : (descendingPath 20 σ 2).exit (0, 0) = some (-(p / 2)) :=
      he2 _ (by rw [hopen1]; decide) d0
    rw [this, Option.getD_some, neg_neg]

/-- **p. 180** (Krishna): the multiunit Dutch auction is *not* strategically equivalent to the
discriminatory auction. The text explains this by interdependent values; it holds for known
values too, as strategies can react to the prices at which units are sold. -/
theorem claim_12_dutch_not_strategic (S : SignalStructure X) :
    ¬ PrivateValues.StrategicallyEquivalent
      (dutchGame (K := 2) 20 S knownValue) ((discriminatory (Fin 2) 2).game S knownValue) := by
  rintro ⟨R, hR⟩
  have := S.prior_prob
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  obtain ⟨a, ha⟩ := hR.left 0 halfPriceStrategy
  -- the possible profits of bidder 0 in the discriminatory auction
  let F : Finset (Finset (Fin 2 × Fin 2)) → ℝ := fun W => saleAverage W fun T =>
    knownValue 0 x (units T 0) - totalValue a.1 (units T 0)
  refine (Set.Ioo_infinite (show (0 : ℝ) < 20 by norm_num)) ?_
  refine Set.Finite.of_finite_image (f := fun p => 100 - p / 2)
    ((Set.finite_range F).subset ?_) (fun p _ p' _ h => by
      simp only at h
      linarith)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, hb⟩ := hR.left 1 (constStrategy (pairBid p 0 hp.1.le le_rfl))
  have hmatch : ∀ j, R j ((![halfPriceStrategy, constStrategy (pairBid p 0 hp.1.le le_rfl)] :
      Fin 2 → ClockStrategy (Fin 2) 2) j) (![a, b] j) :=
    fun j => by fin_cases j <;> assumption
  refine ⟨winningSets fun j => ((![a, b] : Fin 2 → BidVec 2) j).1, ?_⟩
  have h1 := hR.payoff 0 _ _ x hmatch
  obtain ⟨hs, hpp⟩ := halfPrice_path hp.1 hp.2
  have e1 : (dutchGame (K := 2) 20 S knownValue).payoff 0
      ![halfPriceStrategy, constStrategy (pairBid p 0 hp.1.le le_rfl)] x = 100 - p / 2 := by
    refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
    rw [hs, Finset.mem_singleton] at hT
    have hu : units T 0 = 1 := by subst hT; decide
    have hf : (T.filter fun c => c.1 = 0) = {(0, 0)} := by subst hT; decide
    rw [hu, dutchPay, hf, Finset.sum_singleton, hpp]
    norm_num [knownValue]
  rw [e1] at h1
  exact h1.symm

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The information in a multiunit English auction matters even with private values

Krishna, *Auction Theory*, p. 180: "with private values, this information is irrelevant", on the
information that becomes available in the course of a multiunit English auction.

`claim_12_english_information_printed_false`: two units, two bidders, independent private values.
Bidder `0` has the values `(100, 100)`. Bidder `1` has the values `(60, 1)` or `(60, 60)` with equal
probability. Truthful bidding is a Bayesian-Nash equilibrium of the uniform-price auction. But the
same behaviour is not an equilibrium of the English auction: if bidder `1` gives up exactly one unit
at the price `1`, then bidder `0` knows that he can stop the auction at this price by giving up a
unit too, and he is better off if he does so.

So behaviour according to equilibrium bid vectors of the sealed-bid auction need not be an
equilibrium of the open auction. (The statement does not exclude that the English auction has
some other equilibrium with the same outcomes.)
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- The two bidders' values: `(100, 100)`, and `(60, 1)` or `(60, 60)`. -/
noncomputable def englishInfoValue : Fin 2 → Bool → BidVec 2 := fun i t =>
  if i = 0 then pairBid 100 100 le_rfl (by norm_num)
  else if t then pairBid 60 1 (by norm_num) (by norm_num)
  else pairBid 60 60 le_rfl (by norm_num)

/-- A fair coin. -/
noncomputable def fairCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

theorem integral_fairCoin (g : Bool → ℝ) : ∫ t, g t ∂fairCoin = (g true + g false) / 2 := by
  have h : ∀ t, Integrable g ((2 : ENNReal)⁻¹ • Measure.dirac t) := fun t =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoin, integral_add_measure (h _) (h _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Independent signals, each given by a fair coin. -/
noncomputable def coinSignals : SignalStructure fun _ : Fin 2 => Bool :=
  haveI := isProbabilityMeasure_fairCoin
  SignalStructure.indep fun _ => fairCoin

/-- The expected payoff of bidder `0`, who has only to average over the two types of his
opponent. -/
theorem interim_coinSignals {A : Type*} (u : Fin 2 → (Fin 2 → A) → (Fin 2 → Bool) → ℝ)
    (α : Fin 2 → Bool → A) (t : Bool) (a : A) :
    IncompleteGame.interim (A := fun _ => A) ⟨coinSignals, u⟩ α 0 t a =
      (u 0 ![a, α 1 true] ![t, true] + u 0 ![a, α 1 false] ![t, false]) / 2 := by
  have := isProbabilityMeasure_fairCoin
  rw [coinSignals, IncompleteGame.interim_indep _ _ _ _ _ _ (measurable_of_finite _)]
  have h : ∀ x : Fin 2 → Bool, u 0 (Function.update (playAt α x) 0 a) (Function.update x 0 t) =
      (fun s => u 0 ![a, α 1 s] ![t, s]) (x 1) := fun x => by
    have h1 : Function.update (playAt α x) 0 a = ![a, α 1 (x 1)] := by
      funext j; fin_cases j <;> rfl
    have h2 : Function.update x 0 t = ![t, x 1] := by
      funext j; fin_cases j <;> rfl
    rw [h1, h2]
  simp only [h]
  have hmap := integral_map (μ := Measure.pi fun _ : Fin 2 => fairCoin)
    (measurable_pi_apply (1 : Fin 2)).aemeasurable
    (measurable_of_finite fun s => u 0 ![a, α 1 s] ![t, s]).aestronglyMeasurable
  rw [← integral_fairCoin fun s => u 0 ![a, α 1 s] ![t, s], ← hmap]
  exact congrArg (fun μ => ∫ s, u 0 ![a, α 1 s] ![t, s] ∂μ)
    (measurePreserving_eval (fun _ : Fin 2 => fairCoin) 1).map_eq

theorem totalValue_pair (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) :
    totalValue (pairBid a b hab hb).1 0 = 0 ∧ totalValue (pairBid a b hab hb).1 1 = a ∧
      totalValue (pairBid a b hab hb).1 2 = a + b := by
  simp [totalValue, pairBid, Fin.sum_univ_two]

/-- Bidder `0`'s payoff in the uniform-price auction against the bids `(60, c)`. If his second bid
is at least `60`, the payoff is at most `80`; otherwise it is at most `100 - c`. -/
theorem uniform_payoff_le (a : BidVec 2) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (60 ≤ a.1 1 → (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1) 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) ≤ 80) ∧
      (a.1 1 < 60 → (uniformPrice (Fin 2) 2).payoff
        (fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1) 0
          (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) ≤ 100 - c) := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1
    with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![a, pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  obtain ⟨h0, h1, h2⟩ := totalValue_pair 100 100 le_rfl (by norm_num)
  have hcomp := fun k => competing_of_two hbA (i := 0) (j := 1) (by decide) (by decide) k
  have hc0 : competing b 0 0 = 60 := hcomp 0
  have hc1 : competing b 0 1 = c := hcomp 1
  constructor
  · intro ha
    refine tieAverage_le fun T hT => ?_
    have hu := units_le T 0
    change _ - ((units T 0 : ℕ) : ℝ) * clearingPrice b ≤ 80
    interval_cases hn : units T 0
    · rw [h0]; norm_num
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 0) (by simpa using hn)).1 1 rfl
      have h4 : a.1 1 ≤ clearingPrice b := h3 ▸ le_max_left _ _
      rw [h1]; push_cast; linarith
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 1) (by simpa using hn)).2 rfl
      have h4 : clearingPrice b = 60 := h3.trans hc0
      rw [h2, h4]; norm_num
  · intro ha
    refine tieAverage_le fun T hT => ?_
    have hu := units_le T 0
    change _ - ((units T 0 : ℕ) : ℝ) * clearingPrice b ≤ 100 - c
    interval_cases hn : units T 0
    · rw [h0]; norm_num; linarith
    · have h3 := (claim_12_price_a hbA hT (i := 0) (k := 0) (by simpa using hn)).1 1 rfl
      have h4 : c ≤ clearingPrice b := h3 ▸ (hc1 ▸ le_max_right _ _)
      rw [h1]; push_cast; linarith
    · exfalso
      have h3 := hT.competing_le hbA (i := 0) (k := 1) (by rw [hn]; decide)
      have h4 : (60 : ℝ) ≤ a.1 1 := hc0 ▸ h3
      linarith

/-- With truthful bidding bidder `0` wins both units at the price `60`. -/
theorem uniform_payoff_truthful {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] :
        Fin 2 → BidVec 2) j).1) 0 (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num),
    pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1 with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  have hc0 : competing b 0 0 = 60 :=
    competing_of_two hbA (i := 0) (j := 1) (by decide) (by decide) 0
  have hall : ∀ T, IsWinning b T → units T 0 = 2 := by
    rw [claim_12_units_iff b hbA 0 le_rfl]
    refine ⟨fun k hk => ?_, fun k hk => absurd hk k.2.ne⟩
    obtain rfl : k = 1 := Fin.ext (by simpa using hk)
    change competing b 0 0 < 100
    rw [hc0]; norm_num
  rw [MultiunitFormat.payoff_eq_of_units _ hall]
  obtain ⟨T, hT⟩ := exists_isWinning b
  have h3 := (claim_12_price_a hbA hT (i := 0) (k := 1) (by simpa using hall T hT)).2 rfl
  have h4 : clearingPrice b = 60 := h3.trans hc0
  change _ - ((2 : ℕ) : ℝ) * clearingPrice b = 80
  rw [(totalValue_pair 100 100 le_rfl (by norm_num)).2.2, h4]
  norm_num

/-- Against the bids `(100, 100)` a bidder with values of at most `60` cannot make a profit. -/
theorem uniform_payoff_rival (a : BidVec 2) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), a] : Fin 2 → BidVec 2) j).1) 1
        (totalValue (pairBid 60 c hc' hc).1) ≤ 0 := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num), a] :
    Fin 2 → BidVec 2) j).1 with hb
  obtain ⟨h0, h1, h2⟩ := totalValue_pair 60 c hc' hc
  refine tieAverage_le fun T hT => ?_
  have hu := units_le T 1
  have hsum := sum_units T
  rw [Fin.sum_univ_two, hT.card] at hsum
  have hprice : 0 < units T 1 → 100 ≤ clearingPrice b := fun h => by
    obtain ⟨k, -, hk⟩ := exists_lost_le (S := T) (i := 0) (k := 1)
      (by simp only [Fin.val_one]; omega)
    have h5 := (hT.clearingPrice_spec (by norm_num)).1 _ hk
    have h6 : b 0 k = 100 := by fin_cases k <;> rfl
    exact h6 ▸ h5
  change _ - ((units T 1 : ℕ) : ℝ) * clearingPrice b ≤ 0
  interval_cases hn : units T 1
  · rw [h0]; norm_num
  · have := hprice one_pos
    rw [h1]; push_cast; linarith
  · have := hprice two_pos
    rw [h2]; push_cast; linarith

/-- With truthful bidding bidder `1` gets nothing. -/
theorem uniform_payoff_rival_truthful {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 60) :
    0 ≤ (uniformPrice (Fin 2) 2).payoff
      (fun j => ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] :
        Fin 2 → BidVec 2) j).1) 1 (totalValue (pairBid 60 c hc' hc).1) := by
  set b : Fin 2 → Fin 2 → ℝ := fun j => ((![pairBid 100 100 le_rfl (by norm_num),
    pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).1 with hb
  have hbA : ∀ j, Antitone (b j) := fun j =>
    ((![pairBid 100 100 le_rfl (by norm_num), pairBid 60 c hc' hc] : Fin 2 → BidVec 2) j).2.1
  have hc1 : competing b 1 1 = 100 :=
    competing_of_two hbA (i := 1) (j := 0) (by decide) (by decide) 1
  have hall : ∀ T, IsWinning b T → units T 1 = 0 := by
    rw [claim_12_units_iff b hbA 1 (Nat.zero_le _)]
    refine ⟨fun k hk => absurd hk (Nat.succ_ne_zero _), fun k hk => ?_⟩
    obtain rfl : k = 0 := Fin.ext (by simpa using hk)
    change 60 < competing b 1 1
    rw [hc1]; norm_num
  rw [MultiunitFormat.payoff_eq_of_units _ hall, totalValue_zero, (pay_zero b 1).2.1]
  norm_num

/-- **p. 180** (Krishna): "with private values, this information is irrelevant", said of the
multiunit English auction, is false. With the independent private values `englishInfoValue`,
truthful bidding is an equilibrium of the uniform-price auction, but reducing one's demand in the
same way is not an equilibrium of the English auction: bidder `0` gains if he uses the
information that his opponent has given up one unit. -/
theorem claim_12_english_information_printed_false :
    ((uniformPrice (Fin 2) 2).privateGame coinSignals englishInfoValue).IsBNE englishInfoValue ∧
      ¬ (englishGame coinSignals (privateValue englishInfoValue)).IsBNE
        fun i t => constStrategy (englishInfoValue i t) := by
  have hv0 : ∀ t, englishInfoValue 0 t = pairBid 100 100 le_rfl (by norm_num) := fun t => rfl
  have hv1 : englishInfoValue 1 true = pairBid 60 1 (by norm_num) (by norm_num) := rfl
  have hv2 : englishInfoValue 1 false = pairBid 60 60 le_rfl (by norm_num) := rfl
  constructor
  · intro i t a
    fin_cases i
    · refine (interim_coinSignals _ _ t a).trans_le ?_
      refine le_trans ?_ (interim_coinSignals _ _ t _).ge
      have h1 := uniform_payoff_le a (c := 1) (by norm_num) (by norm_num)
      have h2 := uniform_payoff_le a (c := 60) (by norm_num) le_rfl
      have h3 := uniform_payoff_truthful (c := 1) (by norm_num) (by norm_num)
      have h4 := uniform_payoff_truthful (c := 60) (by norm_num) le_rfl
      change ((uniformPrice (Fin 2) 2).payoff _ 0 _ + (uniformPrice (Fin 2) 2).payoff _ 0 _) / 2 ≤
        ((uniformPrice (Fin 2) 2).payoff _ 0 _ + (uniformPrice (Fin 2) 2).payoff _ 0 _) / 2
      rw [hv1, hv2]
      refine le_trans ?_ (show (80 + 80 : ℝ) / 2 ≤ _ from ?_)
      · rcases le_or_gt 60 (a.1 1) with h | h
        · have h5 := h1.1 h
          have h6 := h2.1 h
          change _ ≤ _ at h5
          change _ ≤ _ at h6
          exact div_le_div_of_nonneg_right (add_le_add h5 h6) (by norm_num)
        · have h5 := h1.2 h
          have h6 := h2.2 h
          refine (div_le_div_of_nonneg_right (add_le_add h5 h6) (by norm_num)).trans ?_
          norm_num
      · exact div_le_div_of_nonneg_right (add_le_add h3.ge h4.ge) (by norm_num)
    · have hown := (coinSignals.post_spec 1).own t
      have hfin : ∀ g : (Fin 2 → Bool) → ℝ, Integrable g (coinSignals.post 1 t) := fun g => by
        have := ((coinSignals.post_spec 1).markov).isProbabilityMeasure t
        exact Integrable.of_finite
      refine integral_mono_ae (hfin _) (hfin _) ?_
      filter_upwards [hown] with x hx
      have h1 : ∀ a' : BidVec 2, Function.update (playAt englishInfoValue x) 1 a' =
          ![pairBid 100 100 le_rfl (by norm_num), a'] := fun a' => by
        funext j; fin_cases j <;> rfl
      change (uniformPrice (Fin 2) 2).payoff (fun j =>
        (Function.update (playAt englishInfoValue x) 1 a j).1) 1
          (totalValue (englishInfoValue 1 (x 1)).1) ≤ (uniformPrice (Fin 2) 2).payoff (fun j =>
            (Function.update (playAt englishInfoValue x) 1 (englishInfoValue 1 t) j).1) 1
              (totalValue (englishInfoValue 1 (x 1)).1)
      rw [h1, h1, hx]
      cases t
      · rw [hv2]
        exact (uniform_payoff_rival a (by norm_num) le_rfl).trans
          (uniform_payoff_rival_truthful (by norm_num) le_rfl)
      · rw [hv1]
        exact (uniform_payoff_rival a (by norm_num) (by norm_num)).trans
          (uniform_payoff_rival_truthful (by norm_num) (by norm_num))
  · intro h
    have h1 := h 0 true followingStrategy
    unfold englishGame at h1
    rw [interim_coinSignals, interim_coinSignals] at h1
    have hval : ∀ s, privateValue englishInfoValue 0 (![true, s] : Fin 2 → Bool) =
        totalValue (pairBid 100 100 le_rfl (by norm_num)).1 := fun s => rfl
    obtain ⟨-, v1, v2⟩ := totalValue_pair 100 100 le_rfl (by norm_num)
    -- the payoffs of the bidder who follows
    have f1 : englishPayoff ![followingStrategy, constStrategy (englishInfoValue 1 true)] 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 99 := by
      obtain ⟨-, hp, hs, -⟩ := following_path (a := 60) (q := 1) (by norm_num) (by norm_num)
        (by norm_num)
      change englishPayoff (followingProfile (pairBid 60 1 (by norm_num) (by norm_num))) 0 _ = 99
      refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
      rw [hs, Finset.mem_singleton] at hT
      have hu : units T 0 = 1 := by subst hT; decide
      rw [hp, hu, v1]
      norm_num
    have f2 : englishPayoff ![followingStrategy, constStrategy (englishInfoValue 1 false)] 0
        (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
      obtain ⟨hp, hs⟩ := following_path_equal (c := 60) (by norm_num) (by norm_num)
      change englishPayoff (followingProfile (pairBid 60 60 le_rfl (by norm_num))) 0 _ = 80
      refine saleAverage_eq (by rw [hs]; exact Finset.singleton_nonempty _) fun T hT => ?_
      rw [hs, Finset.mem_singleton] at hT
      have hu : units T 0 = 2 := by subst hT; decide
      rw [hp, hu, v2]
      norm_num
    -- the payoffs of the bidder who does not react
    have g : ∀ s, englishPayoff ![constStrategy (englishInfoValue 0 true),
        constStrategy (englishInfoValue 1 s)] 0
          (totalValue (pairBid 100 100 le_rfl (by norm_num)).1) = 80 := by
      intro s
      have h2 : (![constStrategy (englishInfoValue 0 true), constStrategy (englishInfoValue 1 s)] :
          Fin 2 → ClockStrategy (Fin 2) 2) = fun j => constStrategy
            ((![englishInfoValue 0 true, englishInfoValue 1 s] : Fin 2 → BidVec 2) j) := by
        funext j; fin_cases j <;> rfl
      rw [h2, claim_12_english (by norm_num)]
      cases s
      · exact uniform_payoff_truthful (c := 60) (by norm_num) le_rfl
      · exact uniform_payoff_truthful (c := 1) (by norm_num) (by norm_num)
    simp only [hval, f1, f2, g] at h1
    norm_num at h1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A discriminatory auction with single-unit demand

Krishna, *Auction Theory*, §13.1 (p. 186), the case of single-unit demand.

Two units are sold to three bidders. Each wants only one unit, and the values of this unit are
independent and uniform on `[0, 1]`. `singleUnit_isBNE`: bidding
`β(x) = x (3 - 2 x) / (3 (2 - x))` for the first unit and `0` for the second one is an equilibrium
of the discriminatory auction. `β(x)` is the expected value of the lower one of the two rival
values, given that it is below `x`.

The module `DutchInformation` shows that this equilibrium has no counterpart in the multiunit Dutch
auction.

Signals are real numbers; the value belonging to the signal `r` is `clip r`, the point of `[0, 1]`
that is closest to `r`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The bidding function -/

/-- The equilibrium bid for one of two units if there are three bidders with single-unit demand and
uniform values. -/
noncomputable def singleBid (x : ℝ) : ℝ := x * (3 - 2 * x) / (3 * (2 - x))

theorem singleBid_mul {x : ℝ} (hx : x ≤ 1) :
    singleBid x * (2 * x - x ^ 2) = x ^ 2 - 2 * x ^ 3 / 3 := by
  have : 2 - x ≠ 0 := by linarith
  unfold singleBid
  field_simp

theorem singleBid_strictMono : StrictMonoOn singleBid (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have h1 : 0 < 3 * (2 - x) := by linarith [hx.2]
  have h2 : 0 < 3 * (2 - y) := by linarith [hy.2]
  unfold singleBid
  rw [div_lt_div_iff₀ h1 h2]
  have h3 : 1 < (2 - x) * (2 - y) := by nlinarith [hx.2, hy.2, hxy]
  nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h3)]

theorem singleBid_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ singleBid x :=
  div_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (by linarith [hx.2])

theorem singleBid_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < singleBid x :=
  div_pos (mul_pos hx.1 (by linarith [hx.2])) (by linarith [hx.2])

theorem singleBid_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : singleBid x ≤ x := by
  unfold singleBid
  rw [div_le_iff₀ (by linarith [hx.2])]
  nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.2 hx.2)]

theorem singleBid_continuousOn : ContinuousOn singleBid (Set.Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
  have := hx.2
  exact ne_of_gt (by linarith)

theorem measurable_singleBid : Measurable singleBid := by
  unfold singleBid
  fun_prop

/-! ### The model -/

/-- The point of `[0, 1]` that is closest to `r`. -/
noncomputable def clip (r : ℝ) : ℝ := max 0 (min r 1)

theorem clip_mem (r : ℝ) : clip r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clip_of_mem {r : ℝ} (h : r ∈ Set.Icc (0 : ℝ) 1) : clip r = r := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

theorem measurable_clip : Measurable clip :=
  measurable_const.max (measurable_id.min measurable_const)

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw]⟩

/-- Values above `s`, and values of at least `s`, have probability `1 - s`. -/
theorem unitLaw_clip {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw {r | s < clip r} = ENNReal.ofReal (1 - s) ∧
      unitLaw {r | s ≤ clip r} = ENNReal.ofReal (1 - s) := by
  have hm1 : MeasurableSet {r | s < clip r} := measurableSet_lt measurable_const measurable_clip
  have hm2 : MeasurableSet {r | s ≤ clip r} := measurableSet_le measurable_const measurable_clip
  constructor
  · rw [unitLaw, Measure.restrict_apply hm1, ← Real.volume_Ioc]
    congr 1
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rw [clip_of_mem h2] at h1
      exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩
      have h3 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans h1.le, h2⟩
      exact ⟨by rwa [clip_of_mem h3], h3⟩
  · rw [unitLaw, Measure.restrict_apply hm2, ← Real.volume_Icc]
    congr 1
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rw [clip_of_mem h2] at h1
      exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩
      have h3 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans h1, h2⟩
      exact ⟨by rwa [clip_of_mem h3], h3⟩

/-- Three independent uniform signals. -/
noncomputable def unitSignals : SignalStructure fun _ : Fin 3 => ℝ :=
  haveI := isProbabilityMeasure_unitLaw
  SignalStructure.indep fun _ => unitLaw

/-- Single-unit demand: the first unit has the value `clip r`, the second unit is worthless. -/
noncomputable def singleValue (r : ℝ) : BidVec 2 := pairBid (clip r) 0 (clip_mem r).1 le_rfl

/-- The strategy `β`. -/
noncomputable def singleStrategy (r : ℝ) : BidVec 2 :=
  pairBid (singleBid (clip r)) 0 (singleBid_nonneg (clip_mem r)) le_rfl

theorem totalValue_single {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    totalValue (pairBid v 0 hv le_rfl).1 n = if 0 < n then v else 0 := by
  rw [totalValue, Fin.sum_univ_two]
  change (if 0 < n then v else 0) + (if 1 < n then 0 else 0) = _
  simp

/-! ### Payoffs for given bids -/

/-- An upper bound for the profit of a bidder with single-unit demand in the discriminatory auction:
to win he must beat or equal the bid of a rival. -/
theorem disc_payoff_le {b : Fin 3 → BidVec 2} {i : Fin 3} {v : ℝ} (hv : 0 ≤ v) :
    (discriminatory (Fin 3) 2).payoff (fun j => (b j).1) i
      (totalValue (pairBid v 0 hv le_rfl).1) ≤
        if ∃ j, j ≠ i ∧ (b j).1 0 ≤ (b i).1 0 then max (v - (b i).1 0) 0 else 0 := by
  have hbA : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  refine tieAverage_le fun T hT => ?_
  change totalValue _ _ - totalValue (b i).1 _ ≤ _
  rw [totalValue_single hv]
  by_cases hn : 0 < units T i
  · have h1 : ∃ j, j ≠ i ∧ (b j).1 0 ≤ (b i).1 0 := by
      by_contra h
      push Not at h
      have h2 := hT.competing_le hbA (i := i) (k := 0) hn
      refine absurd h2 (not_le.2 ?_)
      rw [competing, lt_orderStat_iff (by omega)
        ((Nat.succ_le_of_lt (Fin.rev (0 : Fin 2)).2).trans (le_card_rivalBids (K := 2) i))]
      let e : {j // j ≠ i} ↪ {j // j ≠ i} × Fin 2 := ⟨fun j => (j, 0), fun _ _ h =>
        (Prod.ext_iff.1 h).1⟩
      calc ((Fin.rev (0 : Fin 2) : Fin 2) : ℕ) + 1 = Fintype.card {j // j ≠ i} := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; rfl
        _ = (Finset.univ.map e).card := by rw [Finset.card_map, Finset.card_univ]
        _ ≤ _ := Finset.card_le_card fun c hc => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hc
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h j j.2⟩
    simp only [hn, h1, ↓reduceIte]
    refine le_max_of_le_left ?_
    have h3 : (b i).1 0 ≤ totalValue (b i).1 (units T i) := by
      rw [totalValue, Fin.sum_univ_two]
      have h4 := (b i).2.2 1
      have h5 : ((0 : Fin 2) : ℕ) < units T i := hn
      simp only [h5, ↓reduceIte]
      split_ifs <;> linarith
    linarith
  · have h0 : units T i = 0 := by omega
    rw [h0, totalValue_zero]
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl

/-- The profit of a bidder who bids `(a, 0)` with `a ≤ v`: he wins if he beats one of the two
rivals. -/
theorem disc_payoff_ge {b : Fin 3 → BidVec 2} {i : Fin 3} {v : ℝ} (hv : 0 ≤ v)
    (h0 : ∀ j, (b j).1 1 = 0) (hle : (b i).1 0 ≤ v) :
    (if ∃ j, j ≠ i ∧ (b j).1 0 < (b i).1 0 then v - (b i).1 0 else 0) ≤
      (discriminatory (Fin 3) 2).payoff (fun j => (b j).1) i
        (totalValue (pairBid v 0 hv le_rfl).1) := by
  have hbA : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  refine le_tieAverage fun T hT => ?_
  change _ ≤ totalValue _ _ - totalValue (b i).1 _
  have hpay : totalValue (b i).1 (units T i) = if 0 < units T i then (b i).1 0 else 0 := by
    rw [totalValue, Fin.sum_univ_two, h0 i]
    change (if 0 < units T i then _ else _) + (if 1 < units T i then _ else _) = _
    simp
  rw [totalValue_single hv, hpay]
  by_cases hn : 0 < units T i
  · simp only [hn, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · linarith
  · have h1 : ¬ ∃ j, j ≠ i ∧ (b j).1 0 < (b i).1 0 := by
      rintro ⟨j, hj, hlt⟩
      have h2 := hT.le_competing hbA (i := i) (k := 0) (by simpa using hn)
      rw [competing, le_orderStat_iff (by omega)
        ((Nat.succ_le_of_lt (Fin.rev (0 : Fin 2)).2).trans (le_card_rivalBids (K := 2) i))] at h2
      have hpos : 0 < (b i).1 0 := lt_of_le_of_lt ((b j).2.2 0) hlt
      -- only the third bidder has a bid that is high enough
      have h3 : (Finset.univ.filter fun c : {l // l ≠ i} × Fin 2 =>
          (b i).1 0 ≤ (b c.1).1 c.2).card ≤ 1 := by
        refine Finset.card_le_one.2 fun c hc d hd => ?_
        have key : ∀ c : {l // l ≠ i} × Fin 2, (b i).1 0 ≤ (b c.1).1 c.2 →
            c.2 = 0 ∧ (c.1 : Fin 3) ≠ j := fun c hc => by
          have h4 : c.2 = 0 := by
            by_contra h5
            have h6 : c.2 = 1 := by omega
            rw [h6, h0] at hc
            linarith
          refine ⟨h4, fun h5 => ?_⟩
          rw [h4, h5] at hc
          linarith
        obtain ⟨c1, c2⟩ := key c (Finset.mem_filter.1 hc).2
        obtain ⟨d1, d2⟩ := key d (Finset.mem_filter.1 hd).2
        refine Prod.ext (Subtype.ext ?_) (c1.trans d1.symm)
        have hci := c.1.2
        have hdi := d.1.2
        omega
      exact absurd (h2.trans h3) (by decide)
    simp only [hn, h1, ↓reduceIte, sub_self, le_refl]

/-! ### The equilibrium -/

/-- The probability that at least one of the two rivals has a value of at most `s`, or below `s`. -/
theorem prob_rival (i : Fin 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin 3 => unitLaw).real {x | ∃ j, j ≠ i ∧ clip (x j) ≤ s} =
        2 * s - s ^ 2 ∧
      (Measure.pi fun _ : Fin 3 => unitLaw).real {x | ∃ j, j ≠ i ∧ clip (x j) < s} =
        2 * s - s ^ 2 := by
  have := isProbabilityMeasure_unitLaw
  have hs' : 0 ≤ 1 - s := by linarith [hs.2]
  have hrect : ∀ U : Set ℝ, unitLaw U = ENNReal.ofReal (1 - s) →
      (Measure.pi fun _ : Fin 3 => unitLaw).real
        (Set.univ.pi fun j => if j = i then Set.univ else U) = (1 - s) ^ 2 := by
    intro U hU
    rw [measureReal_def, Measure.pi_pi]
    have h1 : ∀ j : Fin 3, unitLaw (if j = i then Set.univ else U) =
        if j = i then 1 else ENNReal.ofReal (1 - s) := fun j => by
      split_ifs
      · exact measure_univ
      · exact hU
    simp only [h1]
    have h2 : ∏ j : Fin 3, (if j = i then (1 : ENNReal) else ENNReal.ofReal (1 - s)) =
        ENNReal.ofReal (1 - s) ^ 2 := by
      fin_cases i <;> simp [Fin.prod_univ_three, pow_two]
    rw [h2, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs']
  have hmc : ∀ j : Fin 3, Measurable fun x : Fin 3 → ℝ => clip (x j) := fun j =>
    measurable_clip.comp (measurable_pi_apply j)
  constructor
  · have hset : {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s} =
        (Set.univ.pi fun j => if j = i then Set.univ else {r | s < clip r})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, not_forall]
      refine exists_congr fun j => ?_
      by_cases hj : j = i <;> simp [hj]
    have hm : MeasurableSet
        (Set.univ.pi fun j : Fin 3 => if j = i then Set.univ else {r | s < clip r}) :=
      MeasurableSet.univ_pi fun j => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_lt measurable_const measurable_clip
    rw [hset, probReal_compl_eq_one_sub hm, hrect _ (unitLaw_clip hs).1]
    ring
  · have hset : {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < s} =
        (Set.univ.pi fun j => if j = i then Set.univ else {r | s ≤ clip r})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, not_forall]
      refine exists_congr fun j => ?_
      by_cases hj : j = i <;> simp [hj]
    have hm : MeasurableSet
        (Set.univ.pi fun j : Fin 3 => if j = i then Set.univ else {r | s ≤ clip r}) :=
      MeasurableSet.univ_pi fun j => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_le measurable_const measurable_clip
    rw [hset, probReal_compl_eq_one_sub hm, hrect _ (unitLaw_clip hs).2]
    ring

/-- The expected profit of a bidder with the value `v` who bids like the type `s` is highest for
`s = v`. -/
theorem single_optimal {v s : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    max (v - singleBid s) 0 * (2 * s - s ^ 2) ≤ (v - singleBid v) * (2 * v - v ^ 2) := by
  have h1 := singleBid_mul hv.2
  have h2 := singleBid_mul hs.2
  have h3 : 0 ≤ 2 * s - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h4 : 0 ≤ (v - singleBid v) * (2 * v - v ^ 2) :=
    mul_nonneg (sub_nonneg.2 (singleBid_le hv)) (by nlinarith [hv.1, hv.2])
  rcases le_total (v - singleBid s) 0 with h | h
  · rw [max_eq_right h, zero_mul]; exact h4
  · rw [max_eq_left h, sub_mul, sub_mul, h1, h2]
    have h5 : 0 ≤ (v - s) ^ 2 * (1 - (v + 2 * s) / 3) :=
      mul_nonneg (sq_nonneg _) (by linarith [hv.2, hs.2])
    nlinarith [h5]

theorem measurable_singleValue : Measurable singleValue := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact measurable_clip
  · exact measurable_const

theorem measurable_singleStrategy : Measurable singleStrategy := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact measurable_singleBid.comp measurable_clip
  · exact measurable_const

/-- With two units, three bidders, single-unit demand and independent uniform values, bidding
`β(x) = x (3 - 2 x) / (3 (2 - x))` for one unit is an equilibrium of the discriminatory auction. All
bid vectors are allowed as deviations. -/
theorem singleUnit_isBNE :
    ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue).IsBNE
      fun _ => singleStrategy := by
  intro i r a
  have := isProbabilityMeasure_unitLaw
  set v := clip r with hv
  have hvm : v ∈ Set.Icc (0 : ℝ) 1 := clip_mem r
  -- expected payoffs as integrals over the values of the rivals
  set b : BidVec 2 → (Fin 3 → ℝ) → Fin 3 → BidVec 2 := fun a x =>
    Function.update (playAt (fun _ => singleStrategy) x) i a with hb
  have hbm : ∀ a, Measurable fun x => fun j => (b a x j).1 := fun a => by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [hb, Function.update_self]
      exact measurable_const
    · simp only [hb, Function.update_of_ne hj]
      exact measurable_subtype_coe.comp
        (measurable_singleStrategy.comp (measurable_pi_apply j))
  have hpm : ∀ a, Measurable fun x => (discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
      (totalValue (singleValue r).1) := fun a =>
    discriminatory_isMeasurable.payoff i (hbm a) fun n => measurable_const
  have hint : ∀ a, IncompleteGame.interim
      ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue)
        (fun _ => singleStrategy) i r a =
      ∫ x, (discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
        (totalValue (singleValue r).1) ∂(Measure.pi fun _ : Fin 3 => unitLaw) := fun a => by
    have h1 : Measurable fun x : Fin 3 → ℝ =>
        ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue).payoff i
          (Function.update (playAt (fun _ => singleStrategy) x) i a) x :=
      discriminatory_isMeasurable.payoff i (hbm a) fun n => (measurable_totalValue n).comp
        (measurable_subtype_coe.comp (measurable_singleValue.comp (measurable_pi_apply i)))
    have h2 := IncompleteGame.interim_indep (fun _ : Fin 3 => unitLaw)
      ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue).payoff
        (fun _ => singleStrategy) i r a h1
    refine h2.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    change (discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
      (totalValue (singleValue (Function.update x i r i)).1) = _
    rw [Function.update_self]
  have hbi : ∀ a x, b a x i = a := fun a x => Function.update_self _ _ _
  have hbj : ∀ a x j, j ≠ i → b a x j = singleStrategy (x j) := fun a x j hj =>
    Function.update_of_ne hj _ _
  have hmono : ∀ {y s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → (singleBid (clip y) ≤ singleBid s ↔
      clip y ≤ s) := fun hs => singleBid_strictMono.le_iff_le (clip_mem _) hs
  have hms : ∀ s : ℝ, MeasurableSet {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s} := fun s => by
    have : {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s} =
        ⋃ j, ⋃ (_ : j ≠ i), {x | clip (x j) ≤ s} := by ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_le (measurable_clip.comp (measurable_pi_apply j)) measurable_const
  have hms' : ∀ s : ℝ, MeasurableSet {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < s} := fun s => by
    have : {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < s} =
        ⋃ j, ⋃ (_ : j ≠ i), {x | clip (x j) < s} := by ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt (measurable_clip.comp (measurable_pi_apply j)) measurable_const
  -- the type `s` that is imitated
  obtain ⟨s, hs, hsa, hsw⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, singleBid s ≤ a.1 0 ∧
      ∀ y, singleBid (clip y) ≤ a.1 0 → clip y ≤ s := by
    rcases le_total (a.1 0) (singleBid 1) with h | h
    · have h0 : singleBid 0 = 0 := by simp [singleBid]
      obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc zero_le_one singleBid_continuousOn
        ⟨h0.trans_le (a.2.2 0), h⟩
      exact ⟨s, hs, hsa.le, fun y hy => (hmono hs).1 (hsa ▸ hy)⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h, fun y _ => (clip_mem y).2⟩
  rw [hint, hint]
  have hup : ∀ x, (discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
      (totalValue (singleValue r).1) ≤ Set.indicator {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s}
        (fun _ => max (v - singleBid s) 0) x := fun x => by
    refine (disc_payoff_le (b := b a x) (i := i) hvm.1).trans ?_
    rw [hbi]
    split_ifs with h
    · obtain ⟨j, hj, hle⟩ := h
      rw [hbj a x j hj] at hle
      have h1 : x ∈ {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s} := ⟨j, hj, hsw _ hle⟩
      rw [Set.indicator_of_mem h1]
      exact max_le_max (by linarith) le_rfl
    · exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hlow : ∀ x, Set.indicator {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < v}
      (fun _ => v - singleBid v) x ≤ (discriminatory (Fin 3) 2).payoff
        (fun j => (b (singleStrategy r) x j).1) i (totalValue (singleValue r).1) := fun x => by
    refine le_trans ?_ (disc_payoff_ge (b := b (singleStrategy r) x) (i := i)
      hvm.1 (fun j => ?_) ?_)
    · rw [hbi]
      by_cases h : x ∈ {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < v}
      · rw [Set.indicator_of_mem h]
        obtain ⟨j, hj, hlt⟩ := h
        have h1 : ∃ j, j ≠ i ∧ (b (singleStrategy r) x j).1 0 < (singleStrategy r).1 0 :=
          ⟨j, hj, by rw [hbj _ x j hj]; exact singleBid_strictMono (clip_mem _) hvm hlt⟩
        simp only [h1, ↓reduceIte]
        exact le_rfl
      · rw [Set.indicator_of_notMem h]
        split_ifs
        · exact sub_nonneg.2 (singleBid_le hvm)
        · exact le_rfl
    · by_cases hj : j = i
      · rw [hj, hbi]; rfl
      · rw [hbj _ x j hj]; rfl
    · rw [hbi]; exact singleBid_le hvm
  have hbound : ∀ a x, |(discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
      (totalValue (singleValue r).1)| ≤ 1 + (a.1 0 + a.1 1) := fun a x => by
    refine abs_tieAverage_le fun T _ => ?_
    change |totalValue (pairBid v 0 hvm.1 le_rfl).1 _ - totalValue (b a x i).1 _| ≤ _
    rw [totalValue_single hvm.1, hbi, totalValue, Fin.sum_univ_two, abs_le]
    have h0 := a.2.2 0
    have h1 := a.2.2 1
    have h2 := hvm.1
    have h3 := hvm.2
    constructor <;> split_ifs <;> linarith
  have hpi : ∀ a, Integrable (fun x => (discriminatory (Fin 3) 2).payoff (fun j => (b a x j).1) i
      (totalValue (singleValue r).1)) (Measure.pi fun _ : Fin 3 => unitLaw) := fun a =>
    Integrable.of_bound (hpm a).aestronglyMeasurable _ (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hbound a x)
  calc _ ≤ ∫ x, Set.indicator {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) ≤ s}
        (fun _ => max (v - singleBid s) 0) x ∂(Measure.pi fun _ : Fin 3 => unitLaw) :=
      integral_mono (hpi a) ((integrable_const _).indicator (hms s)) hup
    _ = max (v - singleBid s) 0 * (2 * s - s ^ 2) := by
      rw [integral_indicator_const _ (hms s), (prob_rival i hs).1, smul_eq_mul, mul_comm]
    _ ≤ (v - singleBid v) * (2 * v - v ^ 2) := single_optimal hvm hs
    _ = ∫ x, Set.indicator {x : Fin 3 → ℝ | ∃ j, j ≠ i ∧ clip (x j) < v}
        (fun _ => v - singleBid v) x ∂(Measure.pi fun _ : Fin 3 => unitLaw) := by
      rw [integral_indicator_const _ (hms' v), (prob_rival i hvm).2, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono ((integrable_const _).indicator (hms' v)) (hpi _) hlow

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The information in a multiunit Dutch auction matters even with private values

Krishna, *Auction Theory*, p. 180: the multiunit Dutch and the discriminatory auction are weakly
equivalent, since "with private values the information acquired from the fact that one bidder is
willing to buy at some price, while available, is irrelevant"; and pp. 186-187: with private values
"any equilibrium in the discriminatory auction is equivalent to an equilibrium in the multiunit
Dutch auction".

Both are false. `claim_13_dutch_printed_false`: for the equilibrium of `DutchEquilibrium` (two
units, three bidders with single-unit demand, independent uniform values) no equilibrium of the
multiunit Dutch auction has almost surely the same outcomes, whatever strategies are
used that react to the history.

The reason: the price of the first unit reveals the value `w` of its buyer, and so that the only
remaining rival has a value below `w`. The expected payment on which the bid `β(x)` is based is
then no longer the right one. A bidder with the value `t` who claims the last unit at a slightly
higher price `β(t')` than `β(t)` ends the auction by this, so that nobody can react to it; and he
wins against rivals with values in `(t, t')`. For `t` slightly above `1 / 2` and `t' = 3 / 4` this
is profitable.

* `first_sale`: the course of a Dutch auction with the outcome of the discriminatory auction.
* `last_unit_sale`, `payoff_deviation_low`, `payoff_deviation_high`: the effect of claiming the last
  unit at the price `q`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- An event is determined by the planned prices. -/
theorem clockStep_congr {P Q : UnitClock (Fin 3) 2 → Fin 3 × Fin 2 → ℝ} {s : UnitClock (Fin 3) 2}
    (h : closingPlan P s = closingPlan Q s) : clockStep P s = clockStep Q s := by
  have h1 : nextPrice P s = nextPrice Q s := by unfold nextPrice; rw [h]
  unfold clockStep
  rw [h, h1]

/-! ### The history after the first sale -/

/-- The public history, in terms of prices, after bidder `a` has bought the first unit at the
price `p`. -/
def saleState (a : Fin 3) (p : ℝ) : UnitClock (Fin 3) 2 :=
  ⟨fun c => if c = (a, 0) then some p else none, p⟩

theorem mirror_exit_eq_none {s : UnitClock (Fin 3) 2} {c : Fin 3 × Fin 2} :
    s.mirror.exit c = none ↔ c ∈ openClaims s := by
  rw [mem_openClaims]
  simp [UnitClock.mirror]

theorem mem_openClaims_of_mirror {s : UnitClock (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : s.mirror = saleState a p) (c : Fin 3 × Fin 2) : c ∈ openClaims s ↔ c ≠ (a, 0) := by
  rw [← mirror_exit_eq_none, h, saleState]
  by_cases hc : c = (a, 0) <;> simp [hc]

theorem price_of_mirror {s : UnitClock (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : s.mirror = saleState a p) : s.price = -p := by
  have h1 := congrArg UnitClock.price h
  change -s.price = p at h1
  linarith

/-- After an event all claims closed by it have the price of the event. -/
theorem exit_descending {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {t : ℕ}
    {c : Fin 3 × Fin 2} (h1 : c ∈ openClaims (descendingPath top σ t))
    (h2 : c ∉ openClaims (descendingPath top σ (t + 1))) :
    (descendingPath top σ (t + 1)).exit c = some (descendingPath top σ (t + 1)).price :=
  exit_step_of_closed _ h1 h2

theorem card_claims : Fintype.card (Fin 3 × Fin 2) = 6 := by decide

/-- The number of closed claims. -/
theorem card_open_add (s : UnitClock (Fin 3) 2) :
    (openClaims s).card + (openClaims s)ᶜ.card = 6 := by
  rw [Finset.card_add_card_compl, card_claims]

/-- **The course of the auction.** Suppose that in every possible outcome bidders `a` and `b` get
one unit each and pay `pa` and `pb`, where `pb < pa`. Then `a` buys the first unit at the price
`pa`. After that no open claim is planned at a price above `pb`, some claim is planned at `pb`, and
all claims planned at `pb` belong to `b`. -/
theorem first_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a b : Fin 3} (hab : a ≠ b)
    {pa pb : ℝ} (hp : pb < pa)
    (h : ∀ S ∈ dutchSales top σ, units S a = 1 ∧ units S b = 1 ∧ dutchPay top σ S a = pa ∧
      dutchPay top σ S b = pb) :
    descendingEnd top σ = 2 ∧ (descendingPath top σ 1).mirror = saleState a pa ∧
      (∀ d ∈ openClaims (descendingPath top σ 1),
        -pb ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) ∧
      (∃ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -pb) ∧
      ∀ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -pb → d.1 = b := by
  have hall : ∀ c, c ∈ openClaims (descendingPath top σ 0) := fun c => by
    change c ∈ openClaims (clockStart (Fin 3) 2 (-top))
    rw [openClaims_start]; exact Finset.mem_univ c
  have hE0 : 0 < descendingEnd top σ := zero_lt_descendingEnd two_pos top σ
  obtain ⟨S, hS⟩ := dutchSales_nonempty two_pos top σ
  obtain ⟨hSc, hS1, hS2⟩ := mem_dutchSales.1 hS
  obtain ⟨hua, hub, hpa, hpb⟩ := h S hS
  -- the claims of `a` and `b` in `S`
  have hown : ∀ S : Finset (Fin 3 × Fin 2), ∀ j, units S j = 1 →
      ∃ k, S.filter (fun c => c.1 = j) = {(j, k)} := by
    intro S j hj
    obtain ⟨⟨l, k⟩, hk⟩ := Finset.card_eq_one.1 hj
    have h1 : (l, k) ∈ S.filter fun c => c.1 = j := by rw [hk]; exact Finset.mem_singleton_self _
    obtain rfl : l = j := (Finset.mem_filter.1 h1).2
    exact ⟨k, hk⟩
  obtain ⟨ka, hka⟩ := hown S a hua
  obtain ⟨kb, hkb⟩ := hown S b hub
  have haS : (a, ka) ∈ S := by
    have h1 := Finset.mem_singleton_self (a, ka)
    rw [← hka] at h1
    exact (Finset.mem_filter.1 h1).1
  have hbS : (b, kb) ∈ S := by
    have h1 := Finset.mem_singleton_self (b, kb)
    rw [← hkb] at h1
    exact (Finset.mem_filter.1 h1).1
  have hSeq : S = {(a, ka), (b, kb)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact haS
      · rw [Finset.mem_singleton.1 hc]; exact hbS
    · rw [hSc, Finset.card_pair]
      exact fun h' => hab (Prod.ext_iff.1 h').1
  have hpa' : purchasePrice top σ (a, ka) = pa := by
    rw [← hpa, dutchPay, hka, Finset.sum_singleton]
  have hpb' : purchasePrice top σ (b, kb) = pb := by
    rw [← hpb, dutchPay, hkb, Finset.sum_singleton]
  have hend_spec : (openClaims (descendingPath top σ (descendingEnd top σ))).card ≤ 4 :=
    stopRound_spec (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) _
  -- there is more than one event
  have hE1 : descendingEnd top σ ≠ 1 := by
    intro hE
    have key : ∀ c ∈ S, purchasePrice top σ c = -(descendingPath top σ 1).price := fun c hc => by
      have h1 := hS2 c hc
      rw [hE] at h1
      rw [purchasePrice, hE, exit_descending (hall c) h1, Option.getD_some]
    rw [key _ haS] at hpa'
    rw [key _ hbS] at hpb'
    linarith
  -- so exactly one claim is closed by the first event
  have hc1 : 4 < (openClaims (descendingPath top σ 1)).card :=
    lt_card_of_lt_stopRound (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (m := 4)
      (by change 1 < descendingEnd top σ; omega)
  have hc1' : (openClaims (descendingPath top σ 1)).card < 6 := by
    have h1 := card_openClaims_step_lt (descendingPlan σ)
      (s := clockStart (Fin 3) 2 (-top)) ⟨(0, 0), hall _⟩
    rw [openClaims_start, Finset.card_univ, card_claims] at h1
    exact h1
  have hcc1 := card_open_add (descendingPath top σ 1)
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1
    (show (openClaims (descendingPath top σ 1))ᶜ.card = 1 by omega)
  have hopen1 : ∀ c, c ∈ openClaims (descendingPath top σ 1) ↔ c ≠ m := fun c => by
    rw [← not_iff_not, not_not, ← Finset.mem_compl, hm, Finset.mem_singleton]
  have hne2 : (openClaims (descendingPath top σ 1)).Nonempty := Finset.card_pos.1 (by omega)
  have hE : descendingEnd top σ = 2 := by
    refine stopRound_eq (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (t := 1) hc1 ?_
    have h1 := card_openClaims_step_lt (descendingPlan σ) hne2
    change (openClaims (clockStep (descendingPlan σ) (descendingPath top σ 1))).card ≤ 4
    omega
  -- the first claim is that for a first unit
  have hm2 : m.2 = 0 := by
    by_contra h1
    have h2 : m = (m.1, 1) := Prod.ext rfl (Fin.eq_one_of_ne_zero _ h1)
    have h3 : m ∉ openClaims (descendingPath top σ 1) := fun h => (hopen1 m).1 h rfl
    have h4 : (m.1, 0) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h5 => h1 (Prod.ext_iff.1 h5).2.symm
    have h5 := (mem_openClaims_step (descendingPlan σ)
      (s := clockStart (Fin 3) 2 (-top))).1 h4
    have h6 : closingPlan (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) m =
        nextPrice (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) := by
      by_contra h7
      exact h3 ((mem_openClaims_step (descendingPlan σ)).2 ⟨hall m, h7⟩)
    have h7 := nextPrice_le (descendingPlan σ) h5.1
    refine h5.2 (le_antisymm ?_ h7)
    rw [← h6, h2]
    exact max_le_max le_rfl (neg_le_neg ((σ m.1 _).2.1 (Fin.zero_le 1)))
  have hmS : ∀ S ∈ dutchSales top σ, m ∈ S := fun S hS => by
    refine (mem_dutchSales.1 hS).2.1 m ?_
    rw [hE]
    exact fun h => (hopen1 m).1 h rfl
  have hm0 : m ∉ openClaims (descendingPath top σ 1) := fun h => (hopen1 m).1 h rfl
  have hexm : (descendingPath top σ 1).exit m = some (descendingPath top σ 1).price :=
    exit_descending (hall m) hm0
  -- prices
  have hppm : purchasePrice top σ m = -(descendingPath top σ 1).price := by
    have h1 : (descendingPath top σ 2).exit m = (descendingPath top σ 1).exit m :=
      exit_step_of_notMem (descendingPlan σ) hm0
    rw [purchasePrice, hE, h1, hexm, Option.getD_some]
  have hppd : ∀ d ∈ openClaims (descendingPath top σ 1),
      d ∉ openClaims (descendingPath top σ 2) →
        purchasePrice top σ d = -(descendingPath top σ 2).price := fun d h1 h2 => by
    rw [purchasePrice, hE, exit_descending h1 h2, Option.getD_some]
  have hprice : (descendingPath top σ 1).price ≤ (descendingPath top σ 2).price :=
    price_le_nextPrice (descendingPlan σ) (descendingPath top σ 1)
  -- the first unit is bought by `a`
  have hma : m = (a, ka) := by
    have h1 := hmS S hS
    rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at h1
    refine h1.resolve_right fun h2 => ?_
    have h3 : (a, ka) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h4 => hab (Prod.ext_iff.1 (h4.trans h2)).1
    have h4 := hS2 _ haS
    rw [hE] at h4
    rw [hppd _ h3 h4] at hpa'
    rw [← h2, hppm] at hpb'
    linarith
  have hka0 : ka = 0 := by rw [hma] at hm2; exact hm2
  subst hka0
  have hpr1 : (descendingPath top σ 1).price = -pa := by
    rw [hma] at hppm
    linarith
  have hpr2 : (descendingPath top σ 2).price = -pb := by
    have h3 : (b, kb) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h4 => hab (Prod.ext_iff.1 (h4.trans hma)).1.symm
    have h4 := hS2 _ hbS
    rw [hE] at h4
    rw [hppd _ h3 h4] at hpb'
    linarith
  have hpr2' : nextPrice (descendingPlan σ) (descendingPath top σ 1) = -pb := hpr2
  refine ⟨hE, ?_, fun d hd => ?_, ?_, fun d hd hdq => ?_⟩
  · have h1 : (descendingPath top σ 1).mirror.exit = (saleState a pa).exit := by
      funext c
      by_cases hc : c = (a, 0)
      · subst hc
        change ((descendingPath top σ 1).exit (a, 0)).map (fun z => -z) = _
        rw [← hma, hexm, hpr1, hma]
        simp [saleState]
      · have h2 := mirror_exit_eq_none.2 ((hopen1 c).2 (hma ▸ hc))
        rw [h2]
        simp [saleState, hc]
    have h2 : (descendingPath top σ 1).mirror.price = pa := by
      change -(descendingPath top σ 1).price = pa
      rw [hpr1, neg_neg]
    calc (descendingPath top σ 1).mirror = ⟨(descendingPath top σ 1).mirror.exit,
          (descendingPath top σ 1).mirror.price⟩ := rfl
      _ = saleState a pa := by rw [h1, h2]; rfl
  · rw [← hpr2']
    exact nextPrice_le (descendingPlan σ) hd
  · obtain ⟨d, hd, hdq⟩ := exists_nextPrice (descendingPlan σ) hne2
    exact ⟨d, hd, hdq.symm.trans hpr2'⟩
  · -- `m` and `d` are a possible outcome
    have hd2 : d ∉ openClaims (descendingPath top σ 2) := fun h1 =>
      ((mem_openClaims_step (descendingPlan σ)).1 h1).2 (hdq.trans hpr2'.symm)
    have hdm : m ≠ d := fun h1 => (hopen1 d).1 hd h1.symm
    have h1 : ({m, d} : Finset (Fin 3 × Fin 2)) ∈ dutchSales top σ := by
      refine mem_dutchSales.2 ⟨Finset.card_pair hdm, fun c hc => ?_, fun c hc => ?_⟩
      · rw [hE] at hc
        change c ∉ openClaims (descendingPath top σ 1) at hc
        rw [hopen1, not_not] at hc
        rw [hc]
        exact Finset.mem_insert_self _ _
      · rw [hE]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact fun h => hm0 (openClaims_step_subset (descendingPlan σ) _ h)
        · rw [Finset.mem_singleton.1 hc]; exact hd2
    obtain ⟨k, hk⟩ := hown _ b (h _ h1).2.1
    have h2 := Finset.mem_singleton_self (b, k)
    rw [← hk] at h2
    replace h2 := (Finset.mem_filter.1 h2).1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | h2
    · exact absurd (Prod.ext_iff.1 (h2.trans hma)).1 hab.symm
    · rw [← h2]

/-! ### Claiming the last unit -/

/-- If two profiles lead to the same plans at all states that are reached under the first one, they
lead to the same payoffs. -/
theorem dutchPayoff_congr {top : ℝ} {σ σ' : Fin 3 → ClockStrategy (Fin 3) 2}
    (h : ∀ t < descendingEnd top σ,
      descendingPlan σ' (descendingPath top σ t) = descendingPlan σ (descendingPath top σ t))
    (i : Fin 3) (v : ℕ → ℝ) : dutchPayoff top σ' i v = dutchPayoff top σ i v := by
  have h1 : ∀ t ≤ descendingEnd top σ, descendingPath top σ' t = descendingPath top σ t := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have h2 := ih (Nat.le_of_succ_le ht)
      have h3 := h t ht
      change clockStep (descendingPlan σ') (descendingPath top σ' t) =
        clockStep (descendingPlan σ) (descendingPath top σ t)
      rw [h2]
      have h4 : closingPlan (descendingPlan σ') (descendingPath top σ t) =
          closingPlan (descendingPlan σ) (descendingPath top σ t) := by
        funext c
        rw [closingPlan, h3, closingPlan]
      exact clockStep_congr h4
  have hE0 : 0 < descendingEnd top σ := zero_lt_descendingEnd two_pos top σ
  have hend : descendingEnd top σ' = descendingEnd top σ := by
    obtain ⟨t, ht⟩ : ∃ t, descendingEnd top σ = t + 1 := ⟨descendingEnd top σ - 1, by omega⟩
    rw [ht]
    refine stopRound_eq (descendingPlan σ') (clockStart (Fin 3) 2 (-top)) ?_ ?_
    · change _ < (openClaims (descendingPath top σ' t)).card
      rw [h1 t (by omega)]
      exact lt_card_of_lt_stopRound (descendingPlan σ) (clockStart (Fin 3) 2 (-top))
        (by change t < descendingEnd top σ; omega)
    · change (openClaims (descendingPath top σ' (t + 1))).card ≤ _
      rw [← ht, h1 _ le_rfl]
      exact stopRound_spec (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) _
  have hsales : dutchSales top σ' = dutchSales top σ := by
    ext S
    rw [mem_dutchSales, mem_dutchSales, hend, h1 _ le_rfl, h1 _ (Nat.sub_le _ _)]
  have hpay : ∀ S, dutchPay top σ' S i = dutchPay top σ S i := fun S => by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [purchasePrice, purchasePrice, hend, h1 _ le_rfl]
  rw [dutchPayoff, dutchPayoff, hsales]
  simp only [hpay]

/-- The second event of an auction in which `a` has bought the first unit: it is the last one. -/
theorem second_event {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : (descendingPath top σ 1).mirror = saleState a p) :
    descendingEnd top σ = 2 ∧ ∀ S ∈ dutchSales top σ, S.card = 2 ∧ (a, 0) ∈ S ∧
      ∀ c ∈ S, c ≠ (a, 0) → closingPlan (descendingPlan σ) (descendingPath top σ 1) c =
        nextPrice (descendingPlan σ) (descendingPath top σ 1) := by
  have hopen := mem_openClaims_of_mirror h
  have hcard : (openClaims (descendingPath top σ 1)).card = 5 := by
    have h1 : openClaims (descendingPath top σ 1) = Finset.univ.erase (a, 0) := by
      ext c; rw [hopen]; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_claims]
  have hE : descendingEnd top σ = 2 := by
    refine stopRound_eq (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (t := 1) ?_ ?_
    · change 4 < (openClaims (descendingPath top σ 1)).card
      omega
    · have h1 := card_openClaims_step_lt (descendingPlan σ)
        (Finset.card_pos.1 (by omega : 0 < (openClaims (descendingPath top σ 1)).card))
      change (openClaims (clockStep (descendingPlan σ) (descendingPath top σ 1))).card ≤ 4
      omega
  refine ⟨hE, fun S hS => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_dutchSales.1 hS
  rw [hE] at h2 h3
  refine ⟨h1, h2 _ fun h4 => (hopen _).1 h4 rfl, fun c hc hca => ?_⟩
  by_contra h4
  exact h3 c hc ((mem_openClaims_step (descendingPlan σ)).2 ⟨(hopen c).2 hca, h4⟩)

/-- Bidder `0` claims the last unit at the price `q`, before all others do so: he gets it. -/
theorem last_unit_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} (ha : a ≠ 0)
    {p q : ℝ}
    (h : (descendingPath top σ 1).mirror = saleState a p)
    (h0 : closingPlan (descendingPlan σ) (descendingPath top σ 1) (0, 0) = -q)
    (h1 : ∀ d ∈ openClaims (descendingPath top σ 1), d ≠ (0, 0) →
      -q < closingPlan (descendingPlan σ) (descendingPath top σ 1) d) (v : ℕ → ℝ) :
    dutchPayoff top σ 0 v = v 1 - q := by
  have hopen := mem_openClaims_of_mirror h
  obtain ⟨hE, hS⟩ := second_event h
  have h00 : (0, 0) ∈ openClaims (descendingPath top σ 1) :=
    (hopen _).2 fun h2 => ha (Prod.ext_iff.1 h2).1.symm
  have hnext : nextPrice (descendingPlan σ) (descendingPath top σ 1) = -q :=
    nextPrice_eq _ h00 h0 fun d hd => by
      by_cases hd0 : d = (0, 0)
      · rw [hd0, h0]
      · exact (h1 d hd hd0).le
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hSm => ?_
  obtain ⟨hc, haS, hrest⟩ := hS S hSm
  have hSeq : S = {(a, 0), (0, 0)} := by
    refine Finset.eq_of_subset_of_card_le (fun c hcS => ?_) ?_
    · by_cases hca : c = (a, 0)
      · rw [hca]; exact Finset.mem_insert_self _ _
      · by_cases hc0 : c = (0, 0)
        · rw [hc0]; simp
        · exact absurd ((hrest c hcS hca).trans hnext) (h1 c ((hopen c).2 hca) hc0).ne'
    · rw [hc]; exact Finset.card_le_two
  have hf : S.filter (fun c => c.1 = 0) = {(0, 0)} := by
    rw [hSeq]
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h2⟩
      · exact absurd h2 ha
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, rfl⟩
  have hu : units S 0 = 1 := by
    rw [units, hf, Finset.card_singleton]
  have hcl : (0, 0) ∉ openClaims (descendingPath top σ 2) := fun h2 =>
    ((mem_openClaims_step (descendingPlan σ)).1 h2).2 (h0.trans hnext.symm)
  have hpp : purchasePrice top σ (0, 0) = q := by
    have h2 : (descendingPath top σ 2).price = -q := hnext
    rw [purchasePrice, hE, exit_descending h00 hcl, h2, Option.getD_some, neg_neg]
  rw [hu, dutchPay, hf, Finset.sum_singleton, hpp]

/-- If another bidder claims the last unit at a higher price than bidder `0`, bidder `0` gets
nothing. -/
theorem last_unit_too_late {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} (ha : a ≠ 0)
    {p : ℝ} (h : (descendingPath top σ 1).mirror = saleState a p) {d : Fin 3 × Fin 2}
    (hd : d ∈ openClaims (descendingPath top σ 1))
    (h1 : ∀ k, closingPlan (descendingPlan σ) (descendingPath top σ 1) d <
      closingPlan (descendingPlan σ) (descendingPath top σ 1) (0, k)) {v : ℕ → ℝ} (hv : v 0 = 0) :
    dutchPayoff top σ 0 v = 0 := by
  obtain ⟨-, hS⟩ := second_event h
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hSm => ?_
  obtain ⟨-, -, hrest⟩ := hS S hSm
  have hf : S.filter (fun c => c.1 = 0) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun c hc h2 => ?_
    have h3 := hrest c hc fun h4 => ha ((Prod.ext_iff.1 h4).1.symm.trans h2)
    have h4 := nextPrice_le (descendingPlan σ) hd
    have h5 : c = (0, c.2) := Prod.ext h2 rfl
    rw [← h3, h5] at h4
    exact absurd h4 (not_le.2 (h1 c.2))
  have hu : units S 0 = 0 := by rw [units, hf, Finset.card_empty]
  rw [hu, dutchPay, hf, Finset.sum_empty, hv, sub_zero]

/-! ### Outcomes -/

/-- The Dutch auction with the strategies `σ` has **the same outcome** as the discriminatory auction
with the bids `b`: in every possible outcome of the former every bidder gets the same number of
units and makes the same payment as in a possible outcome of the latter. -/
def SameDutchOutcome (top : ℝ) (σ : Fin 3 → ClockStrategy (Fin 3) 2) (b : Fin 3 → BidVec 2) :
    Prop :=
  ∀ S ∈ dutchSales top σ, ∃ T, IsWinning (fun j => (b j).1) T ∧ ∀ i, units S i = units T i ∧
    dutchPay top σ S i = (discriminatory (Fin 3) 2).pay (fun j => (b j).1) i (units T i)

/-- In the discriminatory auction with the strategy `β` the two bidders with the highest values get
one unit each and pay their bids. -/
theorem single_outcome {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) {a b c : Fin 3}
    (habc : ∀ j, j = a ∨ j = b ∨ j = c) (hab : x b < x a) (hbc : x c < x b)
    {T : Finset (Fin 3 × Fin 2)} (hT : IsWinning (fun j => (singleStrategy (x j)).1) T) :
    units T a = 1 ∧ units T b = 1 ∧ units T c = 0 := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have hbid0 : ∀ j, (singleStrategy (x j)).1 0 = singleBid (x j) := fun j => by
    change singleBid (clip (x j)) = _
    rw [clip_of_mem (hIcc j)]
  have hbid1 : ∀ j, (singleStrategy (x j)).1 1 = 0 := fun j => rfl
  have hlt : ∀ i j, x i < x j → singleBid (x i) < singleBid (x j) := fun i j h =>
    singleBid_strictMono (hIcc i) (hIcc j) h
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hbpos := singleBid_pos (hx b)
  -- the claims with a bid of at least `β(x_b)`
  have hge : ∀ d : Fin 3 × Fin 2, singleBid (x b) ≤ (singleStrategy (x d.1)).1 d.2 ↔
      d = (a, 0) ∨ d = (b, 0) := by
    rintro ⟨j, k⟩
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · rw [hbid0]
      simp only [Prod.mk.injEq, and_true]
      constructor
      · intro h
        rcases habc j with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h (not_le.2 (hlt _ _ hbc))
      · rintro (rfl | rfl)
        · exact (hlt _ _ hab).le
        · exact le_rfl
    · rw [hbid1]
      simp only [Prod.mk.injEq, one_ne_zero, and_false, or_self, iff_false, not_le]
      exact hbpos
  have hset : (Finset.univ.filter fun d : Fin 3 × Fin 2 =>
      singleBid (x b) ≤ (singleStrategy (x d.1)).1 d.2) = {(a, 0), (b, 0)} := by
    ext d
    rw [Finset.mem_filter, hge]
    simp
  have hpair : ((a, 0) : Fin 3 × Fin 2) ≠ (b, 0) := fun h => hne (Prod.ext_iff.1 h).1
  have h1 := (isWinning_iff_of_threshold (b := fun j => (singleStrategy (x j)).1)
    (q := singleBid (x b)) (by
      refine (Finset.card_le_card (t := {(a, 0), (b, 0)}) fun d hd => ?_).trans Finset.card_le_two
      rw [← hset]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ d, (Finset.mem_filter.1 hd).2.le⟩)
    (by rw [hset, Finset.card_pair hpair]) T).1 hT
  have hTeq : T = {(a, 0), (b, 0)} := by
    refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [h1.1]; exact Finset.card_le_two)
    rw [← hset]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ d, h1.2.2 d hd⟩
  have hca : a ≠ c := fun h => by
    rw [h] at hab; exact lt_asymm hab hbc
  have hcb : b ≠ c := fun h => by rw [h] at hbc; exact lt_irrefl _ hbc
  rw [hTeq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [units, Finset.filter_insert, Finset.filter_singleton, hne, hne.symm, hca, hcb]

/-- The course of a Dutch auction with the same outcome as the discriminatory auction, when the
values are `x_c < x_b < x_a`. -/
theorem same_first_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {x : Fin 3 → ℝ}
    (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) {a b c : Fin 3} (habc : ∀ j, j = a ∨ j = b ∨ j = c)
    (hab : x b < x a) (hbc : x c < x b)
    (h : SameDutchOutcome top σ fun j => singleStrategy (x j)) :
    descendingEnd top σ = 2 ∧
      (descendingPath top σ 1).mirror = saleState a (singleBid (x a)) ∧
      (∀ d ∈ openClaims (descendingPath top σ 1),
        -singleBid (x b) ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) ∧
      (∃ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -singleBid (x b)) ∧
      ∀ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -singleBid (x b) →
          d.1 = b := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hpay : ∀ j, totalValue (singleStrategy (x j)).1 1 = singleBid (x j) := fun j => by
    rw [singleStrategy, totalValue_single, clip_of_mem (hIcc j)]
    rfl
  refine first_sale hne (singleBid_strictMono (hIcc b) (hIcc a) hab) fun S hS => ?_
  obtain ⟨T, hT, hST⟩ := h S hS
  obtain ⟨ha, hb, -⟩ := single_outcome hx habc hab hbc hT
  refine ⟨(hST a).1.trans ha, (hST b).1.trans hb, ?_, ?_⟩
  · rw [(hST a).2, ha]; exact hpay a
  · rw [(hST b).2, hb]; exact hpay b

/-- The profit of bidder `0` with the value `t` if the outcome is that of the discriminatory
auction: it is `t - β(t)` if one of his rivals has a lower value, and `0` otherwise. -/
theorem same_payoff {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {x : Fin 3 → ℝ}
    (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i j, i ≠ j → x i ≠ x j)
    (h : SameDutchOutcome top σ fun j => singleStrategy (x j)) :
    dutchPayoff top σ 0 (totalValue (singleValue (x 0)).1) =
      if x 1 < x 0 ∨ x 2 < x 0 then x 0 - singleBid (x 0) else 0 := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hS => ?_
  obtain ⟨T, hT, hST⟩ := h S hS
  have hu : units T 0 = if x 1 < x 0 ∨ x 2 < x 0 then 1 else 0 := by
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h12 := hne 1 2 (by decide)
    rcases lt_or_gt_of_ne h01 with h1 | h1 <;> rcases lt_or_gt_of_ne h02 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h12 with h3 | h3
    · rw [(single_outcome hx (a := 2) (b := 1) (c := 0) (by decide) h3 h1 hT).2.2]
      simp [not_lt.2 h1.le, not_lt.2 h2.le]
    · rw [(single_outcome hx (a := 1) (b := 2) (c := 0) (by decide) h3 h2 hT).2.2]
      simp [not_lt.2 h1.le, not_lt.2 h2.le]
    · linarith
    · rw [(single_outcome hx (a := 1) (b := 0) (c := 2) (by decide) h1 h2 hT).2.1]
      simp [h2]
    · rw [(single_outcome hx (a := 2) (b := 0) (c := 1) (by decide) h2 h1 hT).2.1]
      simp [h1]
    · linarith
    · rw [(single_outcome hx (a := 0) (b := 2) (c := 1) (by decide) h2 h3 hT).1]
      simp [h1]
    · rw [(single_outcome hx (a := 0) (b := 1) (c := 2) (by decide) h1 h3 hT).1]
      simp [h1]
  rw [(hST 0).2, (hST 0).1]
  change totalValue (singleValue (x 0)).1 _ - totalValue (singleStrategy (x 0)).1 _ = _
  rw [singleValue, singleStrategy, totalValue_single, totalValue_single, hu, clip_of_mem (hIcc 0)]
  split_ifs <;> simp_all

/-! ### The deviation -/

open Classical in
/-- The deviation: after a rival has bought the first unit at a price above `q`, claim one unit at
the price `q`; otherwise follow the strategy `s`. -/
noncomputable def claimAt (q : ℝ) (hq : 0 ≤ q) (s : ClockStrategy (Fin 3) 2) :
    ClockStrategy (Fin 3) 2 := fun z =>
  if ∃ a p, a ≠ 0 ∧ q < p ∧ z = saleState a p then pairBid q 0 hq le_rfl else s z

theorem saleState_injective {a a' : Fin 3} {p p' : ℝ} (h : saleState a p = saleState a' p') :
    a = a' ∧ p = p' := by
  refine ⟨?_, congrArg UnitClock.price h⟩
  have h1 := congrFun (congrArg UnitClock.exit h) (a, 0)
  by_contra h2
  simp [saleState, h2] at h1

variable {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {q : ℝ} (hq : 0 ≤ q)

/-- The deviation does not change the plans in states in which the condition is not satisfied. -/
theorem claimAt_plan_eq {s : UnitClock (Fin 3) 2}
    (h : ¬ ∃ a p, a ≠ 0 ∧ q < p ∧ s.mirror = saleState a p) :
    descendingPlan (Function.update σ 0 (claimAt q hq (σ 0))) s = descendingPlan σ s := by
  funext c
  unfold descendingPlan
  by_cases hc : c.1 = 0
  · rw [hc, Function.update_self, claimAt]
    simp only [h, ↓reduceIte]
  · rw [Function.update_of_ne hc]

theorem start_not_sale : ¬ ∃ a p, a ≠ 0 ∧ q < p ∧
    (clockStart (Fin 3) 2 (-top)).mirror = saleState a p := by
  rintro ⟨a, p, -, -, h⟩
  have h1 := congrFun (congrArg UnitClock.exit h) (a, 0)
  simp [saleState, clockStart, UnitClock.mirror] at h1

/-- The first event is not affected by the deviation. -/
theorem claimAt_first :
    descendingPath top (Function.update σ 0 (claimAt q hq (σ 0))) 1 = descendingPath top σ 1 := by
  change clockStep _ (clockStart (Fin 3) 2 (-top)) = clockStep _ (clockStart (Fin 3) 2 (-top))
  have h4 : closingPlan (descendingPlan (Function.update σ 0 (claimAt q hq (σ 0))))
      (clockStart (Fin 3) 2 (-top)) = closingPlan (descendingPlan σ)
        (clockStart (Fin 3) 2 (-top)) := by
    funext c
    rw [closingPlan, claimAt_plan_eq hq start_not_sale, closingPlan]
  exact clockStep_congr h4

/-- The payoff after the deviation, if no rival buys the first unit at a price above `q`: nothing
changes. -/
theorem payoff_deviation_same (hE : descendingEnd top σ = 2) {a : Fin 3} {p : ℝ}
    (hs : (descendingPath top σ 1).mirror = saleState a p) (h : a = 0 ∨ p ≤ q) (v : ℕ → ℝ) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = dutchPayoff top σ 0 v := by
  refine dutchPayoff_congr (fun t ht => ?_) 0 v
  rw [hE] at ht
  interval_cases t
  · exact claimAt_plan_eq hq start_not_sale
  · refine claimAt_plan_eq hq ?_
    rintro ⟨a', p', ha', hp', h1⟩
    obtain ⟨rfl, rfl⟩ := saleState_injective (hs.symm.trans h1)
    rcases h with h | h
    · exact ha' h
    · linarith

/-- The planned prices after the deviation, if bidder `a` has bought the first unit at a price above
`q`. -/
theorem claimAt_closing {a : Fin 3} (ha : a ≠ 0) {p : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) :
    let σ' := Function.update σ 0 (claimAt q hq (σ 0))
    (descendingPath top σ' 1).mirror = saleState a p ∧
      closingPlan (descendingPlan σ') (descendingPath top σ' 1) (0, 0) = -q ∧
      closingPlan (descendingPlan σ') (descendingPath top σ' 1) (0, 1) = 0 ∧
      ∀ d : Fin 3 × Fin 2, d.1 ≠ 0 →
        closingPlan (descendingPlan σ') (descendingPath top σ' 1) d =
          closingPlan (descendingPlan σ) (descendingPath top σ 1) d := by
  intro σ'
  have h1 : descendingPath top σ' 1 = descendingPath top σ 1 := claimAt_first hq
  have hprice := price_of_mirror hs
  have hplan : σ' 0 (descendingPath top σ 1).mirror = pairBid q 0 hq le_rfl := by
    have h2 : ∃ a' p', a' ≠ 0 ∧ q < p' ∧ (descendingPath top σ 1).mirror = saleState a' p' :=
      ⟨a, p, ha, hp, hs⟩
    simp only [σ', Function.update_self, claimAt, h2, ↓reduceIte]
  rw [h1]
  refine ⟨hs, ?_, ?_, fun d hd => ?_⟩
  · change max (descendingPath top σ 1).price (-(σ' 0 (descendingPath top σ 1).mirror).1 0) = -q
    rw [hplan, hprice]
    exact max_eq_right (neg_le_neg hp.le)
  · change max (descendingPath top σ 1).price (-(σ' 0 (descendingPath top σ 1).mirror).1 1) = 0
    rw [hplan, hprice]
    change max (-p) (-(0 : ℝ)) = 0
    rw [neg_zero]
    exact max_eq_right (by linarith)
  · unfold closingPlan descendingPlan
    simp only [σ', Function.update_of_ne hd]

/-- The payoff after the deviation, if a rival buys the first unit at a price above `q` and all
other rivals' claims are planned at prices below `q`: the last unit is bought at the price `q`. -/
theorem payoff_deviation_low (hq0 : 0 < q) {a : Fin 3} (ha : a ≠ 0) {p r : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) (hr : r < q)
    (hle : ∀ d ∈ openClaims (descendingPath top σ 1),
      -r ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) (v : ℕ → ℝ) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = v 1 - q := by
  obtain ⟨h1, h2, h3, h4⟩ := claimAt_closing hq ha hp hs
  refine last_unit_sale ha h1 h2 (fun d hd hd0 => ?_) v
  by_cases hd1 : d.1 = 0
  · have h5 : d = (0, 1) := Prod.ext hd1 (by
      have h6 : d.2 ≠ 0 := fun h6 => hd0 (Prod.ext hd1 h6)
      change d.2 = 1
      omega)
    rw [h5, h3]
    linarith
  · rw [h4 d hd1]
    rw [claimAt_first hq] at hd
    linarith [hle d hd]

/-- The payoff after the deviation, if a rival buys the first unit at a price above `q` and the
other one claims a unit at a price `r` above `q`: bidder `0` gets nothing. -/
theorem payoff_deviation_high (hq0 : 0 < q) {a : Fin 3} (ha : a ≠ 0) {p r : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) (hr : q < r) {d : Fin 3 × Fin 2}
    (hd : d ∈ openClaims (descendingPath top σ 1)) (hd0 : d.1 ≠ 0)
    (hdr : closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -r) {v : ℕ → ℝ}
    (hv : v 0 = 0) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := claimAt_closing hq ha hp hs
  refine last_unit_too_late ha h1 (d := d) (by rw [claimAt_first hq]; exact hd) (fun k => ?_) hv
  rw [h4 d hd0, hdr]
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · rw [h2]; linarith
  · rw [h3]; linarith

/-- The payoff of bidder `0` when he claims a unit at the price `β(t')` after a rival has bought the
first unit at a higher price, while the rivals bid in such a way that the outcome without the
deviation is that of the discriminatory auction. The value of bidder `0` is `x_0 < t'`, and the
rivals are `a` and `b` with `x_b < x_a`. -/
theorem deviation_cases {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i j, i ≠ j → x i ≠ x j) (h : SameDutchOutcome top σ fun j => singleStrategy (x j))
    {t' : ℝ} (ht : x 0 < t') (ht' : t' < 1) (hq' : q = singleBid t') {a b : Fin 3}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (habc : ∀ j, j = 0 ∨ j = a ∨ j = b) (hab : x b < x a) {v : ℕ → ℝ}
    (hv : v 0 = 0) :
    (x a < t' → dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v =
        dutchPayoff top σ 0 v) ∧
      (t' < x a → x b < t' →
        dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = v 1 - q) ∧
      (t' < x b → dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = 0) := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have htm : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx 0).1.le.trans ht.le, ht'.le⟩
  have hq0 : 0 < q := hq' ▸ singleBid_pos ⟨(hx 0).1.trans ht, ht'⟩
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rcases lt_or_gt_of_ne (hne 0 a ha0.symm) with h3 | h3
    · have hp : singleBid (x a) ≤ q := hq' ▸ (singleBid_strictMono (hIcc a) htm h1).le
      rcases lt_or_gt_of_ne (hne 0 b hb0.symm) with h4 | h4
      · obtain ⟨hE, hs, -⟩ := same_first_sale hx (c := 0)
          (fun j => by rcases habc j with h | h | h <;> tauto) hab h4 h
        exact payoff_deviation_same hq hE hs (Or.inr hp) v
      · obtain ⟨hE, hs, -⟩ := same_first_sale hx (b := 0) (c := b)
          (fun j => by rcases habc j with h | h | h <;> tauto) h3 h4 h
        exact payoff_deviation_same hq hE hs (Or.inr hp) v
    · obtain ⟨hE, hs, -⟩ := same_first_sale hx habc h3 hab h
      exact payoff_deviation_same hq hE hs (Or.inl rfl) v
  · have hp : q < singleBid (x a) := hq' ▸ singleBid_strictMono htm (hIcc a) h1
    rcases lt_or_gt_of_ne (hne 0 b hb0.symm) with h4 | h4
    · obtain ⟨-, hs, hle, -⟩ := same_first_sale hx (c := 0)
        (fun j => by rcases habc j with h | h | h <;> tauto) hab h4 h
      exact payoff_deviation_low hq hq0 ha0 hp hs
        (hq' ▸ singleBid_strictMono (hIcc b) htm h2) hle v
    · obtain ⟨-, hs, hle, -⟩ := same_first_sale hx (b := 0) (c := b)
        (fun j => by rcases habc j with h | h | h <;> tauto) (ht.trans h1) h4 h
      exact payoff_deviation_low hq hq0 ha0 hp hs
        (hq' ▸ singleBid_strictMono (hIcc 0) htm ht) hle v
  · have hp : q < singleBid (x a) := hq' ▸ singleBid_strictMono htm (hIcc a) (h1.trans hab)
    obtain ⟨-, hs, -, ⟨d, hd, hdq⟩, hown⟩ := same_first_sale hx (c := 0)
      (fun j => by rcases habc j with h | h | h <;> tauto) hab (ht.trans h1) h
    exact payoff_deviation_high hq hq0 ha0 hp hs
      (hq' ▸ singleBid_strictMono htm (hIcc b) h1) hd (by rw [hown d hd hdq]; exact hb0) hdq hv

/-! ### The gain -/

/-- The values of the two rivals lie in `U` and in `V`. -/
def rivalBox (U V : Set ℝ) : Set (Fin 3 → ℝ) := {x | x 1 ∈ U ∧ x 2 ∈ V}

theorem measurableSet_rivalBox {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    MeasurableSet (rivalBox U V) :=
  (measurable_pi_apply 1 hU).inter (measurable_pi_apply 2 hV)

theorem unitLaw_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLaw.real (Set.Ioo a b) = b - a := by
  have h1 : Set.Ioo a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [measureReal_def, unitLaw, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.2 h1, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- The probability of a box, in the opinion of bidder `0`. -/
theorem post_rivalBox (t : ℝ) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (unitSignals.post 0 t).real (rivalBox U V) = unitLaw.real U * unitLaw.real V := by
  have := isProbabilityMeasure_unitLaw
  have h1 : unitSignals.post 0 t =
      (Measure.pi fun _ : Fin 3 => unitLaw).map fun x => Function.update x 0 t := rfl
  have h2 : (fun x : Fin 3 → ℝ => Function.update x 0 t) ⁻¹' rivalBox U V =
      Set.univ.pi ![Set.univ, U, V] := by
    ext x
    simp [rivalBox, Fin.forall_fin_succ, Function.update]
  rw [measureReal_def, h1, Measure.map_apply measurable_update_left
    (measurableSet_rivalBox hU hV), h2, Measure.pi_pi, Fin.prod_univ_three]
  simp [measureReal_def]

/-- The payoff of the deviation for given values, as a sum: the payoff without deviation, a loss
`β(t') - β(t)` if one rival has a value above `t'` and the other one a value below `t`, and a gain
`t - β(t')` if the values of the rivals are above `t'` and between `t` and `t'`. -/
theorem deviation_sum {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i j, i ≠ j → x i ≠ x j) (h : SameDutchOutcome top σ fun j => singleStrategy (x j))
    {t' : ℝ} (ht : x 0 < t') (ht' : t' < 1) (hq' : q = singleBid t') (h1 : x 1 ≠ t')
    (h2 : x 2 ≠ t') :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0
        (totalValue (singleValue (x 0)).1) =
      dutchPayoff top σ 0 (totalValue (singleValue (x 0)).1) +
        ((singleBid (x 0) - q) *
          ((rivalBox (Set.Ioo t' 1) (Set.Ioo 0 (x 0))).indicator (fun _ => 1) x +
            (rivalBox (Set.Ioo 0 (x 0)) (Set.Ioo t' 1)).indicator (fun _ => 1) x) +
        (x 0 - q) *
          ((rivalBox (Set.Ioo t' 1) (Set.Ioo (x 0) t')).indicator (fun _ => 1) x +
            (rivalBox (Set.Ioo (x 0) t') (Set.Ioo t' 1)).indicator (fun _ => 1) x)) := by
  classical
  have hv0 : totalValue (singleValue (x 0)).1 0 = 0 := totalValue_zero _
  have hv1 : totalValue (singleValue (x 0)).1 1 = x 0 := by
    rw [singleValue, totalValue_single, clip_of_mem ⟨(hx 0).1.le, (hx 0).2.le⟩]
    rfl
  have hbase := same_payoff hx hne h
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have hx1 := hx 1
  have hx2 := hx 2
  have key : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → (∀ j, j = 0 ∨ j = a ∨ j = b) → x b < x a → _ :=
    fun a b ha hb hj hlt => deviation_cases hq hx hne h ht ht' hq' ha hb hj hlt hv0
  have hI : ∀ U V : Set ℝ, (rivalBox U V).indicator (fun _ => (1 : ℝ)) x =
      if x 1 ∈ U ∧ x 2 ∈ V then 1 else 0 := fun U V => by
    by_cases h : x 1 ∈ U ∧ x 2 ∈ V
    · rw [Set.indicator_of_mem (show x ∈ rivalBox U V from h)]
      simp only [h, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ rivalBox U V from h)]
      simp only [h, ↓reduceIte]
  simp only [hI, Set.mem_Ioo]
  rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h12
  · obtain ⟨k1, k2, k3⟩ := key 2 1 (by decide) (by decide) (by decide) h12
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · rw [k1 h4]
      simp [not_lt.2 h4.le, not_lt.2 (h12.trans h4).le]
    · rcases lt_or_gt_of_ne h1 with h5 | h5
      · rw [k2 h4 h5, hbase, hv1]
        rcases lt_or_gt_of_ne h01 with h6 | h6
        · simp [h4, h5, h6, hx1.1, hx2.2, not_lt.2 h5.le, not_lt.2 h6.le,
            not_lt.2 (h6.trans h12).le]
        · simp [h4, h6, hx1.1, hx2.2, not_lt.2 h5.le, not_lt.2 h6.le]
      · rw [k3 h5, hbase]
        simp [not_lt.2 h4.le, not_lt.2 h5.le, not_lt.2 (ht.trans h4).le,
          not_lt.2 (ht.trans h5).le]
  · obtain ⟨k1, k2, k3⟩ := key 1 2 (by decide) (by decide) (by decide) h12
    rcases lt_or_gt_of_ne h1 with h4 | h4
    · rw [k1 h4]
      simp [not_lt.2 h4.le, not_lt.2 (h12.trans h4).le]
    · rcases lt_or_gt_of_ne h2 with h5 | h5
      · rw [k2 h4 h5, hbase, hv1]
        rcases lt_or_gt_of_ne h02 with h6 | h6
        · simp [h4, h5, h6, hx2.1, hx1.2, not_lt.2 h5.le, not_lt.2 h6.le,
            not_lt.2 (h6.trans h12).le]
        · simp [h4, h6, hx2.1, hx1.2, not_lt.2 h5.le, not_lt.2 h6.le]
      · rw [k3 h5, hbase]
        simp [not_lt.2 h4.le, not_lt.2 h5.le, not_lt.2 (ht.trans h4).le,
          not_lt.2 (ht.trans h5).le]

/-- For a type `t` slightly above `1 / 2` the expected gain with `t' = 3 / 4` is positive. -/
theorem deviation_gain_pos {t : ℝ} (ht : t ∈ Set.Ioo (1 / 2 : ℝ) (51 / 100)) :
    0 < (singleBid t - singleBid (3 / 4)) * ((1 - 3 / 4) * t + t * (1 - 3 / 4)) +
      (t - singleBid (3 / 4)) * ((1 - 3 / 4) * (3 / 4 - t) + (3 / 4 - t) * (1 - 3 / 4)) := by
  obtain ⟨h1, h2⟩ := ht
  have hq : singleBid (3 / 4) = 3 / 10 := by norm_num [singleBid]
  have hb : t * singleBid t = t ^ 2 * (3 - 2 * t) / (3 * (2 - t)) := by
    unfold singleBid; ring
  have h3 : 9 / 40 - 3 / 4 * t + t ^ 2 < t * singleBid t := by
    rw [hb, lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos (sub_pos.2 h1) (by linarith : 0 < t)]
  rw [hq]
  nlinarith [h3]

/-- **"Any equilibrium in the discriminatory auction is equivalent to an equilibrium in the
multiunit Dutch auction"** (Krishna, p. 187) **is false**, and so is the claim of p. 180 that with
private values the information available in the open auction is irrelevant. Two units, three bidders
with single-unit demand and independent uniform values: the strategy `β` is an equilibrium of the
discriminatory auction. No equilibrium `σ` of the multiunit Dutch auction, in whatever way the
strategies react to the history, has almost surely the same outcomes, i.e. the same numbers of
units and the same payments. -/
theorem claim_13_dutch_printed_false (top : ℝ) :
    ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue).IsBNE
        (fun _ => singleStrategy) ∧
      ∀ σ : Fin 3 → ℝ → ClockStrategy (Fin 3) 2,
        (dutchGame top unitSignals (privateValue fun _ => singleValue)).IsBNE σ →
          ¬ ∀ᵐ x ∂unitSignals.prior, SameDutchOutcome top (playAt σ x) fun j =>
            singleStrategy (x j) := by
  classical
  refine ⟨singleUnit_isBNE, fun σ hσ hsame => ?_⟩
  have := isProbabilityMeasure_unitLaw
  have : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance
  have hpost := unitSignals.post_spec 0
  have hprior : unitSignals.prior = Measure.pi fun _ : Fin 3 => unitLaw := rfl
  -- almost surely all values are inside `(0, 1)`, different from each other and from `3 / 4`
  have hae1 : ∀ᵐ r ∂unitLaw, r ∈ Set.Ioo (0 : ℝ) 1 ∧ r ≠ 3 / 4 := by
    have h1 : ∀ᵐ r ∂unitLaw, r ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, Measure.ae_ne unitLaw 0, Measure.ae_ne unitLaw 1,
      Measure.ae_ne unitLaw (3 / 4)] with r h2 h3 h4 h5
    exact ⟨⟨lt_of_le_of_ne h2.1 h3.symm, lt_of_le_of_ne h2.2 h4⟩, h5⟩
  have hae2 : ∀ᵐ x ∂unitSignals.prior, ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4 := by
    rw [hprior, ae_all_iff]
    exact fun j => (measurePreserving_eval (fun _ : Fin 3 => unitLaw) j).quasiMeasurePreserving.ae
      hae1
  have hae3 : ∀ᵐ x ∂unitSignals.prior, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [hprior]
    simp only [ae_all_iff]
    exact fun i j hij => ae_ne_of_ne (fun _ : Fin 3 => unitLaw) hij
  have hall := hsame.and (hae2.and hae3)
  -- the same in the opinion of almost every type of bidder `0`
  have hK : ∀ᵐ t ∂unitLaw, ∀ᵐ x ∂(unitSignals.post 0 t),
      SameDutchOutcome top (playAt σ x) (fun j => singleStrategy (x j)) ∧
        (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4) ∧ ∀ i j, i ≠ j → x i ≠ x j := by
    rw [← hpost.average] at hall
    have h1 := Measure.ae_ae_of_ae_bind (unitSignals.post 0).aemeasurable hall
    rwa [hprior, (measurePreserving_eval (fun _ : Fin 3 => unitLaw) 0).map_eq] at h1
  -- choose a type slightly above `1 / 2`
  obtain ⟨t, ht, htK⟩ : ∃ t ∈ Set.Ioo (1 / 2 : ℝ) (51 / 100), ∀ᵐ x ∂(unitSignals.post 0 t),
      SameDutchOutcome top (playAt σ x) (fun j => singleStrategy (x j)) ∧
        (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4) ∧ ∀ i j, i ≠ j → x i ≠ x j := by
    by_contra hno
    have h1 : unitLaw (Set.Ioo (1 / 2 : ℝ) (51 / 100)) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hK] with r hr hmem
      exact hno ⟨r, hmem, hr⟩
    have h2 := unitLaw_Ioo (a := 1 / 2) (b := 51 / 100) (by norm_num) (by norm_num) (by norm_num)
    rw [measureReal_def, h1] at h2
    norm_num at h2
  have htq : t < 3 / 4 := by linarith [ht.2]
  have hq : 0 ≤ singleBid (3 / 4) := singleBid_nonneg (by norm_num)
  set P := unitSignals.post 0 t with hP
  have hPp : IsProbabilityMeasure P := hpost.markov.isProbabilityMeasure t
  have hown : ∀ᵐ x ∂P, x 0 = t := hpost.own t
  -- the payoff without deviation
  set E : Set (Fin 3 → ℝ) := {x | x 1 < t ∨ x 2 < t} with hE
  have hEm : MeasurableSet E := (measurableSet_lt (measurable_pi_apply 1) measurable_const).union
    (measurableSet_lt (measurable_pi_apply 2) measurable_const)
  have hEi : ∀ x, E.indicator (fun _ => t - singleBid t) x =
      if x 1 < t ∨ x 2 < t then t - singleBid t else 0 := fun x => by
    by_cases h : x 1 < t ∨ x 2 < t
    · rw [Set.indicator_of_mem (show x ∈ E from h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ E from h)]
      simp only [h, ↓reduceIte]
  have hF0 : (fun x => (dutchGame top unitSignals (privateValue fun _ => singleValue)).devPayoff
      σ 0 (σ 0 t) x) =ᵐ[P] E.indicator fun _ => t - singleBid t := by
    filter_upwards [htK, hown] with x hx h0
    have h1 : Function.update (playAt σ x) 0 (σ 0 t) = playAt σ x := by
      rw [← h0]; exact playAt_update_self σ 0 x
    change dutchPayoff top (Function.update (playAt σ x) 0 (σ 0 t)) 0
      (totalValue (singleValue (x 0)).1) = _
    rw [h1, same_payoff (fun j => (hx.2.1 j).1) hx.2.2 hx.1, h0, ← hEi]
  set R : Set ℝ → Set ℝ → (Fin 3 → ℝ) → ℝ := fun U V => (rivalBox U V).indicator fun _ => 1
    with hR
  have hF1 : (fun x => (dutchGame top unitSignals (privateValue fun _ => singleValue)).devPayoff
      σ 0 (claimAt (singleBid (3 / 4)) hq (σ 0 t)) x) =ᵐ[P] fun x =>
        E.indicator (fun _ => t - singleBid t) x +
          ((singleBid t - singleBid (3 / 4)) *
            (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x) +
          (t - singleBid (3 / 4)) *
            (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
              R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) := by
    filter_upwards [htK, hown] with x hx h0
    have h1 := deviation_sum (top := top) (σ := playAt σ x) hq (fun j => (hx.2.1 j).1) hx.2.2 hx.1
      (t' := 3 / 4) (by rw [h0]; exact htq) (by norm_num) rfl (hx.2.1 1).2 (hx.2.1 2).2
    rw [same_payoff (fun j => (hx.2.1 j).1) hx.2.2 hx.1, h0] at h1
    have h2 : playAt σ x 0 = σ 0 t := by rw [← h0]; rfl
    rw [h2] at h1
    change dutchPayoff top (Function.update (playAt σ x) 0 _) 0
      (totalValue (singleValue (x 0)).1) = _
    rw [h0, h1, ← hEi]
  have hRi : ∀ U V, MeasurableSet U → MeasurableSet V → Integrable (R U V) P := fun U V hU hV =>
    (integrable_const _).indicator (measurableSet_rivalBox hU hV)
  have hRv : ∀ U V, MeasurableSet U → MeasurableSet V → ∫ x, R U V x ∂P =
      unitLaw.real U * unitLaw.real V := fun U V hU hV => by
    rw [hR, integral_indicator_const _ (measurableSet_rivalBox hU hV), hP, post_rivalBox t hU hV,
      smul_eq_mul, mul_one]
  have i1 := hRi _ _ (measurableSet_Ioo (a := (3 / 4 : ℝ)) (b := 1)) (measurableSet_Ioo (a := 0)
    (b := t))
  have i2 := hRi _ _ (measurableSet_Ioo (a := 0) (b := t)) (measurableSet_Ioo (a := (3 / 4 : ℝ))
    (b := 1))
  have i3 := hRi _ _ (measurableSet_Ioo (a := (3 / 4 : ℝ)) (b := 1)) (measurableSet_Ioo (a := t)
    (b := 3 / 4))
  have i4 := hRi _ _ (measurableSet_Ioo (a := t) (b := 3 / 4)) (measurableSet_Ioo
    (a := (3 / 4 : ℝ)) (b := 1))
  have s1 : Integrable (fun x => (singleBid t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x)) P :=
    (i1.add i2).const_mul _
  have s2 : Integrable (fun x => (t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
        R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) P :=
    (i3.add i4).const_mul _
  have s12 : Integrable (fun x => (singleBid t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x) +
        (t - singleBid (3 / 4)) * (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
          R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) P := s1.add s2
  have s0 : Integrable (E.indicator fun _ => t - singleBid t) P :=
    (integrable_const _).indicator hEm
  have hle := hσ 0 t (claimAt (singleBid (3 / 4)) hq (σ 0 t))
  unfold IncompleteGame.interim at hle
  change ∫ x, _ ∂P ≤ ∫ x, _ ∂P at hle
  rw [integral_congr_ae hF0, integral_congr_ae hF1,
    integral_add s0 s12, integral_add s1 s2, integral_const_mul,
    integral_const_mul, integral_add i1 i2, integral_add i3 i4,
    hRv _ _ measurableSet_Ioo measurableSet_Ioo, hRv _ _ measurableSet_Ioo measurableSet_Ioo,
    hRv _ _ measurableSet_Ioo measurableSet_Ioo, hRv _ _ measurableSet_Ioo measurableSet_Ioo,
    unitLaw_Ioo (a := 3 / 4) (b := 1) (by norm_num) (by norm_num) le_rfl,
    unitLaw_Ioo (a := 0) (b := t) le_rfl (by linarith [ht.1]) (by linarith),
    unitLaw_Ioo (a := t) (b := 3 / 4) (by linarith [ht.1]) htq.le (by norm_num), sub_zero] at hle
  linarith [deviation_gain_pos ht]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The model of multiunit demand

Krishna, *Auction Theory*, §13.1 (pp. 185-187).

* `valueSet ω K` is the set `X` of (13.1): decreasing vectors in `[0, ω]^K`.
* `IsValueLaw ω K μ`: `μ` is a possible distribution of a bidder's value vector: it is carried by
  `X`, has a density, and has full support on `X`. `isValueLaw_withDensity`: this holds for every
  density that is positive in the interior of `X`.
* `symmetricSignals μ`: the values of different bidders are independent draws from `μ`.
* `equation_13_2`: the true demand function.
* `limitedSet ω K L` and `padUnits`: the model of limited demand.
* `multiuseValue`: the multiuse model. `claim_13_multiuse`: the order statistics of the values in
  different uses are the marginal values if the units are used in the best way.
  `claim_13_multiuse_law`: with as many uses as units, the multiuse model has a density with full
  support; this gives concrete examples of value distributions, such as `uniformValueLaw`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ω : ℝ} {K : ℕ}

/-! ### Value vectors -/

variable (ω K) in
/-- **Equation (13.1)** (Krishna, p. 185): the set `X` of value vectors: decreasing vectors with
components in `[0, ω]`. -/
def valueSet : Set (Fin K → ℝ) := {x | Antitone x ∧ ∀ k, 0 ≤ x k ∧ x k ≤ ω}

/-- **Equation (13.1)** (Krishna, p. 185), literally: `x ∈ [0, ω]^K` and `x_k ≥ x_{k+1}` for
all `k`. -/
theorem equation_13_1 (x : Fin K → ℝ) :
    x ∈ valueSet ω K ↔ (∀ k, x k ∈ Set.Icc 0 ω) ∧
      ∀ k (hk : k + 1 < K), x ⟨k + 1, hk⟩ ≤ x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  refine ⟨fun h => ⟨h.2, fun k hk => h.1 (Fin.le_def.2 (Nat.le_succ k))⟩, fun h => ⟨?_, h.1⟩⟩
  rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
  have hkl' : k ≤ l := hkl
  clear hkl
  induction l, hkl' using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih => exact (h.2 l hl).trans (ih (Nat.lt_of_succ_lt hl))

/-- The bid vector `β(x) = x` for a value vector `x`. -/
def valueBid (x : valueSet ω K) : BidVec K := ⟨x.1, x.2.1, fun k => (x.2.2 k).1⟩

theorem measurable_valueBid : Measurable (valueBid : valueSet ω K → BidVec K) :=
  measurable_subtype_coe.subtype_mk

/-- **p. 185** (Krishna): marginal values are declining: the value of an additional unit is lower if
the bidder has more units. -/
theorem claim_13_declining {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {k l : Fin K} (h : k ≤ l) :
    totalValue x (l + 1) - totalValue x l ≤ totalValue x (k + 1) - totalValue x k := by
  rw [totalValue_succ, totalValue_succ, add_sub_cancel_left, add_sub_cancel_left]
  exact hx.1 h

/-- **Equation (13.2)** (Krishna, p. 186): the true demand function `δ(p) = max {k : p ≤ x_k}`,
obtained by inverting the value vector. As in (12.1), the maximum is `0` if no value reaches
`p`. -/
theorem equation_13_2 {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) (p : ℝ) :
    IsGreatest {m : ℕ | m = 0 ∨ ∃ k : Fin K, (k : ℕ) + 1 = m ∧ p ≤ x k} (demand x p) :=
  equation_12_1 hx.1 p

/-- The true demand function is the demand of a buyer who can buy any number of units at the price
`p` and maximizes the value less the price paid. -/
theorem claim_13_true_demand {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) (p : ℝ) (n : ℕ)
    (hn : n ≤ K) : totalValue x n - n * p ≤ totalValue x (demand x p) - demand x p * p := by
  have h : ∀ m ≤ K, totalValue x m - m * p = totalValue (fun k => x k - p) m := fun m hm => by
    rw [← totalValue_sub_totalValue, totalValue_eq_sum_fin (fun _ => p) hm]
    simp
  rw [h n hn, h _ (demand_le x p)]
  exact totalValue_le_of_sign (fun k hk => sub_nonneg.2 ((lt_demand_iff hx.1 k p).1 hk))
    (fun k hk => sub_nonpos.2 (le_of_not_ge fun h' =>
      absurd ((lt_demand_iff hx.1 k p).2 h') (not_lt.2 hk))) n

/-! ### Distributions with full support -/

variable (ω K) in
/-- The interior of the set of value vectors: strictly decreasing vectors in `(0, ω)^K`. -/
def openValueSet : Set (Fin K → ℝ) := {x | StrictAnti x ∧ ∀ k, 0 < x k ∧ x k < ω}

theorem openValueSet_subset : openValueSet ω K ⊆ valueSet ω K := fun _ hx =>
  ⟨hx.1.antitone, fun k => ⟨(hx.2 k).1.le, (hx.2 k).2.le⟩⟩

theorem isOpen_openValueSet : IsOpen (openValueSet ω K) := by
  have h1 : openValueSet ω K = (⋂ k, ⋂ l, ⋂ (_ : k < l), {x : Fin K → ℝ | x l < x k}) ∩
      ⋂ k, {x : Fin K → ℝ | 0 < x k} ∩ {x | x k < ω} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨fun k l hkl => h.1 hkl, h.2⟩, fun h => ⟨fun k l hkl => h.1 k l hkl, h.2⟩⟩
  rw [h1]
  refine IsOpen.inter (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply l) (continuous_apply k))
    (isOpen_iInter_of_finite fun k => ?_)
  exact (isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_lt (continuous_apply k) continuous_const)

/-- Every value vector can be approximated by vectors in the interior. -/
theorem openValueSet_dense (hω : 0 < ω) {x : Fin K → ℝ} (hx : x ∈ valueSet ω K)
    {U : Set (Fin K → ℝ)} (hU : IsOpen U) (hxU : x ∈ U) : (U ∩ openValueSet ω K).Nonempty := by
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  set z : Fin K → ℝ := fun k => ω * ((K - (k : ℕ) : ℝ) / (K + 1)) with hz
  have hz1 : ∀ k, 0 < z k ∧ z k < ω := fun k => by
    have hk : ((k : ℕ) : ℝ) < K := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    refine ⟨mul_pos hω (div_pos (by linarith) hK1), ?_⟩
    have : (K - (k : ℕ) : ℝ) / (K + 1) < 1 := by rw [div_lt_one hK1]; linarith
    calc z k < ω * 1 := mul_lt_mul_of_pos_left this hω
      _ = ω := mul_one ω
  have hz2 : StrictAnti z := fun k l hkl => by
    have : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hK1) hω
  have hc : Filter.Tendsto (fun t : ℝ => fun k => (1 - t) * x k + t * z k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have h1 : Continuous fun t : ℝ => fun k => (1 - t) * x k + t * z k := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  obtain ⟨t, htU, ht0, ht1⟩ := ((hc.eventually (hU.mem_nhds hxU)).and h1).exists
  refine ⟨_, htU, fun k l hkl => ?_, fun k => ⟨?_, ?_⟩⟩
  · have h2 := mul_le_mul_of_nonneg_left (hx.1 hkl.le) (sub_nonneg.2 ht1.le)
    have h3 := mul_lt_mul_of_pos_left (hz2 hkl) ht0
    exact add_lt_add_of_le_of_lt h2 h3
  · have h2 := mul_nonneg (sub_nonneg.2 ht1.le) (hx.2 k).1
    have h3 := mul_pos ht0 (hz1 k).1
    exact add_pos_of_nonneg_of_pos h2 h3
  · have h2 := mul_le_mul_of_nonneg_left (hx.2 k).2 (sub_nonneg.2 ht1.le)
    have h3 := mul_lt_mul_of_pos_left (hz1 k).2 ht0
    linarith

variable (ω K) in
/-- **p. 185 and p. 189** (Krishna): a distribution of value vectors on `X` that has a density and
**full support** on `X`: every open set that meets `X` has positive probability. -/
structure IsValueLaw (μ : Measure (Fin K → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  mem : ∀ᵐ x ∂μ, x ∈ valueSet ω K
  pos : ∀ U : Set (Fin K → ℝ), IsOpen U → (U ∩ valueSet ω K).Nonempty → 0 < μ U

/-- A density that is positive in the interior of `X` and vanishes outside `X` has full support. -/
theorem isValueLaw_withDensity (hω : 0 < ω) {f : (Fin K → ℝ) → ℝ} (hf : AEMeasurable f volume)
    (hpos : ∀ x ∈ openValueSet ω K, 0 < f x) (hzero : ∀ᵐ x, x ∉ valueSet ω K → f x ≤ 0)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x))) :
    IsValueLaw ω K (volume.withDensity fun x => ENNReal.ofReal (f x)) where
  prob := hprob
  ac := withDensity_absolutelyContinuous _ _
  mem := by
    rw [ae_withDensity_iff' hf.ennreal_ofReal]
    filter_upwards [hzero] with x hx h
    by_contra h'
    exact h (ENNReal.ofReal_of_nonpos (hx h'))
  pos U hU hne := by
    obtain ⟨x, hxU, hx⟩ := hne
    have h1 := openValueSet_dense hω hx hU hxU
    have h2 : 0 < volume (U ∩ openValueSet ω K) :=
      (hU.inter isOpen_openValueSet).measure_pos volume h1
    refine pos_iff_ne_zero.2 fun h => h2.ne' ?_
    have h3 := measure_mono_null (Set.inter_subset_left (t := openValueSet ω K)) h
    rw [withDensity_apply_eq_zero' hf.ennreal_ofReal] at h3
    exact measure_mono_null
      (t := {y | ENNReal.ofReal (f y) ≠ 0} ∩ (U ∩ openValueSet ω K))
      (fun y hy => ⟨(ENNReal.ofReal_pos.2 (hpos y hy.2)).ne', hy⟩) h3

/-- **p. 185** (Krishna): the symmetric model: the value vectors of the bidders are independent
draws from one distribution `μ` on `X`. -/
noncomputable def symmetricSignals (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : Measure (valueSet ω K))
    (hμ : IsProbabilityMeasure μ) : SignalStructure fun _ : ι => valueSet ω K :=
  SignalStructure.indep fun _ => μ

/-- Propositions 13.1 in the symmetric model of §13.1: in the Vickrey auction it is a weakly
dominant strategy to bid `β^V(x) = x`, and this is an ex post equilibrium. -/
theorem proposition_13_1_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (μ : Measure (valueSet ω K)) (hμ : IsProbabilityMeasure μ) :
    let G := (vickrey ι K).privateGame (symmetricSignals ι μ hμ) fun _ => valueBid
    G.IsDominantEq (fun _ => valueBid) ∧ G.IsExPost fun _ => valueBid :=
  ⟨proposition_13_1 _ _, proposition_13_1_exPost _ _ fun _ => measurable_valueBid⟩

/-! ### Limited demand -/

variable (ω K) in
/-- **p. 186** (Krishna), the limited demand model: `X(L)`, the value vectors with no value for more
than `L` units. -/
def limitedSet (L : ℕ) : Set (Fin K → ℝ) := {x ∈ valueSet ω K | ∀ k : Fin K, L ≤ k → x k = 0}

/-- The value vector `(x_1, …, x_L, 0, …, 0)`. -/
def padUnits (K : ℕ) {L : ℕ} (x : Fin L → ℝ) (k : Fin K) : ℝ :=
  if h : (k : ℕ) < L then x ⟨k, h⟩ else 0

/-- **p. 186** (Krishna): the vectors in `X(L)` are those of the form `(x_1, …, x_L, 0, …, 0)` with
a value vector `(x_1, …, x_L)` for `L` units. -/
theorem claim_13_limited (hω : 0 ≤ ω) {L : ℕ} (hL : L ≤ K) :
    Set.BijOn (padUnits K) (valueSet ω L) (limitedSet ω K L) := by
  refine ⟨fun x hx => ⟨⟨fun k l hkl => ?_, fun k => ?_⟩, fun k hk => ?_⟩, fun x _ y _ h => ?_,
    fun x hx => ⟨fun k => x (Fin.castLE hL k), ?_, ?_⟩⟩
  · have hkl' : (k : ℕ) ≤ l := hkl
    unfold padUnits
    split_ifs with h1 h2 h2
    · exact hx.1 (Fin.le_def.2 hkl')
    · omega
    · exact (hx.2 _).1
    · exact le_rfl
  · unfold padUnits
    split_ifs with h1
    · exact hx.2 _
    · exact ⟨le_rfl, hω⟩
  · simp [padUnits, not_lt.2 hk]
  · funext k
    have := congrFun h (Fin.castLE hL k)
    simpa [padUnits] using this
  · exact ⟨fun k l hkl => hx.1.1 (Fin.le_def.2 hkl), fun k => hx.1.2 _⟩
  · funext k
    unfold padUnits
    split_ifs with h
    · rfl
    · exact (hx.2 k (not_lt.1 h)).symm

/-- With single-unit demand (`L = 1`) any positive number of units is worth `x_1`. -/
theorem claim_13_single_unit {x : Fin K → ℝ} (hx : x ∈ limitedSet ω K 1) (hK : 0 < K) {n : ℕ}
    (hn : 0 < n) : totalValue x n = x ⟨0, hK⟩ := by
  rw [totalValue, Finset.sum_eq_single ⟨0, hK⟩]
  · simp [hn]
  · intro k _ hk
    have : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hk (Fin.ext h)
    rw [hx.2 k this, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The multiuse model -/

/-- **p. 186** (Krishna), the multiuse model: the units have the values `z_1, …, z_L` in `L`
different uses. The marginal value of the `k`-th unit is the `k`-th highest of these. -/
noncomputable def multiuseValue (K : ℕ) {L : ℕ} (z : Fin L → ℝ) : Fin K → ℝ :=
  padUnits K (orderStats L z)

/-- **p. 186** (Krishna): in the multiuse model `x_1 + ⋯ + x_n` is the highest total value of `n`
units, over all ways to assign them to different uses. -/
theorem claim_13_multiuse {L : ℕ} (hL : L ≤ K) (z : Fin L → ℝ) (hz : ∀ u, 0 ≤ z u) (n : ℕ) :
    IsGreatest {w | ∃ T : Finset (Fin L), T.card ≤ n ∧ w = ∑ u ∈ T, z u}
      (totalValue (multiuseValue K z) n) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv (Fintype.card_fin L) z
  set T := (Finset.univ.filter fun k : Fin L => (k : ℕ) < n).map e.toEmbedding with hT
  have hcard : T.card = min n L := by
    rw [hT, Finset.card_map, Fin.card_filter_val_lt]
    exact min_comm _ _
  have htop : IsTop z T := fun s hs t ht => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨l, rfl⟩ := e.surjective t
    have hl : ¬ (l : ℕ) < n := fun h => ht (Finset.mem_map.2
      ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩, rfl⟩)
    have hk' := (Finset.mem_filter.1 hk).2
    exact he (Fin.le_def.2 (by omega))
  have hsum : totalValue (multiuseValue K z) n = ∑ u ∈ T, z u := by
    rw [hT, Finset.sum_map, totalValue_eq_sum_filter]
    refine (Finset.sum_of_injOn (Fin.castLE hL) (Fin.castLE_injective hL).injOn (fun k hk => ?_)
      (fun k hk hk' => ?_) fun k _ => ?_).symm
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · have hkL : ¬ (k : ℕ) < L := fun h => hk' ⟨⟨k, h⟩, by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.1 hk).2, rfl⟩
      simp [multiuseValue, padUnits, hkL]
    · have h1 : multiuseValue K z (Fin.castLE hL k) = orderStats L z k := by
        simp [multiuseValue, padUnits]
      rw [h1]
      exact (orderStat_eq_of_antitone e he k).symm
  rw [hsum]
  refine ⟨⟨T, hcard.trans_le (min_le_left _ _), rfl⟩, ?_⟩
  rintro w ⟨T', hT', rfl⟩
  refine htop.sum_le (Or.inr ⟨?_, hz⟩)
  rw [hcard]
  exact le_min hT' ((Finset.card_le_univ T').trans_eq (Fintype.card_fin L))

/-- **p. 186** (Krishna): if the values in `K` uses are independent draws from a distribution `D` on
`[0, ω]`, the vector of marginal values for `K` units has the density `K! f(x_1) ⋯ f(x_K)` on `X`,
and full support. -/
theorem claim_13_multiuse_law (D : ValueDist) (hω : 0 < ω) (hD : D.ω = ω) (K : ℕ) :
    IsValueLaw ω K ((Measure.pi fun _ : Fin K => D.law).map (multiuseValue K)) := by
  have hself : (multiuseValue K : (Fin K → ℝ) → Fin K → ℝ) = orderStats K := by
    funext z k
    simp [multiuseValue, padUnits]
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => D.law).map (orderStats K)) := by
    have := fun _ : Fin K => D.isProbabilityMeasure_law
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_orderStats K).aemeasurable).2 inferInstance
  rw [hself]
  rw [claim_C_i] at hprob ⊢
  have hfac : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  refine isValueLaw_withDensity hω ?_ (fun x hx => ?_) ?_ hprob
  · refine AEMeasurable.indicator ?_ (measurableSet_antitone_vec K)
    refine (Finset.aemeasurable_fun_prod _ fun k _ => ?_).const_mul _
    exact D.f_aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ k)
  · have h1 : x ∈ {y : Fin K → ℝ | Antitone y} := hx.1.antitone
    rw [Set.indicator_of_mem h1]
    refine mul_pos hfac (Finset.prod_pos fun k _ => D.f_pos _ (hx.2 k).1 ?_)
    rw [hD]
    exact EReal.coe_lt_coe_iff.2 (hx.2 k).2
  · refine Filter.Eventually.of_forall fun x hx => ?_
    by_cases h1 : x ∈ {y : Fin K → ℝ | Antitone y}
    · obtain ⟨k, hk⟩ : ∃ k, ¬ (0 ≤ x k ∧ x k ≤ ω) := by
        by_contra h
        push Not at h
        exact hx ⟨h1, h⟩
      have h2 : D.f (x k) = 0 := D.f_zero _ (by
        by_cases h3 : 0 ≤ x k
        · right
          rw [hD]
          exact EReal.coe_lt_coe_iff.2 (not_le.1 fun h4 => hk ⟨h3, h4⟩)
        · exact Or.inl (not_le.1 h3))
      rw [Set.indicator_of_mem h1, Finset.prod_eq_zero (Finset.mem_univ k) h2, mul_zero]
    · rw [Set.indicator_of_notMem h1]

/-- A concrete example of the model: the values in `K` uses are uniform on `[0, 1]`. -/
theorem uniformValueLaw (K : ℕ) :
    IsValueLaw 1 K ((Measure.pi fun _ : Fin K => (ValueDist.uniformDist 1 one_pos).law).map
      (multiuseValue K)) :=
  claim_13_multiuse_law _ one_pos rfl K

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Which bidding strategies allocate efficiently

Krishna, *Auction Theory*, §13.3 (pp. 189-190): Proposition 13.3 in the versions in which it is
true.

A strategy profile `β` is a family of functions `β i : X → ℝ^K` with decreasing values. It is
*efficient* at the values `x` if, however ties are broken, the `K` highest bids win an allocation
that maximizes total value (`EfficientAt`).

* `equation_13_4`: `β` is efficient at **all** values if and only if `x_k > y_l` implies
  `β^i_k(x) > β^j_l(y)`, for all bidders `i, j` (also `i = j`), units `k, l` and `x, y ∈ X`.
* `proposition_13_3_if`: if bids are `φ(x_k)` with one strictly increasing `φ`, the allocation is
  always efficient.
* `proposition_13_3_countable`: if `β` is efficient at all values, then there is a strictly
  increasing `φ` with `β^i_k(x) = φ(x_k)` unless `x_k` is in a countable set.
* `proposition_13_3_continuous`: for **continuous** strategies Proposition 13.3 holds as printed.

The version with probability one is in `EfficientAlmostSurely`, the counterexample to the printed
statement in `EfficientCounterexample`.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### Marginal units -/

variable (β : ι → (Fin K → ℝ) → Fin K → ℝ) in
/-- The standard auction allocates **efficiently** at the values `x` if the bidders follow the
strategies `β`: however ties are broken, no allocation has a higher total value (Krishna,
p. 189). -/
def EfficientAt (x : ι → Fin K → ℝ) : Prop :=
  ∀ S, IsWinning (fun i => β i (x i)) S → IsEfficientAlloc x (units S)

/-- The `m`-th highest competing bid is at least the `m`-th bid of every rival. -/
theorem le_competing_of_ne {b : ι → Fin K → ℝ} {i j : ι} (hij : j ≠ i) (hb : Antitone (b j))
    (m : Fin K) : b j m ≤ competing b i m := by
  have : Nontrivial ι := ⟨j, i, hij⟩
  rw [competing, le_orderStat_iff (by omega) ((Nat.succ_le_of_lt m.2).trans (le_card_rivalBids i))]
  let e : Fin K ↪ {l // l ≠ i} × Fin K :=
    ⟨fun l => (⟨j, hij⟩, l), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  calc (m : ℕ) + 1 = (Finset.Iic m).card := by rw [Fin.card_Iic]
    _ = ((Finset.Iic m).map e).card := (Finset.card_map e).symm
    _ ≤ _ := Finset.card_le_card fun c hc => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb (Finset.mem_Iic.1 hl)⟩

/-- If the bids of all other rivals are at most `b_m^j`, the `m`-th highest competing bid is
`b_m^j`. -/
theorem competing_eq_of_ne {b : ι → Fin K → ℝ} {i j : ι} (hij : j ≠ i) (hb : Antitone (b j))
    {m : Fin K} (h : ∀ l, l ≠ i → l ≠ j → ∀ k, b l k ≤ b j m) : competing b i m = b j m := by
  have : Nontrivial ι := ⟨j, i, hij⟩
  refine le_antisymm ?_ (le_competing_of_ne hij hb m)
  rw [competing, orderStat_le_iff (by omega)
    ((Nat.succ_le_of_lt m.2).trans (le_card_rivalBids i))]
  let e : Fin K ↪ {l // l ≠ i} × Fin K :=
    ⟨fun l => (⟨j, hij⟩, l), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  refine Nat.lt_succ_of_le ?_
  calc _ ≤ ((Finset.Iio m).map e).card := Finset.card_le_card fun c hc => by
        have hc' := (Finset.mem_filter.1 hc).2
        have hj : (c.1 : ι) = j := by
          by_contra h'
          exact absurd hc' (not_lt.2 (h c.1 c.1.2 h' c.2))
        refine Finset.mem_map.2 ⟨c.2, Finset.mem_Iio.2 ?_, Prod.ext (Subtype.ext hj.symm) rfl⟩
        rw [hj] at hc'
        exact not_le.1 fun h' => absurd hc' (not_lt.2 (hb h'))
    _ = m := by rw [Finset.card_map, Fin.card_Iio]

variable [Nontrivial ι]

/-- If bidder `i`'s bid for the `k`-th unit does not exceed the bid to be defeated, ties can be
broken so that he does not get this unit. -/
theorem exists_isWinning_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι} {k : Fin K}
    (h : b i k ≤ competing b i (Fin.rev k)) : ∃ S, IsWinning b S ∧ units S i ≤ k := by
  obtain ⟨S, hS⟩ := exists_isWinning b
  by_cases hu : units S i ≤ k
  · exact ⟨S, hS, hu⟩
  · have heq := le_antisymm h (hS.competing_le hb (not_le.1 hu))
    have h1 : ∀ l : Fin K, (l : ℕ) < k → competing b i (Fin.rev l) ≤ b i l := fun l hl => by
      have h2 := competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 hl.le))
      have h3 := hb i (Fin.le_def.2 hl.le)
      linarith
    have h4 : ∀ l : Fin K, (k : ℕ) ≤ l → b i l ≤ competing b i (Fin.rev l) := fun l hl => by
      have h2 := competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 hl))
      have h3 := hb i (Fin.le_def.2 hl)
      linarith
    obtain ⟨T, hT, hTu⟩ := exists_isWinning_units b hb i k.2.le h1 h4
    exact ⟨T, hT, hTu.le⟩

/-- **p. 189** (Krishna): suppose the allocation at `x` is efficient. If bidder `i`'s value for the
`k`-th unit exceeds the value to be defeated, his bid for it exceeds the bid to be defeated. -/
theorem EfficientAt.marginal {β : ι → (Fin K → ℝ) → Fin K → ℝ} {x : ι → Fin K → ℝ}
    (h : EfficientAt β x) (hx : ∀ j, Antitone (x j)) (h0 : ∀ j k, 0 ≤ x j k)
    (hb : ∀ j, Antitone (β j (x j))) {i : ι} {k : Fin K}
    (hk : competing x i (Fin.rev k) < x i k) :
    competing (fun j => β j (x j)) i (Fin.rev k) < β i (x i) k := by
  by_contra hle
  obtain ⟨S, hS, hu⟩ := exists_isWinning_le hb (not_lt.1 hle)
  obtain ⟨T, hT, hTu⟩ := (isEfficientAlloc_iff hx h0 _).1 (h S hS)
  have h1 := hT.le_competing hx (i := i) (k := k) (by rw [hTu]; exact hu)
  linarith

/-! ### Efficiency at all values -/

variable {ω : ℝ} {β : ι → (Fin K → ℝ) → Fin K → ℝ}

theorem const_mem_valueSet {t : ℝ} (h0 : 0 ≤ t) (hω : t ≤ ω) :
    (fun _ => t : Fin K → ℝ) ∈ valueSet ω K := ⟨fun _ _ _ => le_rfl, fun _ => ⟨h0, hω⟩⟩

/-- Two different bidders and two units of which only one can be won in the end. -/
theorem efficient_step (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) {i j : ι} (hij : i ≠ j)
    {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K) {k : Fin K}
    (hk : y (Fin.rev k) < x k) : β j y (Fin.rev k) < β i x k := by
  have hω : 0 ≤ ω := (hx.2 k).1.trans (hx.2 k).2
  -- all other bidders have the value `0`
  set z : ι → Fin K → ℝ := fun l => if l = i then x else if l = j then y else fun _ => 0 with hz
  have hzi : z i = x := by simp [hz]
  have hzj : z j = y := by simp [hz, hij.symm]
  have hzl : ∀ l, l ≠ i → l ≠ j → z l = fun _ => 0 := fun l h1 h2 => by simp [hz, h1, h2]
  have hzm : ∀ l, z l ∈ valueSet ω K := fun l => by
    by_cases h1 : l = i
    · rw [h1, hzi]; exact hx
    · by_cases h2 : l = j
      · rw [h2, hzj]; exact hy
      · rw [hzl l h1 h2]; exact const_mem_valueSet le_rfl hω
  have h1 : competing z i (Fin.rev k) = y (Fin.rev k) := by
    rw [competing_eq_of_ne hij.symm (hzm j).1 fun l h1 h2 m => ?_, hzj]
    rw [hzl l h1 h2, hzj]
    exact (hy.2 _).1
  have h2 := (h z hzm).marginal (fun l => (hzm l).1) (fun l m => ((hzm l).2 m).1)
    (fun l => hβ l _ (hzm l)) (i := i) (k := k) (by rw [h1, hzi]; exact hk)
  rw [hzi] at h2
  refine lt_of_le_of_lt ?_ h2
  have h3 := le_competing_of_ne (b := fun l => β l (z l)) (i := i) hij.symm (hβ j _ (hzm j))
    (Fin.rev k)
  rwa [hzj] at h3

/-- Efficiency at all values implies that higher values lead to higher bids, for all bidders, units
and value vectors. -/
theorem efficient_lt (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) {i j : ι}
    {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K) {k l : Fin K}
    (hkl : y l < x k) : β j y l < β i x k := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  set first : Fin K := ⟨0, hK⟩ with hfirst
  have hfl : Fin.rev (Fin.rev first) = first := Fin.rev_rev _
  have hle : ∀ m : Fin K, first ≤ m := fun m => Fin.le_def.2 (Nat.zero_le _)
  have hge : ∀ m : Fin K, m ≤ Fin.rev first := fun m => by
    rw [← Fin.rev_rev m]; exact Fin.rev_le_rev.2 (hle _)
  -- constant vectors
  have hcm : ∀ {t}, y l < t → t < x k → (fun _ => t : Fin K → ℝ) ∈ valueSet ω K :=
    fun h1 h2 => const_mem_valueSet ((hy.2 l).1.trans h1.le) (h2.le.trans (hx.2 k).2)
  have hstep : ∀ {a b : ι} {s t : ℝ}, a ≠ b → y l < s → s < t → t < x k →
      β b (fun _ => s) first < β a (fun _ => t) (Fin.rev first) :=
    fun hab h1 h2 h3 => by
      have := efficient_step hβ h hab (hcm (h1.trans h2) h3) (hcm h1 (h2.trans h3))
        (k := Fin.rev first) h2
      rwa [hfl] at this
  have hconst : ∀ (a b : ι) {s t : ℝ}, y l < s → s < t → t < x k →
      β b (fun _ => s) first < β a (fun _ => t) (Fin.rev first) := by
    intro a b s t h1 h2 h3
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc⟩ := exists_ne a
      obtain ⟨u, hu1, hu2⟩ := exists_between h2
      have hu := hcm (h1.trans hu1) (hu2.trans h3)
      exact ((hstep hc h1 hu1 (hu2.trans h3)).trans_le (hβ c _ hu (hle _))).trans
        (hstep hc.symm (h1.trans hu1) hu2 h3)
    · exact hstep hab h1 h2 h3
  obtain ⟨s, hs1, hs2⟩ := exists_between hkl
  obtain ⟨t, ht1, ht2⟩ := exists_between hs2
  obtain ⟨a, ha⟩ := exists_ne i
  obtain ⟨b, hb⟩ := exists_ne j
  have hs := hcm hs1 hs2
  have ht := hcm (hs1.trans ht1) ht2
  have h1 : β a (fun _ => t) (Fin.rev k) < β i x k := efficient_step hβ h ha.symm hx ht ht2
  have h2 : β j y l < β b (fun _ => s) (Fin.rev l) := by
    have := efficient_step hβ h hb hs hy (k := Fin.rev l) (by rw [Fin.rev_rev]; exact hs1)
    rwa [Fin.rev_rev] at this
  calc β j y l < β b (fun _ => s) (Fin.rev l) := h2
    _ ≤ β b (fun _ => s) first := hβ b _ hs (hle _)
    _ < β a (fun _ => t) (Fin.rev first) := hconst a b hs1 ht1 ht2
    _ ≤ β a (fun _ => t) (Fin.rev k) := hβ a _ ht (hge _)
    _ < β i x k := h1

omit [Nontrivial ι] in
/-- If higher values lead to higher bids at the values `x`, the allocation at `x` is efficient. -/
theorem efficientAt_of_lt {x : ι → Fin K → ℝ} (hx : ∀ i, x i ∈ valueSet ω K)
    (h : ∀ i j k l, x j l < x i k → β j (x j) l < β i (x i) k) : EfficientAt β x := fun _ hS =>
  IsWinning.isEfficientAlloc (fun i => (hx i).1) (fun i k => ((hx i).2 k).1)
    ⟨hS.card, fun s hs t ht => not_lt.1 fun h' =>
      absurd (hS.le s hs t ht) (not_le.2 (h t.1 s.1 t.2 s.2 h'))⟩

/-- **Equation (13.4)** (Krishna, p. 189), corrected: a profile of strategies leads to an efficient
allocation for every realization of the values if and only if, for all bidders and all units, higher
values lead to higher bids. The text has "`x_k > y_l` if and only if `β_k(x) > β_l(y)`", but for
`x_k = y_l` efficiency does not require equal bids; see `equation_13_4_printed_false`. -/
theorem equation_13_4 (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x)) :
    (∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) ↔
      ∀ i j, ∀ x ∈ valueSet ω K, ∀ y ∈ valueSet ω K, ∀ k l, y l < x k → β j y l < β i x k :=
  ⟨fun h _ _ _ hx _ hy _ _ hkl => efficient_lt hβ h hx hy hkl,
    fun h x hx => efficientAt_of_lt hx fun i j k l => h i j (x i) (hx i) (x j) (hx j) k l⟩

/-! ### Proposition 13.3 -/

omit [Nontrivial ι] in
/-- **Proposition 13.3, "if"** (Krishna, p. 190): if values are mapped into bids by one strictly
increasing function `φ`, the allocation is efficient for every realization of the values. -/
theorem proposition_13_3_if {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Icc 0 ω))
    (h : ∀ i, ∀ x ∈ valueSet ω K, ∀ k, β i x k = φ (x k)) {x : ι → Fin K → ℝ}
    (hx : ∀ i, x i ∈ valueSet ω K) : EfficientAt β x :=
  efficientAt_of_lt hx fun i j k l hkl => by
    rw [h i _ (hx i), h j _ (hx j)]
    exact hφ ((hx j).2 l) ((hx i).2 k) hkl

/-- **Proposition 13.3, "only if"** (Krishna, p. 190), corrected: if the allocation is efficient for
every realization of the values, there is a strictly increasing function `φ` such that
`β^i_k(x) = φ(x_k)` for all bidders and units, except possibly when `x_k` is in a fixed countable
set (the points at which `φ` jumps). At these points the bids may depend on the bidder, the unit and
the other values; see `proposition_13_3_printed_false`. -/
theorem proposition_13_3_countable (hω : 0 ≤ ω) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Icc 0 ω) ∧ ∃ D : Set ℝ, D.Countable ∧
      ∀ i, ∀ x ∈ valueSet ω K, ∀ k, x k ∉ D → β i x k = φ (x k) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    exact ⟨id, strictMono_id.strictMonoOn _, ∅, Set.countable_empty, fun _ _ _ k => k.elim0⟩
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  set φ : ℝ → ℝ := fun t => β i₀ (fun _ => t) ⟨0, hK⟩ with hφ
  have hlt : ∀ (i j : ι) {x y : Fin K → ℝ}, x ∈ valueSet ω K → y ∈ valueSet ω K →
      ∀ {k l : Fin K}, y l < x k → β j y l < β i x k :=
    fun i j _ _ hx hy _ _ hkl => efficient_lt hβ h hx hy hkl
  have hmono : StrictMonoOn φ (Set.Icc 0 ω) := fun s hs t ht hst =>
    hlt i₀ i₀ (const_mem_valueSet ht.1 ht.2) (const_mem_valueSet hs.1 hs.2) hst
  -- the monotone extension of `φ` to the real line
  set ψ : ℝ → ℝ := fun t => φ (max 0 (min ω t)) with hψ
  have hmem : ∀ t, max 0 (min ω t) ∈ Set.Icc 0 ω := fun t =>
    ⟨le_max_left _ _, max_le hω (min_le_left _ _)⟩
  have hψm : Monotone ψ := fun s t hst => hmono.monotoneOn (hmem s) (hmem t)
    (max_le_max le_rfl (min_le_min le_rfl hst))
  have hψeq : ∀ t ∈ Set.Icc 0 ω, ψ t = φ t := fun t ht => by
    simp only [hψ, min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨φ, hmono, {t | ¬ ContinuousAt ψ t} ∪ {0, ω},
    hψm.countable_not_continuousAt.union (Set.toFinite _).countable, fun i x hx k hk => ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    not_not] at hk
  obtain ⟨hcont, h0, h1⟩ := hk
  have hx0 : 0 < x k := lt_of_le_of_ne (hx.2 k).1 (Ne.symm h0)
  have hx1 : x k < ω := lt_of_le_of_ne (hx.2 k).2 h1
  rw [← hψeq _ (hx.2 k)]
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (x k)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hx1] with t ht
    rw [hψeq t ⟨(hx0.trans ht.1).le, ht.2.le⟩]
    exact (hlt i₀ i (const_mem_valueSet (hx0.trans ht.1).le ht.2.le) hx ht.1).le
  · refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (x k)))) ?_
    filter_upwards [Ioo_mem_nhdsLT hx0] with t ht
    rw [hψeq t ⟨ht.1.le, (ht.2.trans hx1).le⟩]
    exact (hlt i i₀ hx (const_mem_valueSet ht.1.le (ht.2.trans hx1).le) ht.2).le

/-- Moving a value vector towards a constant vector stays in the set of value vectors. -/
theorem towards_const_mem {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 ω) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun k => (1 - t) * x k + t * s) ∈ valueSet ω K := by
  refine ⟨fun k l hkl => ?_, fun k => ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (hx.1 hkl) (sub_nonneg.2 ht.2)
    simp only
    linarith
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hx.2 k).1) (mul_nonneg ht.1 hs.1)
  · have h1 := mul_le_mul_of_nonneg_left (hx.2 k).2 (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left hs.2 ht.1
    linarith

omit [DecidableEq ι] in
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- For a continuous strategy the bid at `x` is the limit of the bids at vectors moved slightly
towards a constant vector. -/
theorem tendsto_towards_const (hc : ∀ i, ContinuousOn (β i) (valueSet ω K)) (i : ι)
    {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s : ℝ} (hs : s ∈ Set.Icc 0 ω) (k : Fin K) :
    Filter.Tendsto (fun t : ℝ => β i (fun k => (1 - t) * x k + t * s) k)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (β i x k)) := by
  classical
  have h1 : Continuous fun t : ℝ => fun k : Fin K => (1 - t) * x k + t * s := by fun_prop
  have h2 : Filter.Tendsto (fun t : ℝ => fun k : Fin K => (1 - t) * x k + t * s)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin x (valueSet ω K)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact towards_const_mem hx hs ⟨ht.1.le, ht.2.le⟩
  exact ((continuous_apply k).tendsto _).comp ((hc i x hx).tendsto.comp h2)

/-- **Proposition 13.3** (Krishna, p. 190) for **continuous** strategies: the allocation is
efficient for every realization of the values if and only if the strategies are separable and
symmetric across bidders and objects, that is, there is a strictly increasing function `φ` with
`β^i_k(x) = φ(x_k)`. -/
theorem proposition_13_3_continuous (hω : 0 < ω)
    (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (hc : ∀ i, ContinuousOn (β i) (valueSet ω K)) :
    (∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) ↔
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Icc 0 ω) ∧
        ∀ i, ∀ x ∈ valueSet ω K, ∀ k, β i x k = φ (x k) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      exact ⟨id, strictMono_id.strictMonoOn _, fun _ _ _ k => k.elim0⟩
    have hlt : ∀ (i j : ι) {x y : Fin K → ℝ}, x ∈ valueSet ω K → y ∈ valueSet ω K →
        ∀ {k l : Fin K}, y l < x k → β j y l < β i x k :=
      fun i j _ _ hx hy _ _ hkl => efficient_lt hβ h hx hy hkl
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]
      infer_instance
    have key : ∀ i j, ∀ x ∈ valueSet ω K, ∀ y ∈ valueSet ω K, ∀ k l, x k = y l →
        β i x k ≤ β j y l := by
      intro i j x hx y hy k l hkl
      rcases (hy.2 l).2.eq_or_lt with h1 | h1
      · -- lower the values `x`
        refine le_of_tendsto (tendsto_towards_const hc i hx ⟨le_rfl, hω.le⟩ k) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine (hlt j i hy (towards_const_mem hx ⟨le_rfl, hω.le⟩ ⟨ht.1.le, ht.2.le⟩) ?_).le
        rw [hkl, h1]
        nlinarith [mul_pos ht.1 hω]
      · -- raise the values `y`
        refine ge_of_tendsto (tendsto_towards_const hc j hy ⟨hω.le, le_rfl⟩ l) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine (hlt j i (towards_const_mem hy ⟨hω.le, le_rfl⟩ ⟨ht.1.le, ht.2.le⟩) hx ?_).le
        rw [hkl]
        nlinarith [mul_pos ht.1 (sub_pos.2 h1)]
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance
    refine ⟨fun t => β i₀ (fun _ => t) ⟨0, hK⟩, fun s hs t ht hst =>
      hlt i₀ i₀ (const_mem_valueSet ht.1 ht.2) (const_mem_valueSet hs.1 hs.2) hst,
      fun i x hx k => ?_⟩
    have hm := const_mem_valueSet (K := K) (hx.2 k).1 (hx.2 k).2
    exact le_antisymm (key i i₀ x hx _ hm k _ rfl) (key i₀ i _ hm x hx _ k rfl)
  · rintro ⟨φ, hφ, h⟩ x hx
    exact proposition_13_3_if hφ h hx

omit [Nontrivial ι] in
/-- **p. 190** (Krishna): in the Vickrey auction bids equal values, so values are mapped into bids
by the identity function, and the allocation is efficient. -/
theorem claim_13_vickrey_identity {x : ι → Fin K → ℝ} (hx : ∀ i, x i ∈ valueSet ω K) :
    EfficientAt (fun _ : ι => fun y => y) x :=
  proposition_13_3_if (φ := id) (strictMono_id.strictMonoOn _) (fun _ _ _ _ => rfl) hx

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An efficient equilibrium that is not separable

Krishna, *Auction Theory*, Proposition 13.3 (p. 190): "An equilibrium of a standard auction is
efficient if and only if the bidding strategies are separable and symmetric across both bidders and
objects."

As printed "only if" is false. In the *kinked Vickrey auction* the `K` highest bids win, and the
price of a unit is `ρ(c)` instead of the bid `c` to be defeated, where `ρ` is constant on `[1, 2]`.
A bidder whose value is `1` is indifferent between all bids in `[1, 2]`. In the equilibrium
`kinkBid` the bid for the first unit then depends on the value of the *second* unit. Still the
allocation is efficient for every realization of the values:
`proposition_13_3_printed_false`. The exceptional values are those in the countable set of
`proposition_13_3_countable`; here it is `{1}`.

`claim_13_weakly_increasing_false`: in "increasing function" the word must be read strictly.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The auction -/

/-- The price of a unit if the bid to be defeated is `c`: it is constant for `c ∈ [1, 2]`. -/
noncomputable def kinkPrice (c : ℝ) : ℝ := max (min c 1) (c - 1)

theorem kinkPrice_mono : Monotone kinkPrice := fun _ _ h =>
  max_le_max (min_le_min_right 1 h) (sub_le_sub_right h 1)

theorem measurable_kinkPrice : Measurable kinkPrice :=
  (measurable_id.min measurable_const).max (measurable_id.sub_const 1)

theorem kinkPrice_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ kinkPrice c :=
  le_max_of_le_left (le_min h zero_le_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The **kinked Vickrey auction**, a standard auction: the price of the `k`-th unit is `ρ(c)`,
where `c` is the bid to be defeated for this unit. -/
noncomputable def kinkedVickrey (K : ℕ) : MultiunitFormat ι K where
  pay b i n := totalValue (fun k => kinkPrice (competing b i (Fin.rev k))) n

theorem kinkedVickrey_isMeasurable {K : ℕ} : (kinkedVickrey ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_iff.2 fun k =>
    measurable_kinkPrice.comp (measurable_competing i (Fin.rev k)))

variable [Nontrivial ι] {K : ℕ}

/-- Every bid vector `b_i` with `ρ(b_k) = x_k` wins exactly units on which something is to be
gained. So it is optimal whatever the others bid. -/
theorem kinked_optimal {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι} {x : Fin K → ℝ}
    (hx : ∀ k, kinkPrice (b i k) = x k) (m : ℕ) :
    totalValue (fun k => x k - kinkPrice (competing b i (Fin.rev k))) m ≤
      (kinkedVickrey ι K).payoff b i (totalValue x) := by
  refine le_tieAverage fun S hS => ?_
  change _ ≤ _ - totalValue _ _
  rw [totalValue_sub_totalValue]
  refine totalValue_le_of_sign (fun k hk => ?_) (fun k hk => ?_) m
  · rw [← hx k]
    exact sub_nonneg.2 (kinkPrice_mono (hS.competing_le hb hk))
  · rw [← hx k]
    exact sub_nonpos.2 (kinkPrice_mono (hS.le_competing hb hk))

/-! ### The strategy -/

/-- The bid for a unit of value `t ≠ 1`. -/
noncomputable def kinkUnitBid (t : ℝ) : ℝ := if t ≤ 1 then t else t + 1

/-- The strategy for two units. If the first unit has the value `1`, the bid for it is `1 + x_2`. -/
noncomputable def kinkBid (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0), kinkUnitBid (x 1)]

/-- The bids for the possible values of a unit. -/
theorem kinkBid_spec {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) :
    (x k < 1 → kinkBid x k = x k) ∧ (x k = 1 → 1 ≤ kinkBid x k ∧ kinkBid x k ≤ 2) ∧
      (1 < x k → kinkBid x k = x k + 1) := by
  have h10 : x 1 ≤ x 0 := hx.1 (by decide)
  have h1 := (hx.2 1).1
  fin_cases k
  · change (x 0 < 1 → (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) = x 0) ∧
      (x 0 = 1 → 1 ≤ (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) ∧
        (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) ≤ 2) ∧
      (1 < x 0 → (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) = x 0 + 1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h.ne), kinkUnitBid,
        ite_eq_left_of_eq_true _ _ (eq_true h.le)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      constructor <;> linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h.ne'), kinkUnitBid,
        ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 h))]
  · change (x 1 < 1 → kinkUnitBid (x 1) = x 1) ∧
      (x 1 = 1 → 1 ≤ kinkUnitBid (x 1) ∧ kinkUnitBid (x 1) ≤ 2) ∧
        (1 < x 1 → kinkUnitBid (x 1) = x 1 + 1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [kinkUnitBid, ite_eq_left_of_eq_true _ _ (eq_true h.le)]
    · rw [kinkUnitBid, ite_eq_left_of_eq_true _ _ (eq_true h.le), h]
      norm_num
    · rw [kinkUnitBid, ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 h))]

/-- Higher values lead to higher bids. -/
theorem kinkBid_lt {x y : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (hy : y ∈ valueSet 2 2) {k l : Fin 2}
    (h : y l < x k) : kinkBid y l < kinkBid x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  obtain ⟨b1, b2, b3⟩ := kinkBid_spec hy l
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1, b1 (h.trans h1)]; exact h
  · rw [b1 (h1 ▸ h)]
    exact (h1 ▸ h : y l < 1).trans_le (a2 h1).1
  · rw [a3 h1]
    rcases lt_trichotomy (y l) 1 with h2 | h2 | h2
    · rw [b1 h2]; linarith
    · linarith [(b2 h2).2]
    · rw [b3 h2]; linarith

theorem kinkPrice_kinkBid {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) :
    kinkPrice (kinkBid x k) = x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1, kinkPrice, min_eq_left h1.le]
    exact max_eq_left (by linarith)
  · rw [h1, kinkPrice, min_eq_right (a2 h1).1]
    exact max_eq_left (by linarith [(a2 h1).2])
  · rw [a3 h1, kinkPrice, min_eq_right (by linarith)]
    rw [add_sub_cancel_right]
    exact max_eq_right h1.le

theorem kinkBid_antitone {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) : Antitone (kinkBid x) := by
  refine Fin.antitone_iff_succ_le.2 fun k => ?_
  fin_cases k
  change kinkBid x 1 ≤ kinkBid x 0
  have h10 : x 1 ≤ x 0 := hx.1 (by decide)
  rcases h10.lt_or_eq with h | h
  · exact (kinkBid_lt hx hx h).le
  · obtain ⟨a1, -, a3⟩ := kinkBid_spec hx 0
    obtain ⟨b1, -, b3⟩ := kinkBid_spec hx 1
    rcases lt_trichotomy (x 0) 1 with h1 | h1 | h1
    · rw [a1 h1, b1 (h ▸ h1)]; exact h10
    · have h2 : x 1 = 1 := h.trans h1
      change kinkUnitBid (x 1) ≤ if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), h2, kinkUnitBid,
        ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
      norm_num
    · rw [a3 h1, b3 (h ▸ h1)]; linarith

theorem kinkBid_nonneg {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) : 0 ≤ kinkBid x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  have h0 := (hx.2 k).1
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1]; exact h0
  · linarith [(a2 h1).1]
  · rw [a3 h1]; linarith

theorem measurable_kinkBid : Measurable kinkBid := by
  have hu : Measurable kinkUnitBid :=
    Measurable.ite measurableSet_Iic measurable_id (measurable_id.add_const 1)
  refine measurable_pi_iff.2 fun k => ?_
  fin_cases k
  · exact Measurable.ite ((measurableSet_singleton 1).preimage (measurable_pi_apply 0))
      ((measurable_pi_apply 1).const_add 1) (hu.comp (measurable_pi_apply 0))
  · exact hu.comp (measurable_pi_apply 1)

/-- The strategy `kinkBid` in the game with signals in `X`. -/
noncomputable def kinkStrategy (x : valueSet 2 2) : BidVec 2 :=
  ⟨kinkBid x.1, kinkBid_antitone x.2, kinkBid_nonneg x.2⟩

/-- The profile `kinkStrategy` is an ex post equilibrium of the kinked Vickrey auction for two
units, for any number of bidders and any joint distribution of the values. -/
theorem kinkStrategy_isExPost (S : SignalStructure fun _ : ι => valueSet 2 2) :
    ((kinkedVickrey ι 2).privateGame S fun _ => valueBid).IsExPost fun _ => kinkStrategy := by
  have hbid : Measurable fun x : ι → valueSet 2 2 => fun j => kinkBid (x j).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_kinkBid.comp (measurable_subtype_coe.comp (measurable_pi_apply j))
  have hopt : ∀ i, ((kinkedVickrey ι 2).privateGame S fun _ => valueBid).IsAlwaysOptimal i
      kinkStrategy := by
    intro i x a b
    change (kinkedVickrey ι 2).payoff (fun j => (Function.update a i b j).1) i _ ≤
      (kinkedVickrey ι 2).payoff (fun j => (Function.update a i (kinkStrategy (x i)) j).1) i _
    set c : ι → Fin 2 → ℝ := fun j => (Function.update a i (kinkStrategy (x i)) j).1 with hc
    have hci : c i = kinkBid (x i).1 := by simp [hc, kinkStrategy]
    have hcomp : competing (fun j => (Function.update a i b j).1) i = competing c i :=
      competing_congr fun j hj => by simp [hc, hj]
    refine tieAverage_le fun T _ => ?_
    change _ - totalValue _ _ ≤ _
    rw [hcomp]
    refine (totalValue_sub_totalValue _ _ _).trans_le ?_
    exact kinked_optimal (fun j => (Function.update a i (kinkStrategy (x i)) j).2.1)
      (fun k => by
        change kinkPrice (c i k) = _
        rw [hci]
        exact kinkPrice_kinkBid (x i).2 k) _
  refine noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal hopt) (fun i => ?_)
    (fun i x => ?_) (C := fun _ t => totalValue t.1 2) fun i x => ?_
  · exact kinkedVickrey_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp
        (measurable_subtype_coe.comp (measurable_valueBid.comp (measurable_pi_apply i)))
  · have h := kinked_optimal (b := fun j => kinkBid (x j).1) (fun j => kinkBid_antitone (x j).2)
      (i := i) (fun k => kinkPrice_kinkBid (x i).2 k) 0
    rwa [totalValue_zero] at h
  · refine tieAverage_le fun T _ => ?_
    have h1 : 0 ≤ (kinkedVickrey ι 2).pay (fun j => kinkBid (x j).1) i (units T i) :=
      totalValue_nonneg (fun k => kinkPrice_nonneg
        (competing_nonneg (fun j => kinkBid_nonneg (x j).2) i _)) _
    have h2 : totalValue (x i).1 (units T i) ≤ totalValue (x i).1 2 :=
      Finset.sum_le_sum fun k _ => by
        have := ((x i).2.2 k).1
        split_ifs <;> first | exact le_rfl | exact this | exact absurd k.2 ‹_›
    change totalValue (x i).1 _ - (kinkedVickrey ι 2).pay (fun j => kinkBid (x j).1) i _ ≤ _
    linarith

omit [Nontrivial ι] in
/-- The strategy profile is efficient for every realization of the values. -/
theorem kinkBid_efficient {x : ι → Fin 2 → ℝ} (hx : ∀ i, x i ∈ valueSet 2 2) :
    EfficientAt (fun _ : ι => kinkBid) x :=
  efficientAt_of_lt hx fun i j _ _ h => kinkBid_lt (hx i) (hx j) h

theorem pair_mem_valueSet {a b : ℝ} (h0 : 0 ≤ b) (hab : b ≤ a) (h2 : a ≤ 2) :
    (![a, b] : Fin 2 → ℝ) ∈ valueSet 2 2 := by
  refine ⟨Fin.antitone_iff_succ_le.2 fun k => ?_, fun k => ?_⟩
  · fin_cases k; exact hab
  · fin_cases k
    · exact ⟨h0.trans hab, h2⟩
    · exact ⟨h0, hab.trans h2⟩

/-- With the values `(1, a)`, `a ≤ 1`, the bid for the first unit is `1 + a`. -/
theorem kinkBid_one (a : ℝ) : kinkBid ![1, a] 0 = 1 + a := by
  simp [kinkBid]

/-- **Proposition 13.3** (Krishna, p. 190), as printed, is **false**: there are a standard auction
and an equilibrium of it (even an ex post equilibrium, for every joint distribution of the values)
that allocates efficiently for every realization of the values, although the strategies are not
separable: there is no function `φ` at all with `β^i_k(x) = φ(x_k)`. -/
theorem proposition_13_3_printed_false (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ (A : MultiunitFormat ι 2) (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (β' : valueSet 2 2 → BidVec 2),
      (∀ x, (β' x).1 = β x) ∧
      (∀ S : SignalStructure fun _ : ι => valueSet 2 2,
        (A.privateGame S fun _ => valueBid).IsExPost fun _ => β') ∧
      (∀ x : ι → Fin 2 → ℝ, (∀ i, x i ∈ valueSet 2 2) → EfficientAt (fun _ : ι => β) x) ∧
      ¬ ∃ φ : ℝ → ℝ, ∀ x ∈ valueSet 2 2, ∀ k, β x k = φ (x k) := by
  refine ⟨kinkedVickrey ι 2, kinkBid, kinkStrategy, fun x => rfl, kinkStrategy_isExPost,
    fun x hx => kinkBid_efficient hx, ?_⟩
  rintro ⟨φ, hφ⟩
  have h1 := hφ ![1, 0] (pair_mem_valueSet le_rfl zero_le_one one_le_two) 0
  have h2 := hφ ![1, 1] (pair_mem_valueSet zero_le_one le_rfl one_le_two) 0
  rw [kinkBid_one] at h1 h2
  have h3 : (1 : ℝ) + 0 = 1 + 1 := h1.trans h2.symm
  norm_num at h3

/-- **Equation (13.4)** (Krishna, p. 189), as printed, is not necessary for efficiency: the strategy
`kinkBid` always allocates efficiently, but two units of the same value get different bids, so
"`x_k > y_l` if and only if `β_k(x) > β_l(y)`" fails. -/
theorem equation_13_4_printed_false (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (∀ x : ι → Fin 2 → ℝ, (∀ i, x i ∈ valueSet 2 2) → EfficientAt (fun _ : ι => kinkBid) x) ∧
      ¬ ∀ x ∈ valueSet 2 2, ∀ y ∈ valueSet 2 2, ∀ k l : Fin 2,
        (y l < x k ↔ kinkBid y l < kinkBid x k) := by
  refine ⟨fun x hx => kinkBid_efficient hx, fun h => ?_⟩
  have h1 := (h ![1, 1] (pair_mem_valueSet zero_le_one le_rfl one_le_two) ![1, 0]
    (pair_mem_valueSet le_rfl zero_le_one one_le_two) 0 0).2
      (by rw [kinkBid_one, kinkBid_one]; norm_num)
  exact lt_irrefl _ h1

/-- In Proposition 13.3 "increasing" has to be read as *strictly* increasing: if all bids are `0`, a
bidder with the values `(0, 0)` can win both units against a bidder with the values `(1, 1)`. -/
theorem claim_13_weakly_increasing_false :
    Monotone (fun _ : ℝ => (0 : ℝ)) ∧
      ¬ EfficientAt (fun _ : Fin 2 => fun (y : Fin 2 → ℝ) k => (fun _ : ℝ => (0 : ℝ)) (y k))
        ![![1, 1], ![0, 0]] := by
  refine ⟨monotone_const, fun h => ?_⟩
  have h1 := h {(1, 0), (1, 1)} ⟨by decide, fun _ _ _ _ => le_rfl⟩
  have h2 := h1.opt ![2, 0] (by simp)
  have h3 : units ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) = ![0, 2] := by decide
  rw [h3] at h2
  simp [allocWelfare, totalValue, Fin.sum_univ_two] at h2
  norm_num at h2

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 13.3 with probability one

Krishna, *Auction Theory*, Proposition 13.3 (p. 190).

The strategies of an equilibrium are determined by the distribution of values only up to sets of
probability zero, so the natural reading of "efficient" is: efficient with probability one. Then the
proposition is true without further assumptions. `proposition_13_3`: if the value vectors are
independent and their distributions have densities with full support on `X`, then for arbitrary
strategies with decreasing bids the allocation is efficient with probability one if and only if
there is one strictly increasing function `φ` with `β^i_k(x^i) = φ(x_k^i)` with probability one, for
all bidders `i` and units `k`. The bidders may have different distributions, and the strategies
need not be measurable.

The proof follows the text: a bid that depended on something else would lead to an inefficient
allocation with positive probability. The full support is used to find, with positive probability,
rivals whose values are all close to a given number.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### Replacing one component of a random profile -/

/-- If component `i` of an independent profile is replaced by an independent draw from the same
distribution, the law of the profile does not change. -/
theorem measurePreserving_redraw {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i : ι) :
    MeasurePreserving (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h2, h3⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h3 j
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- What holds for almost all profiles holds for almost all profiles with almost any given component
`i`. -/
theorem ae_redraw {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i : ι) {Q : (∀ j, X j) → Prop}
    (h : ∀ᵐ w ∂(Measure.pi μ), Q w) :
    ∀ᵐ x ∂(μ i), ∀ᵐ w ∂(Measure.pi μ), Q (Function.update w i x) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_redraw μ hμ i).quasiMeasurePreserving.ae h)

/-! ### Vectors with components in an interval -/

variable {ω : ℝ} {μ : ι → Measure (Fin K → ℝ)}

/-- Almost surely all components of the value vector avoid a given countable set. -/
theorem IsValueLaw.ae_notMem {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {D : Set ℝ}
    (hD : D.Countable) : ∀ᵐ x ∂ν, ∀ k, x k ∉ D := by
  refine ae_all_iff.2 fun k => ?_
  have h1 : ∀ᵐ x ∂ν, ∀ d ∈ D, x k ≠ d := by
    refine (ae_ball_iff hD).2 fun d _ => ?_
    refine hν.ac.ae_le ?_
    have h2 : (volume : Measure (Fin K → ℝ)) {x | x k = d} = 0 := by
      rw [volume_pi]
      exact Measure.pi_hyperplane (fun _ : Fin K => (volume : Measure ℝ)) k d
    exact compl_mem_ae_iff.2 h2
  filter_upwards [h1] with x hx h
  exact hx _ h rfl

/-- Almost surely all components of the value vector are in `(0, ω)`. -/
theorem IsValueLaw.ae_mem_Ioo {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) :
    ∀ᵐ x ∂ν, x ∈ valueSet ω K ∧ ∀ k, x k ∈ Set.Ioo 0 ω := by
  filter_upwards [hν.mem, hν.ae_notMem (Set.toFinite {0, ω}).countable] with x hx h
  refine ⟨hx, fun k => ?_⟩
  have h1 := h k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
  exact ⟨lt_of_le_of_ne (hx.2 k).1 (Ne.symm h1.1), lt_of_le_of_ne (hx.2 k).2 h1.2⟩

theorem isOpen_between (s t : ℝ) : IsOpen {z : Fin K → ℝ | ∀ k, z k ∈ Set.Ioo s t} := by
  have : {z : Fin K → ℝ | ∀ k, z k ∈ Set.Ioo s t} = ⋂ k, (fun z => z k) ⁻¹' Set.Ioo s t := by
    ext z; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply k)

/-- With positive probability all components of the value vector are in `(s, t)`. -/
theorem IsValueLaw.pos_between {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ ω) : 0 < ν {z | ∀ k, z k ∈ Set.Ioo s t} := by
  refine hν.pos _ (isOpen_between s t) ⟨fun _ => (s + t) / 2, fun k => ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · exact const_mem_valueSet (by linarith) (by linarith)

/-- Among almost all value vectors there is one with components in `(s, t)`. -/
theorem IsValueLaw.exists_between {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ ω) {P : (Fin K → ℝ) → Prop} (hP : ∀ᵐ z ∂ν, P z) :
    ∃ z, (∀ k, z k ∈ Set.Ioo s t) ∧ P z := by
  by_contra h
  push Not at h
  exact (hν.pos_between hs hst ht).ne' (measure_mono_null h hP)

/-! ### Good value vectors -/

variable [Nontrivial ι] {β : ι → (Fin K → ℝ) → Fin K → ℝ}

/-- The comparison of two bidders `i ≠ j` for almost all values, as in `efficient_step`: bidders
other than `i` and `j` have low values with positive probability. -/
theorem ae_step (hμ : ∀ i, IsValueLaw ω K (μ i)) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    {i j : ι} (hij : i ≠ j) {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K)
    (hy0 : ∀ k, 0 < y k)
    (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β (Function.update (Function.update w j y) i x))
    {k : Fin K} (hk : y (Fin.rev k) < x k) : β j y (Fin.rev k) < β i x k := by
  have hprob := fun i => (hμ i).prob
  have hmem : ∀ᵐ w ∂(Measure.pi μ), ∀ l, w l ∈ valueSet ω K := ae_all_iff.2 fun l =>
    (measurePreserving_eval μ l).quasiMeasurePreserving.ae (hμ l).mem
  -- rivals with low values
  have hpos : 0 < Measure.pi μ
      (Set.univ.pi fun _ : ι => {z | ∀ m, z m ∈ Set.Ioo 0 (y (Fin.rev k))}) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ =>
      ((hμ l).pos_between le_rfl (hy0 _) (hy.2 _).2).ne')
  obtain ⟨w, hw, hE, hwm⟩ : ∃ w : ι → Fin K → ℝ,
      (w ∈ Set.univ.pi fun _ : ι => {z | ∀ m, z m ∈ Set.Ioo 0 (y (Fin.rev k))}) ∧
        EfficientAt β (Function.update (Function.update w j y) i x) ∧
          ∀ l, w l ∈ valueSet ω K := by
    by_contra h'
    push Not at h'
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h, hmem] with w h1 h2 hw
    obtain ⟨l, hl⟩ := h' w hw h1
    exact hl (h2 l)
  set z := Function.update (Function.update w j y) i x with hz
  have hzi : z i = x := Function.update_self _ _ _
  have hzj : z j = y := by rw [hz, Function.update_of_ne hij.symm, Function.update_self]
  have hzl : ∀ l, l ≠ i → l ≠ j → z l = w l := fun l h1 h2 => by
    rw [hz, Function.update_of_ne h1, Function.update_of_ne h2]
  have hzm : ∀ l, z l ∈ valueSet ω K := fun l => by
    by_cases h1 : l = i
    · rw [h1, hzi]; exact hx
    · by_cases h2 : l = j
      · rw [h2, hzj]; exact hy
      · rw [hzl l h1 h2]; exact hwm l
  have h1 : competing z i (Fin.rev k) = y (Fin.rev k) := by
    rw [competing_eq_of_ne hij.symm (hzm j).1 fun l h1 h2 m => ?_, hzj]
    rw [hzl l h1 h2, hzj]
    exact (Set.mem_univ_pi.1 hw l m).2.le
  have h2 := hE.marginal (fun l => (hzm l).1) (fun l m => ((hzm l).2 m).1)
    (fun l => hβ l _ (hzm l)) (i := i) (k := k) (by rw [h1, hzi]; exact hk)
  rw [hzi] at h2
  refine lt_of_le_of_lt ?_ h2
  have h3 := le_competing_of_ne (b := fun l => β l (z l)) (i := i) hij.symm (hβ j _ (hzm j))
    (Fin.rev k)
  rwa [hzj] at h3

variable (ω μ β) in
/-- A value vector `x` of bidder `i` is **good** if its components are in `(0, ω)` and the
comparisons with almost all value vectors of every other bidder are as efficiency requires. -/
def IsGoodValue (i : ι) (x : Fin K → ℝ) : Prop :=
  (x ∈ valueSet ω K ∧ ∀ k, x k ∈ Set.Ioo 0 ω) ∧ ∀ j, j ≠ i →
    (∀ᵐ y ∂(μ j), ∀ k, y (Fin.rev k) < x k → β j y (Fin.rev k) < β i x k) ∧
      ∀ᵐ y ∂(μ j), ∀ k, x (Fin.rev k) < y k → β i x (Fin.rev k) < β j y k

/-- Almost all value vectors are good. -/
theorem ae_isGoodValue (hμ : ∀ i, IsValueLaw ω K (μ i))
    (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β w) (i : ι) : ∀ᵐ x ∂(μ i), IsGoodValue ω μ β i x := by
  have hprob := fun i => (hμ i).prob
  have h1 : ∀ᵐ x ∂(μ i), ∀ j, ∀ᵐ y ∂(μ j), ∀ᵐ w ∂(Measure.pi μ),
      EfficientAt β (Function.update (Function.update w j y) i x) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ae_redraw hprob i h] with x hx
    exact ae_redraw hprob j hx
  filter_upwards [h1, (hμ i).ae_mem_Ioo] with x hx hx'
  refine ⟨hx', fun j hj => ⟨?_, ?_⟩⟩
  · filter_upwards [hx j, (hμ j).ae_mem_Ioo] with y hy hy' k hk
    exact ae_step hμ hβ hj.symm hx'.1 hy'.1 (fun k => (hy'.2 k).1) hy hk
  · filter_upwards [hx j, (hμ j).ae_mem_Ioo] with y hy hy' k hk
    refine ae_step hμ hβ hj hy'.1 hx'.1 (fun k => (hx'.2 k).1) ?_ hk
    filter_upwards [hy] with w hw
    rwa [Function.update_comm hj] at hw

/-! ### Comparison of good value vectors -/

variable (hμ : ∀ i, IsValueLaw ω K (μ i)) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
  (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β w)

include hμ hβ h

/-- A bid for a unit of value above `u` exceeds almost all bids of the same bidder for units of
value below `u`. -/
theorem good_lower_self {i : ι} {x : Fin K → ℝ} (hx : IsGoodValue ω μ β i x) {k first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < x k) :
    ∀ᵐ z ∂(μ i), z first < u → β i z first < β i x k := by
  obtain ⟨a, ha⟩ := exists_ne i
  obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between hu0 hu (hx.1.2 k).2.le
    ((ae_isGoodValue hμ hβ h a).and (hx.2 a ha).1)
  filter_upwards [(hg.2 i ha.symm).1] with z hz hzu
  have h1 := hz (Fin.rev first) (by rw [Fin.rev_rev]; exact hzu.trans (hz₁ _).1)
  rw [Fin.rev_rev] at h1
  have h2 : Fin.rev k ≤ Fin.rev first := Fin.rev_le_rev.2 (hfirst k)
  exact (h1.trans_le (hβ a _ hg.1.1 h2)).trans (hs k (hz₁ _).2)

/-- A bid for a unit of value above `u` exceeds almost all bids of every bidder for units of value
below `u`. -/
theorem good_lower {i : ι} {x : Fin K → ℝ} (hx : IsGoodValue ω μ β i x) {k first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < x k) (a : ι) :
    ∀ᵐ z ∂(μ a), z first < u → β a z first < β i x k := by
  by_cases ha : a = i
  · subst ha
    exact good_lower_self hμ hβ h hx hfirst hu0 hu
  · obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between hu0 hu (hx.1.2 k).2.le
      ((ae_isGoodValue hμ hβ h a).and (hx.2 a ha).1)
    filter_upwards [good_lower_self hμ hβ h hg hfirst hu0 (hz₁ (Fin.rev k)).1] with z hz hzu
    exact (hz hzu).trans (hs k (hz₁ _).2)

/-- A bid for a unit of value below `u` is less than almost all bids of the same bidder for units of
value above `u`. -/
theorem good_upper_self {j : ι} {y : Fin K → ℝ} (hy : IsGoodValue ω μ β j y) {l first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (huω : u ≤ ω) (hu : y l < u) :
    ∀ᵐ z ∂(μ j), u < z (Fin.rev first) → β j y l < β j z (Fin.rev first) := by
  obtain ⟨a, ha⟩ := exists_ne j
  obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between (hy.1.2 l).1.le hu huω
    ((ae_isGoodValue hμ hβ h a).and (hy.2 a ha).2)
  filter_upwards [(hg.2 j ha.symm).2] with z hz hzu
  have h1 := hz (Fin.rev first) (by rw [Fin.rev_rev]; exact (hz₁ _).2.trans hzu)
  rw [Fin.rev_rev] at h1
  have h2 := hs (Fin.rev l) (by rw [Fin.rev_rev]; exact (hz₁ _).1)
  rw [Fin.rev_rev] at h2
  exact (h2.trans_le (hβ a _ hg.1.1 (hfirst _))).trans h1

/-- A bid for a unit of value below `u` is less than almost all bids of every bidder for units of
value above `u`. -/
theorem good_upper {j : ι} {y : Fin K → ℝ} (hy : IsGoodValue ω μ β j y) {l first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (huω : u ≤ ω) (hu : y l < u) (a : ι) :
    ∀ᵐ z ∂(μ a), u < z (Fin.rev first) → β j y l < β a z (Fin.rev first) := by
  by_cases ha : a = j
  · subst ha
    exact good_upper_self hμ hβ h hy hfirst huω hu
  · obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between (hy.1.2 l).1.le hu huω
      ((ae_isGoodValue hμ hβ h a).and (hy.2 a ha).2)
    filter_upwards [good_upper_self hμ hβ h hg hfirst huω (hz₁ (Fin.rev l)).2] with z hz hzu
    have h2 := hs (Fin.rev l) (by rw [Fin.rev_rev]; exact (hz₁ _).1)
    rw [Fin.rev_rev] at h2
    exact h2.trans (hz hzu)

/-- For good value vectors higher values lead to higher bids, for all bidders and units. -/
theorem good_lt {i j : ι} {x y : Fin K → ℝ} (hx : IsGoodValue ω μ β i x)
    (hy : IsGoodValue ω μ β j y) {k l : Fin K} (hkl : y l < x k) : β j y l < β i x k := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  have hfirst : ∀ m : Fin K, (⟨0, hK⟩ : Fin K) ≤ m := fun m => Fin.le_def.2 (Nat.zero_le _)
  obtain ⟨u₂, h1, h2⟩ := _root_.exists_between hkl
  obtain ⟨u₁, h3, h4⟩ := _root_.exists_between h2
  have h0 : 0 ≤ u₂ := (hy.1.2 l).1.le.trans h1.le
  have hω : u₁ ≤ ω := h4.le.trans (hx.1.2 k).2.le
  obtain ⟨z, hz, ha, hb, hc⟩ := (hμ i).exists_between h0 h3 hω
    ((good_lower hμ hβ h hx hfirst (h0.trans h3.le) h4 i).and
      ((good_upper hμ hβ h hy hfirst (h3.le.trans hω) h1 i).and (hμ i).mem))
  exact ((hb (hz _).1).trans_le (hβ i z hc (hfirst _))).trans (ha (hz _).2)

omit h in
/-- **Proposition 13.3** (Krishna, p. 190): let the value vectors of the bidders be independent with
densities that have full support on `X`. Then the allocation in a standard auction is efficient with
probability one if and only if the bidding strategies are, with probability one, separable and
symmetric across bidders and objects: there is one strictly increasing function `φ` such that
`β^i_k(x^i) = φ(x_k^i)` for all `i` and `k`.

This is about arbitrary strategies with decreasing bids, in equilibrium or not. (Values are in
`(0, ω)` with probability one, so `φ` is needed only there.) -/
theorem proposition_13_3 :
    (∀ᵐ x ∂(Measure.pi μ), EfficientAt β x) ↔ ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Ioo 0 ω) ∧
      ∀ i, ∀ᵐ x ∂(μ i), ∀ k, β i x k = φ (x k) := by
  have hprob := fun i => (hμ i).prob
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      exact ⟨id, strictMono_id.strictMonoOn _, fun _ => Filter.Eventually.of_forall
        fun _ k => k.elim0⟩
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance
    have hgood := ae_isGoodValue hμ hβ h
    have hlt := fun {i j : ι} {x y : Fin K → ℝ} (hx : IsGoodValue ω μ β i x)
      (hy : IsGoodValue ω μ β j y) {k l : Fin K} (hkl : y l < x k) => good_lt hμ hβ h hx hy hkl
    set first : Fin K := ⟨0, hK⟩ with hfirst
    -- `φ t` is the supremum of the good bids for units of value below `t`
    set B : ℝ → Set ℝ := fun t => {b | ∃ j z, IsGoodValue ω μ β j z ∧ ∃ m, z m < t ∧ b = β j z m}
      with hB
    set φ : ℝ → ℝ := fun t => sSup (B t) with hφ
    have hup : ∀ {t : ℝ} {i : ι} {x : Fin K → ℝ}, IsGoodValue ω μ β i x → ∀ {k}, t ≤ x k →
        ∀ b ∈ B t, b ≤ β i x k := by
      rintro t i x hx k hk _ ⟨j, z, hz, m, hm, rfl⟩
      exact (hlt hx hz (hm.trans_le hk)).le
    have hne : ∀ {t}, t ∈ Set.Ioo 0 ω → (B t).Nonempty := fun {t} ht => by
      obtain ⟨z, hz, hg⟩ := (hμ i₀).exists_between le_rfl ht.1 ht.2.le (hgood i₀)
      exact ⟨_, i₀, z, hg, first, (hz _).2, rfl⟩
    have hbdd : ∀ {t}, t ∈ Set.Ioo 0 ω → BddAbove (B t) := fun {t} ht => by
      obtain ⟨z, hz, hg⟩ := (hμ i₀).exists_between ht.1.le ht.2 le_rfl (hgood i₀)
      exact ⟨_, hup hg (hz first).1.le⟩
    have hmono : StrictMonoOn φ (Set.Ioo 0 ω) := by
      intro s hs t ht hst
      obtain ⟨m, hm1, hm2⟩ := _root_.exists_between hst
      obtain ⟨z₁, hz₁, hg₁⟩ := (hμ i₀).exists_between hs.1.le hm1 (hm2.trans ht.2).le (hgood i₀)
      obtain ⟨z₂, hz₂, hg₂⟩ := (hμ i₀).exists_between (hs.1.trans hm1).le hm2 ht.2.le (hgood i₀)
      calc φ s ≤ β i₀ z₁ first := csSup_le (hne hs) (hup hg₁ (hz₁ _).1.le)
        _ < β i₀ z₂ first := hlt hg₂ hg₁ ((hz₁ _).2.trans (hz₂ _).1)
        _ ≤ φ t := le_csSup (hbdd ht) ⟨i₀, z₂, hg₂, first, (hz₂ _).2, rfl⟩
    refine ⟨φ, hmono, fun i => ?_⟩
    have hD := hmono.monotoneOn.countable_not_continuousWithinAt
    filter_upwards [hgood i, (hμ i).ae_notMem hD] with x hx hxD k
    have hxk := hx.1.2 k
    have hcont : ContinuousWithinAt φ (Set.Ioo 0 ω) (x k) := by
      by_contra h'
      exact hxD k ⟨hxk, h'⟩
    refine le_antisymm ?_ (csSup_le (hne hxk) (hup hx le_rfl))
    have hsub : nhdsWithin (x k) (Set.Ioi (x k)) ≤ nhdsWithin (x k) (Set.Ioo 0 ω) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hxk.2]
      exact nhdsWithin_mono _ (Set.Ioo_subset_Ioo_left hxk.1.le)
    refine ge_of_tendsto (hcont.tendsto.mono_left hsub) ?_
    filter_upwards [Ioo_mem_nhdsGT hxk.2] with t ht
    exact le_csSup (hbdd ⟨hxk.1.trans ht.1, ht.2⟩) ⟨i, x, hx, k, ht.1, rfl⟩
  · rintro ⟨φ, hφ, h⟩
    have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ i, (x i ∈ valueSet ω K ∧ ∀ k, x i k ∈ Set.Ioo 0 ω) ∧
        ∀ k, β i (x i) k = φ (x i k) := ae_all_iff.2 fun i =>
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae ((hμ i).ae_mem_Ioo.and (h i))
    filter_upwards [h1] with x hx
    refine efficientAt_of_lt (fun i => (hx i).1.1) fun i j k l hkl => ?_
    rw [(hx i).2, (hx j).2]
    exact hφ ((hx j).1.2 l) ((hx i).1.2 k) hkl

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comparing bid vectors in the uniform-price auction

Tools for Krishna, *Auction Theory*, §13.4 (pp. 190-196).

* `lt_clearingPrice_iff`, `le_clearingPrice_iff`: the clearing price in terms of the number of bids
  above a given level. `IsWinning.clearingPrice_le`, `IsWinning.le_clearingPrice`: the bids for the
  units won and lost.
* `uniformPrice_payoff_eq`: the payoff as a sum of `x_k - p` over the units won.
* `uniformPrice_payoff_congr`: bids that lie on the same side of the clearing price give the same
  payoff.
* `uniformPrice_payoff_le_of_units`: comparison of two profiles unit by unit.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-! ### The clearing price -/

/-- The number of bids that are at least `q`. -/
noncomputable def bidsAtLeast (b : ι → Fin K → ℝ) (q : ℝ) : ℕ :=
  (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2).card

/-- The number of bids above `q`. -/
noncomputable def bidsAbove (b : ι → Fin K → ℝ) (q : ℝ) : ℕ :=
  (Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2).card

theorem lt_clearingPrice_iff [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) (q : ℝ) :
    q < clearingPrice b ↔ K + 1 ≤ bidsAbove b q :=
  lt_orderStat_iff (by omega) (succ_le_card_bids hK) _ q

theorem le_clearingPrice_iff [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) (q : ℝ) :
    q ≤ clearingPrice b ↔ K + 1 ≤ bidsAtLeast b q :=
  le_orderStat_iff (by omega) (succ_le_card_bids hK) _ q

/-- The clearing price increases with the bids. -/
theorem clearingPrice_mono [Nontrivial ι] (hK : 0 < K) {b b' : ι → Fin K → ℝ}
    (h : ∀ j k, b j k ≤ b' j k) : clearingPrice b ≤ clearingPrice b' := by
  have h1 := (le_clearingPrice_iff hK b _).1 le_rfl
  refine (le_clearingPrice_iff hK b' _).2 (h1.trans (Finset.card_le_card fun c hc => ?_))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.trans (h _ _)⟩

/-- The clearing price is one of the bids. -/
theorem exists_eq_clearingPrice [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) :
    ∃ j k, b j k = clearingPrice b := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := K + 1) (by omega) (succ_le_card_bids hK)
    fun c : ι × Fin K => b c.1 c.2
  exact ⟨c.1, c.2, hc.symm⟩

theorem clearingPrice_nonneg [Nontrivial ι] (hK : 0 < K) {b : ι → Fin K → ℝ}
    (h : ∀ j k, 0 ≤ b j k) : 0 ≤ clearingPrice b := by
  obtain ⟨j, k, hjk⟩ := exists_eq_clearingPrice hK b
  exact (h j k).trans_eq hjk

variable [DecidableEq ι] [Nontrivial ι]

/-- A bid for a unit won is at least the clearing price. -/
theorem IsWinning.clearingPrice_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    clearingPrice b ≤ b i k := by
  obtain ⟨l, hl, hlS⟩ := exists_won_ge h
  exact ((hS.clearingPrice_spec (Fin.pos k)).2.1 _ hlS).trans (hb i hl)

/-- A bid for a unit that is not won is at most the clearing price. -/
theorem IsWinning.le_clearingPrice {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : units S i ≤ k) :
    b i k ≤ clearingPrice b := by
  obtain ⟨l, hl, hlS⟩ := exists_lost_le h
  exact (hb i hl).trans ((hS.clearingPrice_spec (Fin.pos k)).1 _ hlS)

/-! ### Payoffs -/

omit [Nontrivial ι] in
/-- The payoff of a bidder with the values `x` in a uniform-price auction: on each unit won he
gains his marginal value less the clearing price. -/
theorem uniformPrice_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (uniformPrice ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - clearingPrice b) (units S i) :=
  tieAverage_congr fun S _ => by
    have h : ((units S i : ℕ) : ℝ) * clearingPrice b =
        totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
      rw [totalValue_eq_sum_fin _ (units_le S i)]
      simp
    change totalValue x (units S i) - (units S i : ℝ) * clearingPrice b = _
    rw [h, totalValue_sub_totalValue]

/-- Suppose that two bid profiles have the same bids above the clearing price of the first one, and
the same bids that are equal to it. Then they lead to the same price, the same winning bids and
the same payoffs. -/
theorem uniformPrice_payoff_congr {b b' : ι → Fin K → ℝ} {p : ℝ}
    (hp : clearingPrice b = p) (h1 : ∀ j k, p < b j k ↔ p < b' j k)
    (h2 : ∀ j k, p ≤ b j k ↔ p ≤ b' j k) (i : ι) (x : Fin K → ℝ) :
    clearingPrice b' = p ∧ (∀ S, IsWinning b S ↔ IsWinning b' S) ∧
      (uniformPrice ι K).payoff b' i (totalValue x) =
        (uniformPrice ι K).payoff b i (totalValue x) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : b = b' := funext fun j => funext fun k => k.elim0
    subst this
    exact ⟨hp, fun _ => Iff.rfl, rfl⟩
  have e1 : (Finset.univ.filter fun c : ι × Fin K => p < b' c.1 c.2) =
      Finset.univ.filter fun c : ι × Fin K => p < b c.1 c.2 :=
    Finset.filter_congr fun c _ => (h1 _ _).symm
  have e2 : (Finset.univ.filter fun c : ι × Fin K => p ≤ b' c.1 c.2) =
      Finset.univ.filter fun c : ι × Fin K => p ≤ b c.1 c.2 :=
    Finset.filter_congr fun c _ => (h2 _ _).symm
  have c1 : (Finset.univ.filter fun c : ι × Fin K => p < b c.1 c.2).card < K + 1 := by
    by_contra h
    exact absurd ((lt_clearingPrice_iff hK b p).2 (not_lt.1 h)) (not_lt.2 hp.le)
  have c2 : K + 1 ≤ (Finset.univ.filter fun c : ι × Fin K => p ≤ b c.1 c.2).card :=
    (le_clearingPrice_iff hK b p).1 hp.ge
  have hp' : clearingPrice b' = p :=
    orderStat_eq_of_card (by omega) (succ_le_card_bids hK) (by rwa [e2]) (by rwa [e1])
  have hw : ∀ S, IsWinning b S ↔ IsWinning b' S := fun S => by
    rw [isWinning_iff_of_threshold (q := p) (by omega) (by omega),
      isWinning_iff_of_threshold (q := p) (by rw [e1]; omega) (by rw [e2]; omega)]
    simp only [h1, h2]
  refine ⟨hp', hw, ?_⟩
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, hp, hp']
  have hws : winningSets b' = winningSets b := by
    ext S
    rw [mem_winningSets, mem_winningSets, hw]
  rw [tieAverage, tieAverage, hws]

/-- Comparison unit by unit: if for all ways of breaking the ties at the profiles `b` and `b'`, the
gain on each unit is at `b` at most the one at `b'`, up to an error `e`, then this holds for the
payoffs. -/
theorem uniformPrice_payoff_le_of_units {b b' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {e : ℝ}
    (h : ∀ S S', IsWinning b S → IsWinning b' S' → ∀ k : Fin K,
      (if (k : ℕ) < units S i then x k - clearingPrice b else 0) ≤
        (if (k : ℕ) < units S' i then x k - clearingPrice b' else 0) + e) :
    (uniformPrice ι K).payoff b i (totalValue x) ≤
      (uniformPrice ι K).payoff b' i (totalValue x) + K * e := by
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rw [← sub_le_iff_le_add]
  refine le_tieAverage fun S' hS' => ?_
  rw [sub_le_iff_le_add]
  calc totalValue (fun k => x k - clearingPrice b) (units S i)
      ≤ ∑ k : Fin K, ((if (k : ℕ) < units S' i then x k - clearingPrice b' else 0) + e) :=
        Finset.sum_le_sum fun k _ => h S S' hS hS' k
    _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [totalValue]

/-- A bidder who never bids above his values does not lose money, whatever the others do. -/
theorem uniformPrice_payoff_nonneg {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι}
    {x : Fin K → ℝ} (h : ∀ k, b i k ≤ x k) :
    0 ≤ (uniformPrice ι K).payoff b i (totalValue x) := by
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => Finset.sum_nonneg fun k _ => ?_
  split_ifs with hk
  · exact sub_nonneg.2 ((hS.clearingPrice_le hb hk).trans (h k))
  · exact le_rfl

/-- If all bids of a bidder are below the clearing price, he gets nothing. -/
theorem uniformPrice_payoff_eq_zero {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι}
    (x : Fin K → ℝ) (h : ∀ k, b i k < clearingPrice b) :
    (uniformPrice ι K).payoff b i (totalValue x) = 0 := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_eq_zero fun k _ => ?_
  exact ite_eq_right fun hk => absurd (hS.clearingPrice_le hb hk) (not_le.2 (h k))

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weakly dominated bids in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-192).

* `BidDominates`, `BidUndominated`: weak dominance between the bid vectors of a bidder with given
  marginal values; `isUndominated_iff_bids`: a strategy is undominated in the sense of Appendix F if
  and only if every type submits an undominated bid vector.
* `claim_13_overbid`: a bid `b_l > x_l` is weakly dominated, provided it is not equal to another
  bid of the same bidder that is below the value of its unit. The dominating bid vector lowers the
  excessive bids and leaves the others unchanged.
* `claim_13_first_unit`: a first bid `b_1 < x_1` is weakly dominated, under a similar proviso, by
  the bid vector with the first bid `x_1` and the other bids `min {b_k, x_k}`.
* `claim_13_undominated_of_le`: conversely, bid vectors with `b_1 = x_1` and `b_k ≤ x_k` are
  undominated. `claim_13_undominated_two`: with two units these are all undominated bid vectors.

The provisos matter only if a rival bid is tied with bids of the bidder: a lottery among tied bids
is won more often by somebody who holds many of the tied bids. The module `BidDominanceTies` shows
that they cannot be dropped.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### Dominance between bid vectors -/

/-- The bid profile in which bidder `i` bids `b` and the others follow `c`. -/
def bidsWith (c : ι → BidVec K) (i : ι) (b : BidVec K) : ι → Fin K → ℝ :=
  fun j => (Function.update c i b j).1

omit [Fintype ι] in
theorem bidsWith_self (c : ι → BidVec K) (i : ι) (b : BidVec K) : bidsWith c i b i = b.1 := by
  simp [bidsWith]

omit [Fintype ι] in
theorem bidsWith_of_ne (c : ι → BidVec K) {i j : ι} (h : j ≠ i) (b : BidVec K) :
    bidsWith c i b j = (c j).1 := by simp [bidsWith, h]

omit [Fintype ι] in
theorem bidsWith_antitone (c : ι → BidVec K) (i : ι) (b : BidVec K) (j : ι) :
    Antitone (bidsWith c i b j) := (Function.update c i b j).2.1

omit [Fintype ι] in
theorem bidsWith_nonneg (c : ι → BidVec K) (i : ι) (b : BidVec K) (j : ι) (k : Fin K) :
    0 ≤ bidsWith c i b j k := (Function.update c i b j).2.2 k

/-- For bidder `i` with the marginal values `x`, the bid vector `b'` weakly dominates `b`: it is
never worse, whatever the others bid, and sometimes better. -/
def BidDominates (A : MultiunitFormat ι K) (i : ι) (x : Fin K → ℝ) (b' b : BidVec K) : Prop :=
  (∀ c : ι → BidVec K, A.payoff (bidsWith c i b) i (totalValue x) ≤
      A.payoff (bidsWith c i b') i (totalValue x)) ∧
    ∃ c : ι → BidVec K, A.payoff (bidsWith c i b) i (totalValue x) <
      A.payoff (bidsWith c i b') i (totalValue x)

/-- No bid vector weakly dominates `b`. -/
def BidUndominated (A : MultiunitFormat ι K) (i : ι) (x : Fin K → ℝ) (b : BidVec K) : Prop :=
  ¬ ∃ b', BidDominates A i x b' b

/-- A strategy is undominated in the sense of Appendix F if and only if the bid vector of every type
is undominated for the values of this type. -/
theorem isUndominated_iff_bids {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nonempty (X i)] (A : MultiunitFormat ι K) (S : SignalStructure X)
    (val : ∀ i, X i → BidVec K) (i : ι) (α : X i → BidVec K) :
    (A.privateGame S val).IsUndominated i α ↔ ∀ t, BidUndominated A i (val i t).1 (α t) := by
  classical
  constructor
  · rintro h t ⟨b', h1, c, h2⟩
    refine h ⟨Function.update α t b', fun x a => ?_, ?_⟩
    · by_cases hx : x i = t
      · rw [hx, Function.update_self]
        have := h1 a
        rw [← hx] at this
        rw [← hx]
        exact this
      · rw [Function.update_of_ne hx]
    · obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := inferInstance
      refine ⟨Function.update x₀ i t, c, ?_⟩
      rw [Function.update_self, Function.update_self]
      have h3 : (Function.update x₀ i t) i = t := Function.update_self _ _ _
      change A.payoff _ i (totalValue (val i (Function.update x₀ i t i)).1) <
        A.payoff _ i (totalValue (val i (Function.update x₀ i t i)).1)
      rw [h3]
      exact h2
  · rintro h ⟨α', h1, x, a, h2⟩
    refine h (x i) ⟨α' (x i), fun c => ?_, a, h2⟩
    exact h1 x c

/-! ### Bids above the marginal values -/

/-- The bid vector `b` with the bids above the marginal values lowered to these values, except for
bids that are equal to another bid of the bidder which is below the value of its unit. -/
noncomputable def lowerBid (b x : Fin K → ℝ) (k : Fin K) : ℝ :=
  open Classical in if ∃ j, b j = b k ∧ b k < x j then b k else min (b k) (x k)

theorem lowerBid_le (b x : Fin K → ℝ) (k : Fin K) : lowerBid b x k ≤ b k := by
  unfold lowerBid
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem lowerBid_eq_min {b x : Fin K → ℝ} {k : Fin K} (h : ∀ j, b j = b k → x j ≤ b k) :
    lowerBid b x k = min (b k) (x k) := by
  unfold lowerBid
  exact ite_eq_right fun ⟨j, h1, h2⟩ => absurd (h j h1) (not_le.2 h2)

theorem lowerBid_eq {b x : Fin K → ℝ} {j k : Fin K} (h1 : b j = b k) (h2 : b k < x j) :
    lowerBid b x k = b k := by
  unfold lowerBid
  exact ite_eq_left ⟨j, h1, h2⟩

/-- Bids at least as high as a bid that is below the value of its unit are not lowered below it. -/
theorem le_lowerBid {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) {j k : Fin K}
    (h : b j < x j) : (b j < b k → b j < lowerBid b x k) ∧ (b j ≤ b k → b j ≤ lowerBid b x k) := by
  have key : b j < b k → b j < lowerBid b x k := fun hk => by
    unfold lowerBid
    split_ifs
    · exact hk
    · refine lt_min hk (h.trans_le (hx ?_))
      by_contra h'
      exact absurd (hb (not_le.1 h').le) (not_le.2 hk)
  refine ⟨key, fun hk => ?_⟩
  rcases hk.eq_or_lt with h1 | h1
  · rw [lowerBid_eq h1 (h1 ▸ h)]; exact hk
  · exact (key h1).le

theorem lowerBid_antitone {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    Antitone (lowerBid b x) := by
  intro k l hkl
  by_cases h : ∃ j, b j = b l ∧ b l < x j
  · obtain ⟨j, h1, h2⟩ := h
    rw [lowerBid_eq h1 h2, ← h1]
    exact (le_lowerBid hb hx (h1 ▸ h2)).2 (h1.trans_le (hb hkl))
  · push Not at h
    rw [lowerBid_eq_min h]
    refine (min_le_min (hb hkl) (hx hkl)).trans ?_
    unfold lowerBid
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

theorem lowerBid_nonneg {b x : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k) (hx : ∀ k, 0 ≤ x k) (k : Fin K) :
    0 ≤ lowerBid b x k := by
  unfold lowerBid
  split_ifs
  · exact hb k
  · exact le_min (hb k) (hx k)

variable [Nontrivial ι]

/-- If the clearing price is not equal to a bid of bidder `i` that is below the value of its unit,
lowering the excessive bids does not reduce the gain on any unit. -/
theorem lowerBid_units {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = lowerBid (B i) x) (hne : ∀ j, j ≠ i → B' j = B j)
    (hp : ∀ j, B i j = clearingPrice B → x j ≤ clearingPrice B)
    {S S' : Finset (ι × Fin K)} (hS : IsWinning B S) (hS' : IsWinning B' S') (k : Fin K) :
    (if (k : ℕ) < units S i then x k - clearingPrice B else 0) ≤
      if (k : ℕ) < units S' i then x k - clearingPrice B' else 0 := by
  have hK := Fin.pos k
  have hle : ∀ j l, B' j l ≤ B j l := fun j l => by
    by_cases hj : j = i
    · subst hj; rw [hi]; exact lowerBid_le _ _ _
    · rw [hne j hj]
  have hpp : clearingPrice B' ≤ clearingPrice B := clearingPrice_mono hK hle
  by_cases h' : (k : ℕ) < units S' i
  · simp only [h', ↓reduceIte]
    have h1 := hS'.clearingPrice_le hB' h'
    rw [hi] at h1
    split_ifs with h
    · linarith
    · have h2 := hS.le_clearingPrice hB (not_lt.1 h)
      -- the unit is won only after the change
      by_cases hm : ∃ j, B i j = B i k ∧ B i k < x j
      · exfalso
        obtain ⟨j, hj1, hj2⟩ := hm
        have h3 : B i k < clearingPrice B := lt_of_le_of_ne h2 fun he =>
          absurd (hp j (hj1.trans he)) (not_le.2 (he ▸ hj2))
        have h4 : B i k < clearingPrice B' := by
          rw [lt_clearingPrice_iff hK] at h3 ⊢
          refine h3.trans (Finset.card_le_card fun c hc => ?_)
          have hc1 := (Finset.mem_filter.1 hc).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_cases hci : c.1 = i
          · rw [hci] at hc1 ⊢
            rw [hi, ← hj1]
            exact (le_lowerBid (hB i) hx (hj1 ▸ hj2)).1 (hj1 ▸ hc1)
          · rwa [hne _ hci]
        exact absurd (h1.trans (lowerBid_le _ _ _)) (not_le.2 h4)
      · push Not at hm
        rw [lowerBid_eq_min hm] at h1
        linarith [min_le_right (B i k) (x k)]
  · simp only [h', ↓reduceIte]
    split_ifs with h
    · have h1 := hS.clearingPrice_le hB h
      have h2 := hS'.le_clearingPrice hB' (not_lt.1 h')
      rw [hi] at h2
      rcases h1.eq_or_lt with h3 | h3
      · linarith [hp k h3.symm]
      · have h4 : lowerBid (B i) x k < B i k := (h2.trans hpp).trans_lt h3
        have h5 : lowerBid (B i) x k = min (B i k) (x k) := by
          unfold lowerBid at h4 ⊢
          split_ifs at h4 ⊢ with h6
          · exact absurd h4 (lt_irrefl _)
          · rfl
        rw [h5] at h2 h4
        rcases min_choice (B i k) (x k) with h6 | h6
        · rw [h6] at h4; exact absurd h4 (lt_irrefl _)
        · rw [h6] at h2; linarith
    · exact le_rfl

/-- **p. 191** (Krishna): lowering the excessive bids never hurts. -/
theorem lowerBid_payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = lowerBid (B i) x) (hne : ∀ j, j ≠ i → B' j = B j) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  by_cases hp : ∀ j, B i j = clearingPrice B → x j ≤ clearingPrice B
  · have := uniformPrice_payoff_le_of_units (e := 0) fun S S' hS hS' k =>
      (lowerBid_units hB hB' hx hi hne hp hS hS' k).trans_eq (add_zero _).symm
    simpa using this
  · push Not at hp
    obtain ⟨j, h1, h2⟩ := hp
    have h3 := fun k => le_lowerBid (hB i) hx (j := j) (k := k) (h1 ▸ h2)
    refine (uniformPrice_payoff_congr (p := clearingPrice B) rfl (fun l k => ?_) (fun l k => ?_)
      i x).2.2.ge
    · by_cases hl : l = i
      · subst hl
        rw [hi, ← h1]
        exact ⟨(h3 k).1, fun h => h.trans_le (lowerBid_le _ _ _)⟩
      · rw [hne l hl]
    · by_cases hl : l = i
      · subst hl
        rw [hi, ← h1]
        exact ⟨(h3 k).2, fun h => h.trans (lowerBid_le _ _ _)⟩
      · rw [hne l hl]

/-- The bid vector that offers `q` for every unit. -/
def flatBid (K : ℕ) (q : ℝ) (hq : 0 ≤ q) : BidVec K :=
  ⟨fun _ => q, fun _ _ _ => le_rfl, fun _ => hq⟩

/-- One rival, `j`, bids `q` for all units and the others bid `0`. -/
noncomputable def oneRival (j : ι) (q : ℝ) (hq : 0 ≤ q) : ι → BidVec K :=
  fun l => if l = j then flatBid K q hq else flatBid K 0 le_rfl

omit [Fintype ι] [Nontrivial ι] in
theorem oneRival_le (j : ι) {q : ℝ} (hq : 0 ≤ q) (l : ι) (k : Fin K) :
    ((oneRival j q hq : ι → BidVec K) l).1 k ≤ q := by
  unfold oneRival
  split_ifs
  · exact le_rfl
  · exact hq

/-- If a rival bids `q` for all units, the others bid `0`, and the first bid of `i` is at least `q`,
the clearing price is `q`. -/
theorem oneRival_price {i j : ι} (hij : j ≠ i) {q : ℝ} (hq : 0 ≤ q) {b : BidVec K} {k₀ : Fin K}
    (h : q ≤ b.1 k₀) : clearingPrice (bidsWith (oneRival j q hq) i b) = q := by
  have hK := Fin.pos k₀
  refine le_antisymm (not_lt.1 fun h1 => ?_) ?_
  · rw [lt_clearingPrice_iff hK] at h1
    refine absurd h1 (not_le.2 (Nat.lt_succ_of_le ?_))
    calc bidsAbove (bidsWith (oneRival j q hq) i b) q
        ≤ (Finset.univ.image fun k : Fin K => (i, k)).card := Finset.card_le_card fun c hc => by
          have hc1 := (Finset.mem_filter.1 hc).2
          refine Finset.mem_image.2 ⟨c.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
          by_contra hci
          rw [bidsWith_of_ne _ (Ne.symm hci)] at hc1
          exact absurd (oneRival_le j hq _ _) (not_le.2 hc1)
      _ ≤ K := Finset.card_image_le.trans_eq (by simp)
  · rw [le_clearingPrice_iff hK]
    have h2 : (i, k₀) ∉ Finset.univ.image fun k : Fin K => (j, k) := fun h3 => by
      obtain ⟨k, -, h4⟩ := Finset.mem_image.1 h3
      exact hij (Prod.ext_iff.1 h4).1
    calc K + 1 = (insert (i, k₀) (Finset.univ.image fun k : Fin K => (j, k))).card := by
          rw [Finset.card_insert_of_notMem h2, Finset.card_image_of_injective _
            fun _ _ h => (Prod.ext_iff.1 h).2]
          simp
      _ ≤ _ := Finset.card_le_card fun c hc => by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.1 hc with rfl | hc
          · rw [bidsWith_self]; exact h
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
            rw [bidsWith_of_ne _ hij]
            simp [oneRival, flatBid]

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- There is a price between two given numbers that is none of the bids. -/
theorem exists_between_ne (b : Fin K → ℝ) {s t : ℝ} (h : s < t) :
    ∃ q, s < q ∧ q < t ∧ ∀ k, b k ≠ q := by
  obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite h).exists_notMem_finset (Finset.univ.image b)
  exact ⟨q, hq.1, hq.2, fun k hk => hn (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- Comparison of two tie averages at different profiles. -/
theorem tieAverage_lt_of_forall {b b' : ι → Fin K → ℝ} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S S', IsWinning b S → IsWinning b' S' → f S < g S') :
    tieAverage b f < tieAverage b' g := by
  classical
  obtain ⟨S, hS, hle⟩ := exists_tieAverage_le b f
  refine hle.trans_lt ?_
  rw [← tieAverage_const b' (f S)]
  obtain ⟨S', hS'⟩ := exists_isWinning b'
  exact tieAverage_lt (fun S' hS' => (h S S' hS hS').le) ⟨S', hS', h S S' hS hS'⟩

/-- **p. 191** (Krishna), made precise: "bids that exceed marginal values are weakly dominated".
Suppose that bidder `i` with the values `x` submits a bid vector `b` with `b_l > x_l`, and that no
bid of his that is equal to `b_l` is below the value of its unit. Then `b` is weakly dominated by a
bid vector that lowers excessive bids and changes nothing else. -/
theorem claim_13_overbid (i : ι) (x : BidVec K) (b : BidVec K) {l : Fin K} (hl : x.1 l < b.1 l)
    (hne : ∀ j, b.1 j = b.1 l → x.1 j ≤ b.1 l) :
    ∃ b' : BidVec K, BidDominates (uniformPrice ι K) i x.1 b' b ∧ b'.1 l = x.1 l ∧
      ∀ k, b'.1 k = b.1 k ∨ x.1 k < b.1 k ∧ b'.1 k = x.1 k := by
  set b' : BidVec K := ⟨lowerBid b.1 x.1, lowerBid_antitone b.2.1 x.2.1,
    lowerBid_nonneg b.2.2 x.2.2⟩ with hb'
  have hl' : b'.1 l = x.1 l := (lowerBid_eq_min hne).trans (min_eq_right hl.le)
  have hK := Fin.pos l
  have hi : ∀ c : ι → BidVec K, bidsWith c i b' i = lowerBid (bidsWith c i b i) x.1 :=
    fun c => by
    rw [bidsWith_self, bidsWith_self]
  have ho : ∀ c : ι → BidVec K, ∀ j, j ≠ i → bidsWith c i b' j = bidsWith c i b j :=
    fun c j hj => by
    rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj]
  refine ⟨b', ⟨fun c => lowerBid_payoff_le (bidsWith_antitone c i b) (bidsWith_antitone c i b')
    x.2.1 (hi c) (ho c), ?_⟩, hl', fun k => ?_⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_between_ne b.1 hl
    have hq0 : 0 ≤ q := (x.2.2 l).trans hq1.le
    refine ⟨oneRival j q hq0, ?_⟩
    set c : ι → BidVec K := oneRival j q hq0
    have hpr : clearingPrice (bidsWith c i b) = q := oneRival_price hj hq0 (k₀ := ⟨0, hK⟩)
      (hq2.le.trans (b.2.1 (Fin.mk_le_of_le_val (Nat.zero_le _))))
    rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq]
    refine tieAverage_lt_of_forall fun S S' hS hS' => ?_
    refine Finset.sum_lt_sum (fun k _ => lowerBid_units (bidsWith_antitone c i b)
      (bidsWith_antitone c i b') x.2.1 (hi c) (ho c) (fun k hk => ?_) hS hS' k)
      ⟨l, Finset.mem_univ _, ?_⟩
    · rw [hpr, bidsWith_self] at hk
      exact absurd hk (hq3 k)
    · have h1 : (l : ℕ) < units S i := by
        by_contra h
        have := hS.le_clearingPrice (bidsWith_antitone c i b) (not_lt.1 h)
        rw [hpr, bidsWith_self] at this
        linarith
      simp only [h1, ↓reduceIte]
      rw [hpr]
      split_ifs with h2
      · have := hS'.clearingPrice_le (bidsWith_antitone c i b') h2
        rw [bidsWith_self, hl'] at this
        linarith
      · linarith
  · change lowerBid b.1 x.1 k = _ ∨ _ ∧ lowerBid b.1 x.1 k = _
    unfold lowerBid
    split_ifs
    · exact Or.inl rfl
    · rcases lt_or_ge (x.1 k) (b.1 k) with h | h
      · exact Or.inr ⟨h, min_eq_right h.le⟩
      · exact Or.inl (min_eq_left h)

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bid for the first unit in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-192).

* `tieAverage_raise`: raising one of several tied bids replaces the uniform lottery among the sets
  of winning bids by the lottery among those that contain this bid.
* `claim_13_first_unit`: a first bid `b_1 < x_1` is weakly dominated by the bid vector with the
  first bid `x_1` and the other bids `min {b_k, x_k}`, provided that no excessive bid is equal to a
  bid for a later unit that is below the value of this unit.
* `claim_13_undominated_of_le`: conversely, bid vectors with `b_1 = x_1` and `b_k ≤ x_k` are
  undominated. `claim_13_undominated_two`: with two units these are all undominated bid vectors.
  `claim_13_undominated_iff`: with more units they are all undominated bid vectors without equal
  bids that are partly excessive.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### Raising one of several tied bids -/

/-- Suppose that the bid `s₀` is equal to the clearing price and is raised, while the price remains
the same. Then an average over the lottery among the tied bids does not fall if replacing a tied
bid in the set of winning bids by `s₀` never lowers the outcome. -/
theorem tieAverage_raise (hK : 0 < K) {B B' : ι → Fin K → ℝ} {s₀ : ι × Fin K} {p : ℝ}
    (hp : clearingPrice B = p) (hp' : clearingPrice B' = p) (h₀ : B s₀.1 s₀.2 = p)
    (h₀' : p < B' s₀.1 s₀.2)
    (hne : ∀ c : ι × Fin K, c ≠ s₀ → (p < B c.1 c.2 ↔ p < B' c.1 c.2) ∧
      (p ≤ B c.1 c.2 ↔ p ≤ B' c.1 c.2)) (F : Finset (ι × Fin K) → ℝ)
    (hF : ∀ S, IsWinning B S → s₀ ∉ S → ∀ t ∈ S, B t.1 t.2 = p →
      F S ≤ F (insert s₀ (S.erase t))) :
    tieAverage B F ≤ tieAverage B' F := by
  classical
  have hw : ∀ {b : ι → Fin K → ℝ}, clearingPrice b = p → ∀ S, IsWinning b S ↔ S.card = K ∧
      (∀ c, p < b c.1 c.2 → c ∈ S) ∧ ∀ c ∈ S, p ≤ b c.1 c.2 := fun {b} hb S => by
    refine isWinning_iff_of_threshold ?_ ?_ S
    · by_contra h
      exact absurd ((lt_clearingPrice_iff hK b p).2 (Nat.succ_le_of_lt (not_le.1 h)))
        (not_lt.2 hb.le)
    · exact (Nat.le_succ K).trans ((le_clearingPrice_iff hK b p).1 hb.ge)
  -- the winning sets after the change
  have hwin : ∀ S, IsWinning B' S ↔ IsWinning B S ∧ s₀ ∈ S := fun S => by
    rw [hw hp', hw hp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun c hc => ?_, fun c hc => ?_⟩, h2 _ h₀'⟩
      · by_cases hcs : c = s₀
        · rw [hcs, h₀] at hc; exact absurd hc (lt_irrefl _)
        · exact h2 c ((hne c hcs).1.1 hc)
      · by_cases hcs : c = s₀
        · rw [hcs, h₀]
        · exact (hne c hcs).2.2 (h3 c hc)
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, fun c hc => ?_, fun c hc => ?_⟩
      · by_cases hcs : c = s₀
        · rwa [hcs]
        · exact h2 c ((hne c hcs).1.2 hc)
      · by_cases hcs : c = s₀
        · rw [hcs]; exact h₀'.le
        · exact (hne c hcs).2.1 (h3 c hc)
  set W := winningSets B with hW
  set N := W.filter fun S => s₀ ∉ S with hN
  set M := W.filter fun S => s₀ ∈ S with hM
  have hM' : winningSets B' = M := by
    ext S
    rw [mem_winningSets, hwin, hM, Finset.mem_filter, hW, mem_winningSets]
  set T := Finset.univ.filter fun c : ι × Fin K => B c.1 c.2 = p with hT
  set U := Finset.univ.filter fun c : ι × Fin K => p < B c.1 c.2 with hU
  have hs₀ : s₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩
  set m := K - U.card with hm
  have hST : ∀ S ∈ W, (S ∩ T).card = m ∧ (T \ S).card = T.card - m := fun S hS => by
    obtain ⟨h1, h2, h3⟩ := (hw hp S).1 (mem_winningSets.1 hS)
    have h4 : S = U ∪ (S ∩ T) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_inter, hU, hT, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hc
        rcases (h3 c hc).eq_or_lt with h | h
        · exact Or.inr ⟨hc, h.symm⟩
        · exact Or.inl h
      · rintro (h | h)
        · exact h2 c h
        · exact h.1
    have h5 : Disjoint U (S ∩ T) := Finset.disjoint_left.2 fun c hc hc' => by
      have h6 := (Finset.mem_filter.1 hc).2
      have h7 := (Finset.mem_filter.1 (Finset.mem_inter.1 hc').2).2
      exact absurd h7 h6.ne'
    have h6 := congrArg Finset.card h4
    rw [Finset.card_union_of_disjoint h5, h1] at h6
    have h7 := Finset.card_inter_add_card_sdiff T S
    rw [Finset.inter_comm] at h7
    omega
  have hMne : M.Nonempty := by rw [← hM']; exact winningSets_nonempty B'
  have hm0 : 0 < m := by
    obtain ⟨S, hS⟩ := hMne
    have h1 := Finset.mem_filter.1 hS
    rw [← (hST S h1.1).1]
    exact Finset.card_pos.2 ⟨s₀, Finset.mem_inter.2 ⟨h1.2, hs₀⟩⟩
  -- pairs of a winning set and a tied bid that is to be exchanged for `s₀`
  have hpairs : ∀ f : Finset (ι × Fin K) → ℝ,
      ∑ S ∈ N, ∑ t ∈ S ∩ T, f (insert s₀ (S.erase t)) = ∑ S ∈ M, ∑ t ∈ T \ S, f S := fun f => by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun a _ => ⟨insert s₀ (a.1.erase a.2), a.2⟩)
      (fun a _ => ⟨insert a.2 (a.1.erase s₀), a.2⟩) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) fun a _ => rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      obtain ⟨h5, h6⟩ := Finset.mem_inter.1 h2
      obtain ⟨g1, g2, g3⟩ := (hw hp _).1 (mem_winningSets.1 h3)
      have h7 : a.2 ≠ s₀ := fun h => h4 (h ▸ h5)
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_winningSets.2 ((hw hp _).2
        ⟨?_, fun c hc => ?_, fun c hc => ?_⟩), Finset.mem_insert_self _ _⟩,
        Finset.mem_sdiff.2 ⟨h6, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem fun h => h4 (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem h5, g1]
        omega
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ?_, g2 c hc⟩)
        rw [h, (Finset.mem_filter.1 h6).2] at hc
        exact lt_irrefl _ hc
      · rcases Finset.mem_insert.1 hc with rfl | h
        · exact h₀.ge
        · exact g3 c (Finset.mem_of_mem_erase h)
      · intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact h7 h
        · exact (Finset.mem_erase.1 h).1 rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h2
      obtain ⟨g1, g2, g3⟩ := (hw hp _).1 (mem_winningSets.1 h3)
      have h7 : a.2 ≠ s₀ := fun h => h6 (h ▸ h4)
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_winningSets.2 ((hw hp _).2
        ⟨?_, fun c hc => ?_, fun c hc => ?_⟩), fun h => ?_⟩,
        Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, h5⟩⟩
      · rw [Finset.card_insert_of_notMem fun h => h6 (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem h4, g1]
        omega
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ?_, g2 c hc⟩)
        rw [h, h₀] at hc
        exact lt_irrefl _ hc
      · rcases Finset.mem_insert.1 hc with rfl | h
        · exact (Finset.mem_filter.1 h5).2.ge
        · exact g3 c (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact h7 h.symm
        · exact (Finset.mem_erase.1 h).1 rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      have h5 := (Finset.mem_inter.1 h2).1
      refine Sigma.ext ?_ HEq.rfl
      change insert a.2 ((insert s₀ (a.1.erase a.2)).erase s₀) = a.1
      rw [Finset.erase_insert fun h => h4 (Finset.mem_of_mem_erase h), Finset.insert_erase h5]
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      have h5 := (Finset.mem_sdiff.1 h2).2
      refine Sigma.ext ?_ HEq.rfl
      change insert s₀ ((insert a.2 (a.1.erase s₀)).erase a.2) = a.1
      rw [Finset.erase_insert fun h => h5 (Finset.mem_of_mem_erase h), Finset.insert_erase h4]
  have hsumN : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ N, ∑ t ∈ S ∩ T, f S = m * ∑ S ∈ N, f S :=
    fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const, (hST S (Finset.mem_filter.1 hS).1).1, nsmul_eq_mul]
  have hsumM : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ M, ∑ t ∈ T \ S, f S =
      ((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, f S := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_const, (hST S (Finset.mem_filter.1 hS).1).2, nsmul_eq_mul]
  have h1 : (m : ℝ) * ∑ S ∈ N, F S ≤ ((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, F S := by
    rw [← hsumN, ← hsumM, ← hpairs]
    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun t ht => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hS
    obtain ⟨h5, h6⟩ := Finset.mem_inter.1 ht
    exact hF S (mem_winningSets.1 h3) h4 t h5 (Finset.mem_filter.1 h6).2
  have h2 : (m : ℝ) * N.card = ((T.card - m : ℕ) : ℝ) * M.card := by
    have := (hsumN fun _ => 1).symm.trans ((hpairs fun _ => 1).trans (hsumM fun _ => 1))
    simpa using this
  have hsplit : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ W, f S = ∑ S ∈ M, f S + ∑ S ∈ N, f S :=
    fun f => (Finset.sum_filter_add_sum_filter_not W (fun S => s₀ ∈ S) f).symm
  have hcW : (W.card : ℝ) = M.card + N.card := by
    have := hsplit fun _ => 1
    simpa using this
  have hMc : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.2 hMne
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [tieAverage, tieAverage, hM', ← hW, hcW, hsplit F, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) hMc]
  have h3 : (m : ℝ) * (M.card * ∑ S ∈ N, F S) ≤ m * (N.card * ∑ S ∈ M, F S) := by
    calc (m : ℝ) * (M.card * ∑ S ∈ N, F S) = M.card * (m * ∑ S ∈ N, F S) := by ring
      _ ≤ M.card * (((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, F S) := mul_le_mul_of_nonneg_left h1 hMc.le
      _ = (((T.card - m : ℕ) : ℝ) * M.card) * ∑ S ∈ M, F S := by ring
      _ = _ := by rw [← h2]; ring
  have h4 := le_of_mul_le_mul_left h3 hm1
  linarith

/-! ### Bids below the value of the first unit -/

/-- The bid vector with the first bid `x_1` and the other bids `min {b_k, x_k}`. -/
noncomputable def truthfulFirst (b x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if (k : ℕ) = 0 then x k else min (b k) (x k)

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem truthfulFirst_le (b x : Fin K → ℝ) (k : Fin K) : truthfulFirst b x k ≤ x k := by
  unfold truthfulFirst
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem truthfulFirst_antitone {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    Antitone (truthfulFirst b x) := by
  intro k l hkl
  by_cases hk : (k : ℕ) = 0
  · rw [truthfulFirst, truthfulFirst, ite_eq_left (c := (k : ℕ) = 0) hk]
    split_ifs
    · exact hx hkl
    · exact (min_le_right _ _).trans (hx hkl)
  · have hl : (l : ℕ) ≠ 0 := fun h => hk (by have : (k : ℕ) ≤ l := hkl; omega)
    rw [truthfulFirst, truthfulFirst, ite_eq_right hk, ite_eq_right hl]
    exact min_le_min (hb hkl) (hx hkl)

theorem truthfulFirst_nonneg {b x : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k) (hx : ∀ k, 0 ≤ x k)
    (k : Fin K) : 0 ≤ truthfulFirst b x k := by
  unfold truthfulFirst
  split_ifs
  · exact hx k
  · exact le_min (hb k) (hx k)

/-- **p. 191** (Krishna): raising a first bid that is below the value of the first unit to this
value, and lowering the other bids to the marginal values, never hurts. -/
theorem truthfulFirst_payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = truthfulFirst (B i) x) (hne : ∀ j, j ≠ i → B' j = B j) {k₀ : Fin K}
    (hk₀ : (k₀ : ℕ) = 0) (h₀ : B i k₀ < x k₀)
    (hover : ∀ l j : Fin K, (j : ℕ) ≠ 0 → B i l = B i j → x l < B i l → x j ≤ B i j) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  have hK := Fin.pos k₀
  have hle0 : ∀ k : Fin K, k₀ ≤ k := fun k => Fin.mk_le_of_le_val (by omega)
  have hB'0 : B' i k₀ = x k₀ := by rw [hi, truthfulFirst, ite_eq_left hk₀]
  have hB'k : ∀ k : Fin K, k ≠ k₀ → B' i k = min (B i k) (x k) := fun k hk => by
    rw [hi, truthfulFirst, ite_eq_right fun h => hk (Fin.ext (h.trans hk₀.symm))]
  have hB'x : ∀ k, B' i k ≤ x k := fun k => by rw [hi]; exact truthfulFirst_le _ _ k
  have hoth : ∀ c : ι × Fin K, c ≠ (i, k₀) → B' c.1 c.2 ≤ B c.1 c.2 := fun c hc => by
    by_cases h : c.1 = i
    · have h1 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext h h2)
      rw [h, hB'k _ h1]
      exact min_le_left _ _
    · rw [hne _ h]
  set p := clearingPrice B with hp
  have hnonneg := uniformPrice_payoff_nonneg hB' hB'x
  rcases lt_or_ge (B i k₀) p with h1 | h1
  · -- nothing is won with the bids `b`
    rw [uniformPrice_payoff_eq_zero hB x fun k => (hB i (hle0 k)).trans_lt h1]
    exact hnonneg
  rcases lt_or_ge p (clearingPrice B') with h2 | h2
  · -- there are `K` higher rival bids
    refine (tieAverage_eq (a := 0) fun S hS => ?_).trans_le hnonneg
    have hu : units S i = 0 := by
      by_contra hu
      rw [lt_clearingPrice_iff hK] at h2
      have h3 : ¬ K + 1 ≤ bidsAbove B p := fun h =>
        absurd ((lt_clearingPrice_iff hK B p).2 h) (lt_irrefl _)
      have h4 : ¬ p < B i k₀ := fun h => h3 (h2.trans (Finset.card_le_card fun c hc => by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hc0 : c = (i, k₀)
        · rw [hc0]; exact h
        · exact (Finset.mem_filter.1 hc).2.trans_le (hoth c hc0)))
      have h5 : (Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2).erase (i, k₀) ⊆ S :=
        fun c hc => by
          obtain ⟨hc0, hc1⟩ := Finset.mem_erase.1 hc
          by_contra hcS
          have := (hS.clearingPrice_spec hK).1 c hcS
          exact absurd ((Finset.mem_filter.1 hc1).2.trans_le (hoth c hc0)) (not_lt.2 this)
      have h6 : K ≤ ((Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2).erase
          (i, k₀)).card := by
        have := Finset.pred_card_le_card_erase (a := (i, k₀))
          (s := Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2)
        exact (Nat.le_sub_one_of_lt h2).trans this
      have h7 := Finset.eq_of_subset_of_card_le h5 (hS.card.trans_le h6)
      obtain ⟨l, -, hl⟩ := exists_won_ge (S := S) (i := i) (k := k₀) (by omega)
      rw [← h7] at hl
      obtain ⟨hl0, hl1⟩ := Finset.mem_erase.1 hl
      have h8 := (Finset.mem_filter.1 hl1).2.trans_le (hoth _ hl0)
      exact h4 (h8.trans_le (hB i (hle0 l)))
    change totalValue x (units S i) - (units S i : ℝ) * clearingPrice B = 0
    rw [hu, totalValue_zero]
    simp
  by_cases hv : ∃ j : Fin K, (j : ℕ) ≠ 0 ∧ B i j = p ∧ p < x j
  · obtain ⟨j, hj0, hj1, hj2⟩ := hv
    have hnov : ∀ l, B i l = p → p ≤ x l := fun l hl => by
      by_contra h
      exact absurd (hover l j hj0 (hl.trans hj1.symm) (by rw [hl]; exact not_le.1 h))
        (not_le.2 (hj1 ▸ hj2))
    have hpp : clearingPrice B' = p := by
      refine le_antisymm h2 ?_
      have h3 := (le_clearingPrice_iff hK B p).1 le_rfl
      refine (le_clearingPrice_iff hK B' p).2 (h3.trans (Finset.card_le_card fun c hc => ?_))
      have hc1 := (Finset.mem_filter.1 hc).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hci : c.1 = i
      · rw [hci] at hc1 ⊢
        by_cases hc2 : c.2 = k₀
        · rw [hc2, hB'0]; exact h1.trans h₀.le
        · rw [hB'k _ hc2]
          refine le_min hc1 ?_
          rcases hc1.eq_or_lt with h | h
          · exact hnov _ h.symm
          · refine hj2.le.trans (hx ?_)
            by_contra h'
            exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
      · rwa [hne _ hci]
    have hcmp : ∀ c : ι × Fin K, c ≠ (i, k₀) → (p < B c.1 c.2 ↔ p < B' c.1 c.2) ∧
        (p ≤ B c.1 c.2 ↔ p ≤ B' c.1 c.2) := fun c hc => by
      refine ⟨⟨fun h => ?_, fun h => h.trans_le (hoth c hc)⟩,
        fun h => ?_, fun h => h.trans (hoth c hc)⟩
      · by_cases hci : c.1 = i
        · have hc2 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext hci h2)
          rw [hci] at h ⊢
          rw [hB'k _ hc2]
          refine lt_min h (hj2.trans_le (hx ?_))
          by_contra h'
          exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
        · rwa [hne _ hci]
      · by_cases hci : c.1 = i
        · have hc2 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext hci h2)
          rw [hci] at h ⊢
          rw [hB'k _ hc2]
          refine le_min h ?_
          rcases h.eq_or_lt with h | h
          · exact hnov _ h.symm
          · refine hj2.le.trans (hx ?_)
            by_contra h'
            exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
        · rwa [hne _ hci]
    rcases h1.eq_or_lt with h3 | h3
    · -- the first bid is tied
      rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, hpp, ← hp]
      refine tieAverage_raise hK (s₀ := (i, k₀)) hp.symm hpp h3.symm
        (by change p < B' i k₀; rw [hB'0]; exact h3 ▸ h₀) hcmp _ fun S hS hs t ht htp => ?_
      -- the units won after an exchange
      have h4 : units (insert (i, k₀) (S.erase t)) i = units S i ∨
          units (insert (i, k₀) (S.erase t)) i = units S i + 1 := by
        have h5 : (i, k₀) ∉ (S.erase t).filter fun c => c.1 = i := fun h =>
          hs (Finset.mem_of_mem_erase (Finset.mem_filter.1 h).1)
        have h6 : units (insert (i, k₀) (S.erase t)) i =
            ((S.erase t).filter fun c => c.1 = i).card + 1 := by
          rw [units, Finset.filter_insert]
          simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem h5]
        rw [h6, Finset.filter_erase, Finset.card_erase_eq_ite]
        split_ifs with h7
        · have : 0 < (S.filter fun c => c.1 = i).card := Finset.card_pos.2 ⟨t, h7⟩
          left
          rw [units]
          omega
        · right
          rfl
      rcases h4 with h4 | h4
      · rw [h4]
      · rw [h4]
        have h5 : units S i < K := by
          have := units_le (insert (i, k₀) (S.erase t)) i
          omega
        rw [totalValue_succ (fun k => x k - p) ⟨units S i, h5⟩]
        refine le_add_of_nonneg_right (sub_nonneg.2 (hnov _ ?_))
        -- the exchanged set is winning as well
        have hw : IsWinning B (insert (i, k₀) (S.erase t)) := by
          have hs1 := hS.clearingPrice_spec hK
          refine ⟨?_, fun s hs2 u hu => ?_⟩
          · rw [Finset.card_insert_of_notMem fun h => hs (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem ht, hS.card]
            omega
          · have h6 : p ≤ B s.1 s.2 := by
              rcases Finset.mem_insert.1 hs2 with rfl | h
              · exact h1
              · exact hs1.2.1 s (Finset.mem_of_mem_erase h)
            refine le_trans ?_ h6
            by_cases hut : u = t
            · rw [hut, htp]
            · refine hs1.1 u fun h => hu (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hut, h⟩))
        have h6 := hw.clearingPrice_le hB (i := i) (k := ⟨units S i, h5⟩)
          (by rw [h4]; exact Nat.lt_succ_self _)
        exact le_antisymm ((hB i (hle0 _)).trans h3.ge) h6
    · refine (uniformPrice_payoff_congr (p := p) hp.symm (fun l k => ?_) (fun l k => ?_)
        i x).2.2.ge
      · by_cases hlk : (l, k) = (i, k₀)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hlk
          exact ⟨fun _ => by rw [hB'0]; exact h3.trans h₀, fun _ => h3⟩
        · exact (hcmp _ hlk).1
      · by_cases hlk : (l, k) = (i, k₀)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hlk
          exact ⟨fun _ => by rw [hB'0]; exact h1.trans h₀.le, fun _ => h1⟩
        · exact (hcmp _ hlk).2
  · push Not at hv
    have := uniformPrice_payoff_le_of_units (e := 0) (b := B) (b' := B') (i := i) (x := x)
      fun S S' hS hS' k => by
        rw [add_zero, ← hp]
        by_cases h' : (k : ℕ) < units S' i
        · simp only [h', ↓reduceIte]
          have h4 := (hS'.clearingPrice_le hB' h').trans (hB'x k)
          split_ifs <;> linarith
        · simp only [h', ↓reduceIte]
          split_ifs with h
          · have h4 := hS.clearingPrice_le hB h
            have h5 := hS'.le_clearingPrice hB' (not_lt.1 h')
            by_cases hk : k = k₀
            · rw [hk, hB'0] at h5
              linarith
            · rw [hB'k k hk] at h5
              rcases h4.eq_or_lt with h6 | h6
              · have := hv k (fun h => hk (Fin.ext (h.trans hk₀.symm))) h6.symm
                linarith
              · rcases min_choice (B i k) (x k) with h7 | h7
                · rw [h7] at h5; linarith
                · rw [h7] at h5; linarith
          · exact le_rfl
    simpa using this

/-- **p. 191** (Krishna), made precise: "a bid that is less than the value of the first unit is
weakly dominated". Suppose that bidder `i` with the values `x` submits a bid vector `b` with `b_1 <
x_1`, and that no excessive bid `b_l > x_l` is equal to a bid for a later unit than the first that
is below the value of this unit. Then `b` is weakly dominated by the bid vector with the first bid
`x_1` and the other bids `min {b_k, x_k}`; if there are no excessive bids only the first bid
changes. -/
theorem claim_13_first_unit (i : ι) (x b : BidVec K) {k₀ : Fin K} (hk₀ : (k₀ : ℕ) = 0)
    (h₀ : b.1 k₀ < x.1 k₀)
    (hover : ∀ l j : Fin K, (j : ℕ) ≠ 0 → b.1 l = b.1 j → x.1 l < b.1 l → x.1 j ≤ b.1 j) :
    BidDominates (uniformPrice ι K) i x.1 ⟨truthfulFirst b.1 x.1,
      truthfulFirst_antitone b.2.1 x.2.1, truthfulFirst_nonneg b.2.2 x.2.2⟩ b := by
  set b' : BidVec K := ⟨truthfulFirst b.1 x.1, truthfulFirst_antitone b.2.1 x.2.1,
    truthfulFirst_nonneg b.2.2 x.2.2⟩ with hb'
  have hK := Fin.pos k₀
  refine ⟨fun c => truthfulFirst_payoff_le (bidsWith_antitone c i b) (bidsWith_antitone c i b')
    x.2.1 (by rw [bidsWith_self, bidsWith_self])
    (fun j hj => by rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj]) hk₀
    (by rwa [bidsWith_self]) (by rwa [bidsWith_self]), ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨q, hq1, hq2⟩ := exists_between h₀
  have hq0 : 0 ≤ q := (b.2.2 k₀).trans hq1.le
  refine ⟨oneRival j q hq0, ?_⟩
  set c : ι → BidVec K := oneRival j q hq0
  have hb0 : b'.1 k₀ = x.1 k₀ := ite_eq_left hk₀
  have hpr : clearingPrice (bidsWith c i b') = q :=
    oneRival_price hj hq0 (k₀ := k₀) (by rw [hb0]; exact hq2.le)
  -- without winning, the payoff is zero
  have hzero : (uniformPrice ι K).payoff (bidsWith c i b) i (totalValue x.1) = 0 := by
    rw [uniformPrice_payoff_eq]
    refine tieAverage_eq fun S hS => Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => ?_
    exfalso
    have h1 := hS.competing_le (bidsWith_antitone c i b) hk
    have h2 := le_competing_of_ne (b := bidsWith c i b) hj (bidsWith_antitone c i b j) (Fin.rev k)
    rw [bidsWith_self] at h1
    rw [bidsWith_of_ne _ hj] at h2
    have h3 : (c j).1 (Fin.rev k) = q := by simp [c, oneRival, flatBid]
    have h4 : b.1 k ≤ b.1 k₀ := b.2.1 (Fin.mk_le_of_le_val (by omega))
    linarith
  rw [hzero, uniformPrice_payoff_eq]
  refine (tieAverage_const (bidsWith c i b') 0).symm.trans_lt
    (tieAverage_lt_of_forall fun _ S _ hS => ?_)
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
  · split_ifs with hk
    · have := hS.clearingPrice_le (bidsWith_antitone c i b') hk
      rw [bidsWith_self] at this
      exact sub_nonneg.2 (this.trans (truthfulFirst_le _ _ _))
    · exact le_rfl
  · have h1 : (k₀ : ℕ) < units S i := by
      by_contra h
      have := hS.le_clearingPrice (bidsWith_antitone c i b') (not_lt.1 h)
      rw [hpr, bidsWith_self, hb0] at this
      linarith
    simp only [h1, ↓reduceIte]
    rw [hpr]
    linarith

/-! ### Undominated bids -/

/-- If one rival bids `q` for all units and the others bid `0`, a bidder none of whose bids is `q`
wins the units with bids above `q` at the price `q`. -/
theorem oneRival_payoff {i j : ι} (hij : j ≠ i) {q : ℝ} (hq : 0 ≤ q) (x : Fin K → ℝ) {b : BidVec K}
    (hb : ∀ k, b.1 k ≠ q) :
    (uniformPrice ι K).payoff (bidsWith (oneRival j q hq) i b) i (totalValue x) =
      ∑ k, if q < b.1 k then x k - q else 0 := by
  set c : ι → BidVec K := oneRival j q hq with hc
  have hcomp : ∀ m, competing (bidsWith c i b) i m = q := fun m => by
    have h1 : bidsWith c i b j m = q := by
      rw [bidsWith_of_ne _ hij]; simp [hc, oneRival, flatBid]
    rw [competing_eq_of_ne hij (bidsWith_antitone c i b j) fun l h1' h2 m' => ?_, h1]
    rw [h1, bidsWith_of_ne _ h1']
    exact oneRival_le j hq l m'
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) < units S i
  · have h1 := hS.competing_le (bidsWith_antitone c i b) h
    rw [hcomp, bidsWith_self] at h1
    have h2 : clearingPrice (bidsWith c i b) = q := oneRival_price hij hq (k₀ := k) h1
    simp only [h, lt_of_le_of_ne h1 (hb k).symm, ↓reduceIte, h2]
  · have h1 := hS.le_competing (bidsWith_antitone c i b) (not_lt.1 h)
    rw [hcomp, bidsWith_self] at h1
    simp only [h, not_lt.2 h1, ↓reduceIte]

/-- The bid vector that offers `M` for each of the first `n` units and `0` for the others. -/
noncomputable def stepBid (K n : ℕ) (M : ℝ) (hM : 0 ≤ M) : BidVec K :=
  ⟨fun k => if (k : ℕ) < n then M else 0, fun k l hkl => by
    have : (k : ℕ) ≤ l := hkl
    dsimp only
    split_ifs
    · exact le_rfl
    · omega
    · exact hM
    · exact le_rfl, fun k => by dsimp only; split_ifs <;> [exact hM; exact le_rfl]⟩

/-- One rival takes `K - k` units at any price below `M`, and the others bid `0`. If the first `k`
bids of bidder `i` are positive and the next one is less than `M`, he wins `k` units, and the price
is his own next bid. -/
theorem stepRival_payoff {i j : ι} (hij : j ≠ i) {M : ℝ} (hM : 0 ≤ M) (x : Fin K → ℝ) {b : BidVec K}
    {k : Fin K} (hk : (k : ℕ) ≠ 0) (h1 : ∀ l : Fin K, l < k → 0 < b.1 l) (h2 : b.1 k < M) :
    (uniformPrice ι K).payoff (bidsWith (fun l => if l = j then stepBid K (K - k) M hM else
      flatBid K 0 le_rfl) i b) i (totalValue x) =
        ∑ l : Fin K, if l < k then x l - b.1 k else 0 := by
  set c : ι → BidVec K := fun l => if l = j then stepBid K (K - k) M hM else flatBid K 0 le_rfl
    with hc
  have hcomp : ∀ m : Fin K, competing (bidsWith c i b) i (Fin.rev m) = if k ≤ m then M else 0 :=
    fun m => by
      have h3 : bidsWith c i b j (Fin.rev m) = if k ≤ m then M else 0 := by
        rw [bidsWith_of_ne _ hij]
        simp only [hc, ↓reduceIte, stepBid, Fin.val_rev]
        have hm := m.2
        by_cases h : k ≤ m
        · have : (k : ℕ) ≤ m := h
          simp only [h, ↓reduceIte]
          exact ite_eq_left (by omega)
        · have : ¬ (k : ℕ) ≤ m := h
          simp only [h, ↓reduceIte]
          exact ite_eq_right (by omega)
      rw [competing_eq_of_ne hij (bidsWith_antitone c i b j) fun l h1' h2 m' => ?_, h3]
      rw [h3, bidsWith_of_ne _ h1']
      simp only [hc, h2, ↓reduceIte, flatBid]
      split_ifs <;> [exact hM; exact le_rfl]
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => ?_
  have hu : units S i = k := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have h3 := hS.competing_le (bidsWith_antitone c i b) h
      rw [hcomp, bidsWith_self] at h3
      simp only [le_refl, ↓reduceIte] at h3
      linarith
    · have h3 := hS.le_competing (bidsWith_antitone c i b) (i := i)
        (k := ⟨units S i, h.trans k.2⟩) le_rfl
      have h4 : (⟨units S i, h.trans k.2⟩ : Fin K) < k := h
      rw [hcomp, bidsWith_self] at h3
      simp only [not_le.2 h4, ↓reduceIte] at h3
      linarith [h1 _ h4]
  have hk1 : (k : ℕ) - 1 < K := (Nat.sub_le _ _).trans_lt k.2
  have hpr : clearingPrice (bidsWith c i b) = b.1 k := by
    have h3 := (claim_12_price_a (bidsWith_antitone c i b) hS (i := i) (k := ⟨k - 1, hk1⟩)
      (by rw [hu]; change (k : ℕ) = k - 1 + 1; omega)).1 k (by change (k : ℕ) = k - 1 + 1; omega)
    have h4 : ¬ k ≤ (⟨k - 1, hk1⟩ : Fin K) := fun h => by
      have h5 : (k : ℕ) ≤ k - 1 := h
      omega
    rw [h3, hcomp, bidsWith_self]
    simp only [h4, ↓reduceIte]
    exact max_eq_left (b.2.2 k)
  rw [hpr, hu]
  rfl

/-- **p. 191** (Krishna), the converse of the two statements on dominated bids: a bid vector with
`b_1 = x_1` and `b_k ≤ x_k` for all `k` is not weakly dominated. -/
theorem claim_13_undominated_of_le (i : ι) (x b : BidVec K)
    (h₀ : ∀ k : Fin K, (k : ℕ) = 0 → b.1 k = x.1 k) (hle : ∀ k, b.1 k ≤ x.1 k) :
    BidUndominated (uniformPrice ι K) i x.1 b := by
  rintro ⟨a, hweak, c, hc⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hflat : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∃ q, s < q ∧ q < t ∧
      (∑ k, if q < b.1 k then x.1 k - q else 0) ≤ ∑ k, if q < a.1 k then x.1 k - q else 0 := by
    intro s t hs hst
    obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, s < q ∧ q < t ∧ (∀ k, b.1 k ≠ q) ∧ ∀ k, a.1 k ≠ q := by
      obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite hst).exists_notMem_finset
        (Finset.univ.image b.1 ∪ Finset.univ.image a.1)
      rw [Finset.mem_union, not_or] at hn
      exact ⟨q, hq.1, hq.2, fun k hk => hn.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩),
        fun k hk => hn.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩
    have h := hweak (oneRival j q (hs.trans hq1.le))
    rw [oneRival_payoff hj _ _ hq3.1, oneRival_payoff hj _ _ hq3.2] at h
    exact ⟨q, hq1, hq2, h⟩
  have key : ∀ n : ℕ, ∀ k : Fin K, (k : ℕ) = n → a.1 k = b.1 k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hkn
      have ih' : ∀ l : Fin K, l < k → a.1 l = b.1 l := fun l hl =>
        ih l (by have : (l : ℕ) < k := hl; omega) l rfl
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · by_cases hk : (k : ℕ) = 0
        · -- a first bid above the value
          obtain ⟨q, hq1, hq2, hq3⟩ := hflat (b.2.2 k) h
          rw [h₀ k hk] at hq1
          have hall : ∀ l, x.1 l ≤ x.1 k := fun l => x.2.1 (Fin.mk_le_of_le_val (by omega))
          have h1 : (∑ l, if q < b.1 l then x.1 l - q else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => ite_eq_right fun hl => by
              linarith [hle l, hall l]
          have h2 : (∑ l, if q < a.1 l then x.1 l - q else 0) < 0 := by
            refine Finset.sum_neg' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
            · split_ifs
              · linarith [hall l]
              · exact le_rfl
            · simp only [hq2, ↓reduceIte]
              linarith
          linarith
        · -- a later bid that raises the price
          have hb' : ∀ l : Fin K, l < k → 0 < b.1 l := fun l hl => by
            rw [← ih' l hl]
            exact ((b.2.2 k).trans_lt h).trans_le (a.2.1 hl.le)
          have hM : 0 ≤ a.1 k + 1 := by linarith [a.2.2 k]
          have h1 := hweak fun l => if l = j then stepBid K (K - k) (a.1 k + 1) hM else
            flatBid K 0 le_rfl
          rw [stepRival_payoff hj hM _ hk hb' (by linarith),
            stepRival_payoff hj hM _ hk (fun l hl => by rw [ih' l hl]; exact hb' l hl)
              (by linarith)] at h1
          refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_)
            ⟨⟨0, Fin.pos k⟩, Finset.mem_univ _, ?_⟩))
          · split_ifs
            · linarith
            · exact le_rfl
          · have h2 : (⟨0, Fin.pos k⟩ : Fin K) < k := Nat.pos_of_ne_zero hk
            simp only [h2, ↓reduceIte]
            linarith
      · -- a bid that loses a unit which the original bid wins
        obtain ⟨q, hq1, hq2, hq3⟩ := hflat (a.2.2 k) h
        refine absurd hq3 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩))
        · by_cases hl : l < k
          · rw [ih' l hl]
          · have h1 : ¬ q < a.1 l := not_lt.2 ((a.2.1 (not_lt.1 hl)).trans hq1.le)
            simp only [h1, ↓reduceIte]
            split_ifs with h2
            · linarith [hle l]
            · exact le_rfl
        · have h1 : ¬ q < a.1 k := not_lt.2 hq1.le
          simp only [h1, hq2, ↓reduceIte]
          linarith [hle k]
  have : a = b := Subtype.ext (funext fun k => key k k rfl)
  rw [this] at hc
  exact lt_irrefl _ hc

/-- **p. 191** (Krishna): the undominated bid vectors. If no excessive bid `b_l > x_l` is equal to a
bid that is below the value of its unit, then `b` is undominated if and only if `b_1 = x_1` and
`b_k ≤ x_k` for all `k`. -/
theorem claim_13_undominated_iff (i : ι) (x b : BidVec K)
    (hover : ∀ l j : Fin K, b.1 l = b.1 j → x.1 l < b.1 l → x.1 j ≤ b.1 j) :
    BidUndominated (uniformPrice ι K) i x.1 b ↔
      (∀ k : Fin K, (k : ℕ) = 0 → b.1 k = x.1 k) ∧ ∀ k, b.1 k ≤ x.1 k := by
  refine ⟨fun h => ?_, fun h => claim_13_undominated_of_le i x b h.1 h.2⟩
  have h1 : ∀ k, b.1 k ≤ x.1 k := fun k => not_lt.1 fun hk => by
    obtain ⟨b', hb', -⟩ := claim_13_overbid i x b hk fun j hj =>
      (hover k j hj.symm hk).trans_eq hj
    exact h ⟨b', hb'⟩
  refine ⟨fun k hk => le_antisymm (h1 k) (not_lt.1 fun hlt => h ⟨_, claim_13_first_unit i x b hk hlt
    fun l j _ => hover l j⟩), h1⟩

/-- **p. 191** (Krishna), for two units: the undominated bid vectors are exactly those with
`b_1 = x_1` and `b_2 ≤ x_2`. -/
theorem claim_13_undominated_two (i : ι) (x b : BidVec 2) :
    BidUndominated (uniformPrice ι 2) i x.1 b ↔ b.1 0 = x.1 0 ∧ b.1 1 ≤ x.1 1 := by
  have hx : x.1 1 ≤ x.1 0 := x.2.1 (by decide)
  have hb : b.1 1 ≤ b.1 0 := b.2.1 (by decide)
  constructor
  · intro h
    have h1 : x.1 0 ≤ b.1 0 := not_lt.1 fun hlt => h ⟨_, claim_13_first_unit i x b (k₀ := 0) rfl hlt
      fun l j hj hlj hl => by
        obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j fun h => hj (by rw [h]; rfl)
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> linarith⟩
    have h2 : ∀ l, b.1 l ≤ x.1 l := fun l => not_lt.1 fun hl => by
      obtain ⟨b', hb', -⟩ := claim_13_overbid i x b hl fun j hj => by
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> linarith
      exact h ⟨b', hb'⟩
    exact ⟨le_antisymm (h2 0) h1, h2 1⟩
  · rintro ⟨h1, h2⟩
    refine claim_13_undominated_of_le i x b (fun k hk => ?_) (Fin.forall_fin_two.2 ⟨h1.le, h2⟩)
    obtain rfl : k = 0 := Fin.ext hk
    exact h1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ties and weakly dominated bids

Krishna, *Auction Theory*, §13.4 (p. 191) says that in a uniform-price auction bids above the
marginal values, and first bids below the value of the first unit, are weakly dominated. The modules
`BidDominance` and `FirstUnitBids` prove this unless an excessive bid is equal to a bid that is
below the value of its unit.

This proviso is needed. `claim_13_dominated_printed_false`: with three units and two bidders, the
bids `(5, 5, 5)` of a bidder with the values `(10, 10, 4)` are not weakly dominated, although the
first bid is below and the third bid above the marginal value. The reason is the lottery among tied
bids: if the rival bids `5` as well, the third bid of `5` makes it more likely that the bidder wins
two units.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-- The sets of three bids that contain `U` and are contained in `V`. -/
def tiedSets (U V : Finset (Fin 2 × Fin 3)) : Finset (Finset (Fin 2 × Fin 3)) :=
  (Finset.univ.powersetCard 3).filter fun S => U ⊆ S ∧ S ⊆ V

/-- The payoff of the first of two bidders if the clearing price is `p`, `U` is the set of the
bids above `p` and `V` the set of the bids that are at least `p`. -/
theorem tied_payoff {B : Fin 2 → Fin 3 → ℝ} {p : ℝ} {U V : Finset (Fin 2 × Fin 3)}
    (hU : ∀ c, c ∈ U ↔ p < B c.1 c.2) (hV : ∀ c, c ∈ V ↔ p ≤ B c.1 c.2) (h1 : U.card ≤ 3)
    (h2 : 4 ≤ V.card) (x : Fin 3 → ℝ) :
    (uniformPrice (Fin 2) 3).payoff B 0 (totalValue x) =
      ∑ n ∈ Finset.range 4, ((tiedSets U V).card : ℝ)⁻¹ *
        (((tiedSets U V).filter fun S => units S 0 = n).card : ℝ) * (totalValue x n - n * p) := by
  have e1 : (Finset.univ.filter fun c : Fin 2 × Fin 3 => p < B c.1 c.2) = U := by
    ext c; simp [hU]
  have e2 : (Finset.univ.filter fun c : Fin 2 × Fin 3 => p ≤ B c.1 c.2) = V := by
    ext c; simp [hV]
  have hp : clearingPrice B = p :=
    orderStat_eq_of_card (by omega) (succ_le_card_bids (by omega)) (by rw [e2]; exact h2)
      (by rw [e1]; omega)
  have hw : winningSets B = tiedSets U V := by
    ext S
    rw [mem_winningSets, isWinning_iff_of_threshold (q := p) (by rw [e1]; exact h1)
      (by rw [e2]; omega), tiedSets, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨Finset.subset_univ _, h3⟩, fun c hc => h4 c ((hU c).1 hc),
        fun c hc => (hV c).2 (h5 c hc)⟩
    · rintro ⟨⟨-, h3⟩, h4, h5⟩
      exact ⟨h3, fun c hc => h4 ((hU c).2 hc), fun c hc => (hV c).1 (h5 hc)⟩
  rw [MultiunitFormat.payoff_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [unitProb, tieAverage, hw]
  have h3 : (∑ S ∈ tiedSets U V, if units S 0 = n then (1 : ℝ) else 0) =
      (((tiedSets U V).filter fun S => units S 0 = n).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h3]
  change _ * (_ - (n : ℝ) * clearingPrice B) = _
  rw [hp]

theorem totalValue_three (x : Fin 3 → ℝ) : totalValue x 0 = 0 ∧ totalValue x 1 = x 0 ∧
    totalValue x 2 = x 0 + x 1 ∧ totalValue x 3 = x 0 + x 1 + x 2 := by
  simp [totalValue, Fin.sum_univ_three]

/-- The three bids of the first bidder. -/
def ownBids : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2)}

/-- The values `(10, 10, 4)`. -/
noncomputable def tieValue : BidVec 3 :=
  ⟨![10, 10, 4], Fin.antitone_iff_succ_le.2 fun k => by fin_cases k <;> norm_num,
    fun k => by fin_cases k <;> norm_num⟩

/-- The profile in which the first bidder bids `a` and the second one bids `5` for `n` units. -/
noncomputable def tieProfile (n : ℕ) (a : BidVec 3) : Fin 2 → Fin 3 → ℝ :=
  bidsWith (fun _ => stepBid 3 n 5 (by norm_num)) 0 a

theorem tieProfile_apply (n : ℕ) (a : BidVec 3) (k : Fin 3) :
    tieProfile n a 0 k = a.1 k ∧ tieProfile n a 1 k = if (k : ℕ) < n then 5 else 0 :=
  ⟨by rw [tieProfile, bidsWith_self], by rw [tieProfile, bidsWith_of_ne _ (by decide)]; rfl⟩

/-- The payoff at the values `(10, 10, 4)`, with the numbers of winning sets in which the first
bidder has one, two or three bids. -/
theorem tied_payoff_eq {B : Fin 2 → Fin 3 → ℝ} {p : ℝ} {U V : Finset (Fin 2 × Fin 3)}
    (hU : ∀ c, c ∈ U ↔ p < B c.1 c.2) (hV : ∀ c, c ∈ V ↔ p ≤ B c.1 c.2) (h1 : U.card ≤ 3)
    (h2 : 4 ≤ V.card) {N n₁ n₂ n₃ : ℕ} (hN : (tiedSets U V).card = N)
    (hn₁ : ((tiedSets U V).filter fun S => units S 0 = 1).card = n₁)
    (hn₂ : ((tiedSets U V).filter fun S => units S 0 = 2).card = n₂)
    (hn₃ : ((tiedSets U V).filter fun S => units S 0 = 3).card = n₃) :
    (uniformPrice (Fin 2) 3).payoff B 0 (totalValue tieValue.1) =
      (N : ℝ)⁻¹ * (n₁ * (10 - p) + n₂ * (20 - 2 * p) + n₃ * (24 - 3 * p)) := by
  obtain ⟨t0, t1, t2, t3⟩ := totalValue_three tieValue.1
  have hv : tieValue.1 0 = 10 ∧ tieValue.1 1 = 10 ∧ tieValue.1 2 = 4 := ⟨rfl, rfl, rfl⟩
  rw [hv.1] at t1 t2 t3
  rw [hv.2.1] at t2 t3
  rw [hv.2.2] at t3
  rw [tied_payoff hU hV h1 h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hN, hn₁, hn₂, hn₃, t0, t1, t2, t3]
  push_cast
  ring

/-- **p. 191** (Krishna), as printed, is false for three units: the bids `(5, 5, 5)` of a bidder
with the values `(10, 10, 4)` are not weakly dominated, although the first bid is less than the
value of the first unit and the third bid exceeds the value of the third unit. -/
theorem claim_13_dominated_printed_false :
    ∃ x b : BidVec 3, BidUndominated (uniformPrice (Fin 2) 3) 0 x.1 b ∧
      b.1 0 < x.1 0 ∧ x.1 2 < b.1 2 := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  refine ⟨tieValue, flatBid 3 5 h5, ?_, by norm_num [tieValue, flatBid],
    by norm_num [tieValue, flatBid]⟩
  rintro ⟨a, hweak, c, hc⟩
  have hv : tieValue.1 0 = 10 ∧ tieValue.1 1 = 10 ∧ tieValue.1 2 = 4 := ⟨rfl, rfl, rfl⟩
  have hij : (1 : Fin 2) ≠ 0 := by decide
  have hab : ∀ k, (flatBid 3 5 h5).1 k = 5 := fun _ => rfl
  -- the later bids are at most 5
  have hstep : ∀ k : Fin 3, (k : ℕ) ≠ 0 → a.1 k ≤ 5 := fun k hk => not_lt.1 fun h => by
    have hM : 0 ≤ a.1 k + 1 := by linarith
    have h1 := hweak fun l => if l = 1 then stepBid 3 (3 - k) (a.1 k + 1) hM else
      flatBid 3 0 le_rfl
    rw [stepRival_payoff hij hM _ hk (fun _ _ => by rw [hab]; norm_num) (by rw [hab]; linarith),
      stepRival_payoff hij hM _ hk (fun l hl => lt_of_lt_of_le (by linarith) (a.2.1 hl.le))
        (by linarith), hab] at h1
    refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩))
    · split_ifs
      · linarith
      · exact le_rfl
    · have h2 : (0 : Fin 3) < k := Nat.pos_of_ne_zero hk
      simp only [h2, ↓reduceIte]
      linarith
  have ha01 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have ha12 : a.1 2 ≤ a.1 1 := a.2.1 (by decide)
  -- the second bid is 5
  have ha1 : a.1 1 = 5 := by
    refine le_antisymm (hstep 1 (by decide)) (not_lt.1 fun h => ?_)
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_between_ne a.1 h
    have hq0 : 0 ≤ q := (a.2.2 1).trans hq1.le
    have h1 := hweak (oneRival 1 q hq0)
    rw [oneRival_payoff hij _ _ fun k => by rw [hab]; exact hq2.ne', oneRival_payoff hij _ _ hq3,
      Fin.sum_univ_three, Fin.sum_univ_three, hv.1, hv.2.1, hv.2.2] at h1
    simp only [hab, hq2, not_lt.2 hq1.le, not_lt.2 (ha12.trans hq1.le), ↓reduceIte] at h1
    split_ifs at h1 <;> linarith
  have ha2 := hstep 2 (by decide)
  have ha0 : 5 ≤ a.1 0 := ha1 ▸ ha01
  rcases ha2.eq_or_lt with h2 | h2
  · rcases ha0.eq_or_lt with h0 | h0
    · -- nothing has changed
      have : a = flatBid 3 5 h5 := Subtype.ext (funext fun k => by
        rw [hab]
        fin_cases k
        · exact h0.symm
        · exact ha1
        · exact h2)
      rw [this] at hc
      exact lt_irrefl _ hc
    · -- only the first bid is higher: against `(5, 0, 0)` the third unit is won more often
      have h1 := hweak fun _ => stepBid 3 1 5 h5
      have e1 := tied_payoff_eq (B := tieProfile 1 (flatBid 3 5 h5)) (p := 5) (U := ∅)
        (V := insert (1, 0) ownBids)
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab, ownBids])
        (by decide) (by decide) (N := 4) (n₁ := 0) (n₂ := 3) (n₃ := 1) (by decide) (by decide)
        (by decide) (by decide)
      have e2 := tied_payoff_eq (B := tieProfile 1 a) (p := 5) (U := {(0, 0)})
        (V := insert (1, 0) ownBids)
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0, ha1, h2])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.le, ha1, h2, ownBids])
        (by decide) (by decide) (N := 3) (n₁ := 0) (n₂ := 2) (n₃ := 1) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'
  · -- without the third bid, two units are won less often against `(5, 5, 0)`
    have h1 := hweak fun _ => stepBid 3 2 5 h5
    have e1 := tied_payoff_eq (B := tieProfile 2 (flatBid 3 5 h5)) (p := 5) (U := ∅)
      (V := insert (1, 0) (insert (1, 1) ownBids))
      (fun c => by
        obtain ⟨i, k⟩ := c
        fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab])
      (fun c => by
        obtain ⟨i, k⟩ := c
        fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab, ownBids])
      (by decide) (by decide) (N := 10) (n₁ := 3) (n₂ := 6) (n₃ := 1) (by decide) (by decide)
      (by decide) (by decide)
    rcases ha0.eq_or_lt with h0 | h0
    · have e2 := tied_payoff_eq (B := tieProfile 2 a) (p := 5) (U := ∅)
        (V := {(0, 0), (0, 1), (1, 0), (1, 1)})
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.symm, ha1, h2.le])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.symm, ha1, h2])
        (by decide) (by decide) (N := 4) (n₁ := 2) (n₂ := 2) (n₃ := 0) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'
    · have e2 := tied_payoff_eq (B := tieProfile 2 a) (p := 5) (U := {(0, 0)})
        (V := {(0, 0), (0, 1), (1, 0), (1, 1)})
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0, ha1, h2.le])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.le, ha1, h2])
        (by decide) (by decide) (N := 3) (n₁ := 1) (n₂ := 2) (n₃ := 0) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The gain from reducing a truthful bid

Krishna, *Auction Theory*, §13.4 (pp. 191-194): why a bidder in a uniform-price auction shades his
bids for the units after the first one.

* `interim_eq_integral`: the interim payoff in a sealed-bid auction with independent signals as an
  integral over the signals.
* `shadeBid b v ε k`: the bids for the units from unit `k` on are lowered to at most `v - ε`.
* `shade_payoff_le`, `shade_payoff_gain`: if the bid for unit `k` is its value `v`, then this
  costs at most `ε` per unit, and only if a rival bid is in `[v - ε, v)`; it gains `ε` on each of
  the units before `k` if exactly `K - k` rival bids are above `v` and the others are below `v - ε`
  (units are numbered from `0`).
* `shading_profitable`: hence a truthful bid for a unit after the first is not optimal if the second
  event has positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### Interim payoffs as integrals -/

omit [Fintype ι] in
/-- The bids of the others depend measurably on the signals. -/
theorem measurable_bidsWith {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) (i : ι) (a : BidVec K) :
    Measurable fun x : ∀ j, X j => bidsWith (playAt β x) i a := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [bidsWith_self]
    exact measurable_const
  · simp only [bidsWith_of_ne _ hj]
    exact measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j))

/-- With independent signals, the interim payoff of a bidder of type `t` who bids `a` is the
expected value of his payoff over the signals of the others. -/
theorem interim_eq_integral {A : MultiunitFormat ι K} (hA : A.IsMeasurable) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i))
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i) (a : BidVec K) :
    (A.privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∫ x, A.payoff (bidsWith (playAt β x) i a) i (totalValue (val i t).1) ∂(Measure.pi μ) := by
  have h1 : Measurable fun x : ∀ j, X j => (A.privateGame (SignalStructure.indep μ) val).payoff i
      (Function.update (playAt β x) i a) x :=
    hA.payoff i (measurable_bidsWith hβ i a) fun n => (measurable_totalValue n).comp
      (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
  refine (IncompleteGame.interim_indep μ (A.privateGame (SignalStructure.indep μ) val).payoff
    β i t a h1).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  change A.payoff _ i (totalValue (val i (Function.update x i t i)).1) = _
  rw [Function.update_self]
  rfl

/-! ### Shading a bid -/

/-- The bids for the units from unit `k` on are lowered to at most `v - ε`. -/
noncomputable def shadeBid (b : Fin K → ℝ) (v ε : ℝ) (k l : Fin K) : ℝ :=
  if k ≤ l then min (b l) (v - ε) else b l

theorem shadeBid_le (b : Fin K → ℝ) (v ε : ℝ) (k l : Fin K) : shadeBid b v ε k l ≤ b l := by
  unfold shadeBid
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem shadeBid_antitone {b : Fin K → ℝ} (hb : Antitone b) (v ε : ℝ) (k : Fin K) :
    Antitone (shadeBid b v ε k) := by
  intro l m hlm
  unfold shadeBid
  split_ifs with h1 h2 h2
  · exact min_le_min (hb hlm) le_rfl
  · exact (min_le_left _ _).trans (hb hlm)
  · exact absurd (h2.trans hlm) h1
  · exact hb hlm

/-- The bids of the others and the bidder's own bids above a level. -/
theorem card_filter_split (i : ι) (P : ι × Fin K → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun l : Fin K => P (i, l)).card +
      (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ P c).card := by
  have h1 : (Finset.univ.filter fun l : Fin K => P (i, l)).card =
      (Finset.univ.filter fun c : ι × Fin K => c.1 = i ∧ P c).card := by
    refine Finset.card_bij (fun l _ => (i, l)) (fun l hl => ?_) (fun _ _ _ _ h =>
      (Prod.ext_iff.1 h).2) fun c hc => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.1 hl).2⟩
    · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hc
      exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h2]; exact h3⟩,
        Prod.ext h2.symm rfl⟩
  rw [h1, ← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · exact Finset.disjoint_left.2 fun c h2 h3 =>
      (Finset.mem_filter.1 h3).2.1 (Finset.mem_filter.1 h2).2.1

variable [Nontrivial ι]

/-- If no rival bid is equal to the clearing price, the number of units won by bidder `i` does not
depend on how ties are broken: he wins the units not taken by the higher rival bids. -/
theorem units_of_no_tie (hK : 0 < K) {B : ι → Fin K → ℝ} {i : ι}
    (h : ∀ j, j ≠ i → ∀ l, B j l ≠ clearingPrice B) {S : Finset (ι × Fin K)} (hS : IsWinning B S) :
    (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2).card +
      units S i = K := by
  have hs := hS.clearingPrice_spec hK
  have h1 : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2) =
      S.filter fun c => ¬ c.1 = i := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      by_contra h3
      exact absurd (hs.1 c h3) (not_le.2 h2)
    · rintro ⟨h1, h2⟩
      exact ⟨h2, lt_of_le_of_ne (hs.2.1 c h1) (h c.1 h2 c.2).symm⟩
  rw [h1, units, add_comm, Finset.card_filter_add_card_filter_not, hS.card]

/-- The situation of a bidder with the values `x` who bids his value `v` for unit `k` and never more
than his values, and who lowers his bids from unit `k` on to at most `v - ε`. -/
structure Shading (B B' : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) (v ε : ℝ) (k : Fin K) : Prop where
  anti : ∀ j, Antitone (B j)
  anti' : ∀ j, Antitone (B' j)
  values : Antitone x
  le : ∀ l, B i l ≤ x l
  bid : B i k = v
  value : x k = v
  pos : 0 < ε
  own : ∀ l, B i l < v → B i l < v - ε
  shade : B' i = shadeBid (B i) v ε k
  others : ∀ j, j ≠ i → B' j = B j
  noTie : ∀ j, j ≠ i → ∀ l, B j l ≠ v

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- An instance: a bidder with the values `(2, 1)` who faces the bids `(3/2, 0)` lowers the bid for
the second unit from `1` to `1/2`. -/
theorem shading_instance : Shading (ι := Fin 2) (fun j => if j = 0 then ![2, 1] else ![3 / 2, 0])
    (fun j => if j = 0 then shadeBid ![2, 1] 1 (1 / 2) 1 else ![3 / 2, 0]) 0 ![2, 1] 1
      (1 / 2) 1 := by
  have h1 : Antitone (![2, 1] : Fin 2 → ℝ) := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i; norm_num
  have h2 : Antitone (![3 / 2, 0] : Fin 2 → ℝ) := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i; norm_num
  refine ⟨fun j => ?_, fun j => ?_, h1, fun l => ?_, ?_, ?_, by norm_num, fun l => ?_, ?_,
    fun j hj => ?_, fun j hj l => ?_⟩
  · split_ifs
    exacts [h1, h2]
  · split_ifs
    exacts [shadeBid_antitone h1 _ _ _, h2]
  · simp
  · simp
  · simp
  · fin_cases l <;> norm_num
  · simp
  · simp [hj]
  · fin_cases l <;> simp [hj]; norm_num

/-- The loss from shading is at most `ε` for each unit, and there is a loss only if some rival bid
is in `[v - ε, v)`. -/
theorem Shading.payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {v ε : ℝ} {k : Fin K}
    (h : Shading B B' i x v ε k) {e : ℝ} (he : 0 ≤ e)
    (hr : (∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B j l ∧ B j l < v) → ε ≤ e) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) + K * e := by
  have hK := Fin.pos k
  have hle : ∀ j l, B' j l ≤ B j l := fun j l => by
    by_cases hj : j = i
    · subst hj; rw [h.shade]; exact shadeBid_le _ _ _ _ _
    · rw [h.others j hj]
  have hB'x : ∀ l, B' i l ≤ x l := fun l => (hle i l).trans (h.le l)
  -- a changed bid was `v` and is now `v - ε`
  have hchg : ∀ l, B' i l = B i l ∨ k ≤ l ∧ B i l = v ∧ B' i l = v - ε := fun l => by
    rw [h.shade]
    unfold shadeBid
    split_ifs with hkl
    · rcases lt_or_ge (B i l) v with h1 | h1
      · exact Or.inl (min_eq_left (h.own l h1).le)
      · have h2 : B i l = v := le_antisymm ((h.anti i hkl).trans_eq h.bid) h1
        refine Or.inr ⟨hkl, h2, ?_⟩
        rw [h2]
        exact min_eq_right (by linarith [h.pos])
    · exact Or.inl rfl
  have hε := h.pos
  set p := clearingPrice B with hp
  have hpp : clearingPrice B' ≤ p := clearingPrice_mono hK hle
  have hK0 : (0 : ℝ) ≤ K * e := by positivity
  by_cases hsame : v < p ∨ p < v - ε
  · refine (uniformPrice_payoff_congr (p := p) hp.symm (fun j l => ?_) (fun j l => ?_)
      i x).2.2.ge.trans (le_add_of_nonneg_right hK0)
    · by_cases hj : j = i
      · subst hj
        rcases hchg l with h1 | ⟨-, h1, h2⟩
        · rw [h1]
        · rw [h1, h2]
          rcases hsame with h3 | h3
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · rw [h.others j hj]
    · by_cases hj : j = i
      · subst hj
        rcases hchg l with h1 | ⟨-, h1, h2⟩
        · rw [h1]
        · rw [h1, h2]
          rcases hsame with h3 | h3
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · rw [h.others j hj]
  push Not at hsame
  refine uniformPrice_payoff_le_of_units fun S S' hS hS' l => ?_
  rw [← hp]
  by_cases h' : (l : ℕ) < units S' i
  · simp only [h', ↓reduceIte]
    have h4 := (hS'.clearingPrice_le h.anti' h').trans (hB'x l)
    split_ifs <;> linarith
  · simp only [h', ↓reduceIte, zero_add]
    split_ifs with hw
    · have h4 := hS.clearingPrice_le h.anti hw
      have h5 := hS'.le_clearingPrice h.anti' (not_lt.1 h')
      rcases hchg l with h1 | ⟨h1, h2, h3⟩
      · -- an unchanged bid is tied: impossible unless a rival bid is close
        rw [h1] at h5
        have h6 : B i l = p := le_antisymm (h5.trans hpp) h4
        rcases hsame.1.eq_or_lt with h7 | h7
        · -- the price is `v` before and after the change
          have h8 : clearingPrice B' = v := le_antisymm (hpp.trans h7.le) (by
            rw [← h7, ← h6]; exact h5)
          have h9 := units_of_no_tie hK (fun j hj m => by rw [← hp, h7]; exact h.noTie j hj m) hS
          have h10 := units_of_no_tie hK (i := i) (fun j hj m => by
            rw [h8, h.others j hj]; exact h.noTie j hj m) hS'
          have h11 : (Finset.univ.filter fun c : ι × Fin K =>
              c.1 ≠ i ∧ clearingPrice B' < B' c.1 c.2) =
              Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ clearingPrice B < B c.1 c.2 := by
            refine Finset.filter_congr fun c _ => and_congr_right fun hc => ?_
            rw [h.others _ hc, h8, ← hp, h7]
          rw [h11] at h10
          omega
        · -- the bidder has no bid in `[v - ε, v)`
          exact absurd (h.own l (h6 ▸ h7)) (not_lt.2 (h6 ▸ hsame.2))
      · have h6 : x l ≤ v := (h.values h1).trans_eq h.value
        rcases hsame.1.eq_or_lt with h7 | h7
        · linarith
        · obtain ⟨j, m, hjm⟩ := exists_eq_clearingPrice hK B
          rw [← hp] at hjm
          have h8 : j ≠ i := fun hj => by
            rw [hj] at hjm
            exact absurd (h.own m (hjm ▸ h7)) (not_lt.2 (hjm ▸ hsame.2))
          have := hr ⟨j, h8, m, hjm ▸ hsame.2, hjm ▸ h7⟩
          linarith [hsame.2]
    · exact he

/-- If exactly `K - k` rival bids are above `v` and the others are below `v - ε`, shading reduces
the price by `ε`, and the bidder still wins the units before unit `k`. -/
theorem Shading.payoff_gain {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {v ε : ℝ} {k : Fin K}
    (h : Shading B B' i x v ε k)
    (hcard : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v < B c.1 c.2).card = K - k)
    (hr : ∀ j, j ≠ i → ∀ l, v - ε ≤ B j l → v < B j l) :
    (uniformPrice ι K).payoff B i (totalValue x) + k * ε ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  have hK := Fin.pos k
  have hkK : (k : ℕ) < K := k.2
  have hε := h.pos
  have hown : (Finset.univ.filter fun l : Fin K => l < k).card = k := by
    rw [← Fin.card_Iio k]
    congr 1
    ext l
    simp
  have hB'k : ∀ l, k ≤ l → B' i l ≤ v - ε := fun l hl => by
    rw [h.shade, shadeBid, ite_eq_left hl]
    exact min_le_right _ _
  have hB'l : ∀ l, l < k → B' i l = B i l := fun l hl => by
    rw [h.shade, shadeBid, ite_eq_right (not_le.2 hl)]
  have hBl : ∀ l, l ≤ k → v ≤ B i l := fun l hl => h.bid.ge.trans (h.anti i hl)
  have hp : clearingPrice B = v := by
    refine orderStat_eq_of_card (by omega) (succ_le_card_bids hK) ?_ (Nat.lt_succ_of_le ?_)
    · rw [card_filter_split i]
      dsimp only
      have h1 : (k : ℕ) + 1 ≤ (Finset.univ.filter fun l : Fin K => v ≤ B i l).card := by
        rw [← Fin.card_Iic k]
        exact Finset.card_le_card fun l hl =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hBl l (Finset.mem_Iic.1 hl)⟩
      have h2 : K - (k : ℕ) ≤
          (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v ≤ B c.1 c.2).card := by
        rw [← hcard]
        exact Finset.card_le_card fun c hc => by
          obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4.le⟩
      omega
    · rw [card_filter_split i, hcard]
      dsimp only
      have h1 : (Finset.univ.filter fun l : Fin K => v < B i l).card ≤ k := by
        rw [← hown]
        refine Finset.card_le_card fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra h2
        exact absurd ((h.anti i (not_lt.1 h2)).trans_eq h.bid)
          (not_le.2 (Finset.mem_filter.1 hl).2)
      omega
  have hp' : clearingPrice B' ≤ v - ε := by
    refine not_lt.1 fun h1 => ?_
    rw [lt_clearingPrice_iff hK, bidsAbove, card_filter_split i] at h1
    dsimp only at h1
    have h2 : (Finset.univ.filter fun l : Fin K => v - ε < B' i l).card ≤ k := by
      rw [← hown]
      refine Finset.card_le_card fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra h2
      exact absurd (hB'k l (not_lt.1 h2)) (not_le.2 (Finset.mem_filter.1 hl).2)
    have h3 : (Finset.univ.filter fun c : ι × Fin K => c.1 ≠ i ∧ v - ε < B' c.1 c.2).card ≤
        K - k := by
      rw [← hcard]
      refine Finset.card_le_card fun c hc => ?_
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hc
      rw [h.others _ h4] at h5
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, hr _ h4 _ h5.le⟩
    omega
  have hB'x : ∀ l, B' i l ≤ x l := fun l => by
    rw [h.shade]; exact (shadeBid_le _ _ _ _ _).trans (h.le l)
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, ← le_sub_iff_add_le]
  refine tieAverage_le fun S _ => ?_
  rw [le_sub_iff_add_le]
  refine le_tieAverage fun S' hS' => ?_
  have h1 : (k : ℝ) * ε = ∑ l : Fin K, if l < k then ε else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, hown, nsmul_eq_mul]
  rw [h1, totalValue, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [hp]
  by_cases hl : l < k
  · have h2 : (l : ℕ) < units S' i := by
      by_contra h2
      have := hS'.le_clearingPrice h.anti' (not_lt.1 h2)
      rw [hB'l l hl] at this
      linarith [hBl l hl.le]
    simp only [hl, h2, ↓reduceIte]
    have h3 := (hBl l hl.le).trans (h.le l)
    split_ifs <;> linarith
  · simp only [hl, ↓reduceIte, add_zero]
    have h2 : x l ≤ v := (h.values (not_lt.1 hl)).trans_eq h.value
    have h3 : (0 : ℝ) ≤ if (l : ℕ) < units S' i then x l - clearingPrice B' else 0 := by
      split_ifs with h4
      · exact sub_nonneg.2 ((hS'.clearingPrice_le h.anti' h4).trans (hB'x l))
      · exact le_rfl
    refine le_trans ?_ h3
    split_ifs <;> linarith

/-! ### Truthful bids for later units are not optimal -/

omit [Fintype ι] [Nontrivial ι] [DecidableEq ι] in
/-- The events in which some rival bid is in `[v - ε, v)` have small probability for small `ε`. -/
theorem exists_small_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Finite ι] {B : Ω → ι → Fin K → ℝ} (hB : Measurable B) (i : ι) (v : ℝ) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ε < δ ∧
      P.real {w | ∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B w j l ∧ B w j l < v} < η := by
  have := Fintype.ofFinite ι
  classical
  set E : ℕ → Set Ω := fun n => {w | ∃ j, j ≠ i ∧ ∃ l, v - 1 / ((n : ℝ) + 1) ≤ B w j l ∧
    B w j l < v} with hE
  have hm : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋃ j, ⋃ (_ : j ≠ i), ⋃ l, {w | v - 1 / ((n : ℝ) + 1) ≤ B w j l} ∩
        {w | B w j l < v} := by
      ext w; simp [hE]
    rw [this]
    have h1 : ∀ j l, Measurable fun w => B w j l := fun j l => (measurable_bid j l).comp hB
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun l =>
      (measurableSet_le measurable_const (h1 j l)).inter (measurableSet_lt (h1 j l)
        measurable_const)
  have hanti : Antitone E := fun m n hmn w hw => by
    obtain ⟨j, hj, l, h1, h2⟩ := hw
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    exact ⟨j, hj, l, by linarith, h2⟩
  have hempty : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
    rw [Set.mem_iInter] at hw
    -- the highest rival bid below `v`
    have h1 : ∀ c : ι × Fin K, ∃ n : ℕ, B w c.1 c.2 < v → B w c.1 c.2 < v - 1 / ((n : ℝ) + 1) :=
      fun c => by
        by_cases h : B w c.1 c.2 < v
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          exact ⟨n, fun _ => by linarith⟩
        · exact ⟨0, fun h' => absurd h' h⟩
    choose N hN using h1
    obtain ⟨j, -, l, h2, h3⟩ := hw (Finset.univ.sup N)
    have h4 := hN (j, l) h3
    have h5 : N (j, l) ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
    have h6 : 1 / (((Finset.univ.sup N : ℕ) : ℝ) + 1) ≤ 1 / ((N (j, l) : ℝ) + 1) :=
      Nat.one_div_le_one_div h5
    dsimp only at h4
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  have h1 : ∀ᶠ n in Filter.atTop, P (E n) < ENNReal.ofReal η :=
    hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
  exact ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, h4,
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h3⟩

/-- A bound for the payoffs in the uniform-price auction if all bids are at most `C`. -/
theorem abs_uniformPrice_payoff_le (hK : 0 < K) {b : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {C : ℝ}
    (h0 : ∀ j l, 0 ≤ b j l) (h1 : ∀ j l, b j l ≤ C) (hx : ∀ l, 0 ≤ x l ∧ x l ≤ C) :
    |(uniformPrice ι K).payoff b i (totalValue x)| ≤ K * C := by
  have hp0 := clearingPrice_nonneg hK h0
  have hp1 : clearingPrice b ≤ C := by
    obtain ⟨j, l, hjl⟩ := exists_eq_clearingPrice hK b
    exact hjl ▸ h1 j l
  have hC : 0 ≤ C := hp0.trans hp1
  rw [uniformPrice_payoff_eq]
  refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin K, |if (l : ℕ) < units S i then x l - clearingPrice b else 0|
      ≤ ∑ _l : Fin K, C := Finset.sum_le_sum fun l _ => by
        split_ifs
        · rw [abs_le]
          constructor <;> linarith [(hx l).1, (hx l).2]
        · rw [abs_zero]; exact hC
    _ = K * C := by simp

/-- The payoffs of a bidder in the uniform-price auction are integrable if the rival bids are almost
surely bounded. -/
theorem integrable_uniformPrice_payoff {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) {i : ι} {C : ℝ}
    (hC : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≤ C) (x₀ b : BidVec K) :
    Integrable (fun x => (uniformPrice ι K).payoff (bidsWith (playAt β x) i b) i
      (totalValue x₀.1)) (Measure.pi μ) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have h0 : ∀ B : ι → Fin 0 → ℝ, (uniformPrice ι 0).payoff B i (totalValue x₀.1) = 0 :=
      fun B => by
      rw [uniformPrice_payoff_eq]
      exact tieAverage_eq fun S _ => by simp [totalValue]
    simp only [h0]
    exact integrable_zero _ _ _
  have hs : ∀ y : BidVec K, ∀ l, y.1 l ≤ ∑ l, y.1 l := fun y l =>
    Finset.single_le_sum (fun m _ => y.2.2 m) (Finset.mem_univ l)
  have hs0 : ∀ y : BidVec K, 0 ≤ ∑ l, y.1 l := fun y => Finset.sum_nonneg fun m _ => y.2.2 m
  have hm : Measurable fun x : ∀ j, X j => (uniformPrice ι K).payoff (bidsWith (playAt β x) i b) i
      (totalValue x₀.1) :=
    uniformPrice_isMeasurable.payoff i (measurable_bidsWith hβ i b) fun n => measurable_const
  refine Integrable.of_bound (C := K * (max C 0 + ∑ l, b.1 l + ∑ l, x₀.1 l))
    hm.aestronglyMeasurable ?_
  filter_upwards [hC] with x hx
  refine abs_uniformPrice_payoff_le hK (bidsWith_nonneg _ _ _) (fun j l => ?_)
    fun l => ⟨x₀.2.2 l, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [bidsWith_self]
      linarith [hs b l, hs0 x₀, le_max_right C 0]
    · rw [bidsWith_of_ne _ hj]
      have := hx j hj l
      change (β j (x j)).1 l ≤ _
      linarith [hs0 b, hs0 x₀, le_max_left C 0]
  · linarith [hs x₀ l, hs0 b, le_max_right C 0]

/-- **Demand reduction** (Krishna, pp. 192-194). Consider a uniform-price auction with independent
signals, and a bidder of type `t` who bids at most his marginal values, and whose bid for unit `k`,
not the first one, is equal to its value `v > 0`. If with positive probability exactly `K - k` rival
bids are above `v` (units are numbered from `0`), while almost surely no rival bid is equal to `v`,
then his bid vector is not optimal. -/
theorem shading_profitable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i))
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) {i : ι} {t : X i}
    (hopt : ∀ a, ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t a ≤
      ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t (β i t))
    (hle : ∀ l, (β i t).1 l ≤ (val i t).1 l) {C : ℝ}
    (hC : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≤ C) {k : Fin K}
    (hk : (k : ℕ) ≠ 0) (htruth : (β i t).1 k = (val i t).1 k) (hpos : 0 < (val i t).1 k)
    (hatom : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ (val i t).1 k) :
    ∀ᵐ x ∂(Measure.pi μ), (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ (val i t).1 k < (β c.1 (x c.1)).1 c.2).card ≠ K - k := by
  have hK := Fin.pos k
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (0 : ℝ) < (k : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  set x₀ := val i t with hx₀
  set v := x₀.1 k with hv
  set B : (∀ j, X j) → ι → Fin K → ℝ := fun x => bidsWith (playAt β x) i (β i t) with hB
  have hBm : Measurable B := measurable_bidsWith hβ i _
  have hBj : ∀ x j, j ≠ i → B x j = (β j (x j)).1 := fun x j hj => bidsWith_of_ne _ hj _
  have hBi : ∀ x, B x i = (β i t).1 := fun x => bidsWith_self _ _ _
  set A : Set (∀ j, X j) := {x | (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < B x c.1 c.2).card = K - k} with hA
  have hAm : MeasurableSet A := by
    have h1 : Measurable fun x => (Finset.univ.filter fun c : ι × Fin K =>
        c.1 ≠ i ∧ v < B x c.1 c.2).card := by
      simp only [Finset.card_filter]
      refine Finset.measurable_sum _ fun c _ => Measurable.ite ?_ measurable_const measurable_const
      by_cases hc : c.1 = i
      · simp [hc]
      · simp only [hc, not_false_eq_true, true_and, ne_eq]
        exact measurableSet_lt measurable_const ((measurable_bid c.1 c.2).comp hBm)
    exact h1 (measurableSet_singleton _)
  by_contra hcon
  have hAeq : ∀ x, (Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < (β c.1 (x c.1)).1 c.2) = Finset.univ.filter fun c : ι × Fin K =>
      c.1 ≠ i ∧ v < B x c.1 c.2 := fun x => Finset.filter_congr fun c _ =>
    and_congr_right fun hc => by rw [hBj x _ hc]
  have hApos : 0 < (Measure.pi μ).real A := by
    refine (measureReal_nonneg).lt_of_ne fun h0 => hcon ?_
    rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
    have h1 := h0.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hc
    exact hx (by rw [hA, Set.mem_ofPred_eq, ← hAeq]; exact hc)
  -- the size of the reduction
  obtain ⟨δ, hδ0, hδv, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ v ∧ ∀ l, (β i t).1 l < v → (β i t).1 l < v - δ := by
    have h1 : ∀ l : Fin K, ∃ d > 0, (β i t).1 l < v → (β i t).1 l < v - d := fun l => by
      by_cases h : (β i t).1 l < v
      · exact ⟨(v - (β i t).1 l) / 2, by linarith, fun _ => by linarith⟩
      · exact ⟨1, one_pos, fun h' => absurd h' h⟩
    choose d hd0 hd using h1
    have : Nonempty (Fin K) := ⟨k⟩
    obtain ⟨m, hm⟩ := Finite.exists_min d
    refine ⟨min (d m) v, lt_min (hd0 m) hpos, min_le_right _ _, fun l hl => ?_⟩
    have := hd l hl
    linarith [hm l, min_le_left (d m) v]
  have hη : 0 < (k : ℕ) * (Measure.pi μ).real A / (2 * K) := by positivity
  obtain ⟨ε, hε0, hεδ, hεP⟩ := exists_small_gap (P := Measure.pi μ) hBm i v hη hδ0
  set E : Set (∀ j, X j) := {x | ∃ j, j ≠ i ∧ ∃ l, v - ε ≤ B x j l ∧ B x j l < v} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ j, ⋃ (_ : j ≠ i), ⋃ l, {x | v - ε ≤ B x j l} ∩ {x | B x j l < v} := by
      ext x; simp [hE]
    rw [this]
    have h1 : ∀ j l, Measurable fun x => B x j l := fun j l => (measurable_bid j l).comp hBm
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun l =>
      (measurableSet_le measurable_const (h1 j l)).inter (measurableSet_lt (h1 j l)
        measurable_const)
  -- the deviation
  set a : BidVec K := ⟨shadeBid (β i t).1 v ε k, shadeBid_antitone (β i t).2.1 _ _ _, fun l => by
    unfold shadeBid
    split_ifs
    · exact le_min ((β i t).2.2 l) (by linarith)
    · exact (β i t).2.2 l⟩ with ha
  set B' : (∀ j, X j) → ι → Fin K → ℝ := fun x => bidsWith (playAt β x) i a with hB'
  have hsh : ∀ x, (∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ v) → Shading (B x) (B' x) i x₀.1 v ε k :=
    fun x hx =>
      { anti := bidsWith_antitone _ _ _
        anti' := bidsWith_antitone _ _ _
        values := x₀.2.1
        le := fun l => by rw [hBi]; exact hle l
        bid := by rw [hBi]; exact htruth
        value := rfl
        pos := hε0
        own := fun l hl => by
          rw [hBi] at hl ⊢
          linarith [hδ l hl]
        shade := by rw [hBi]; exact bidsWith_self _ _ _
        others := fun j hj => by rw [hBj x j hj]; exact bidsWith_of_ne _ hj _
        noTie := fun j hj l => by rw [hBj x j hj]; exact hx j hj l }
  set f : (∀ j, X j) → ℝ := fun x => (uniformPrice ι K).payoff (B x) i (totalValue x₀.1) with hf
  set g : (∀ j, X j) → ℝ := fun x => (uniformPrice ι K).payoff (B' x) i (totalValue x₀.1) with hg
  have hpt : ∀ᵐ x ∂(Measure.pi μ), f x + A.indicator (fun _ => (k : ℕ) * ε) x ≤
      g x + E.indicator (fun _ => 2 * K * ε) x := by
    filter_upwards [hatom] with x hx
    have h1 := hsh x hx
    have hkK : ((k : ℕ) : ℝ) ≤ K := by exact_mod_cast k.2.le
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]
      have h2 := h1.payoff_le hε0.le fun _ => le_rfl
      have h3 : A.indicator (fun _ => ((k : ℕ) : ℝ) * ε) x ≤ K * ε :=
        Set.indicator_le' (fun _ _ => mul_le_mul_of_nonneg_right hkK hε0.le)
          (fun _ _ => by positivity) x
      change f x ≤ g x + K * ε at h2
      linarith
    · rw [Set.indicator_of_notMem hxE, add_zero]
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        refine h1.payoff_gain hxA fun j hj l hjl => ?_
        by_contra h3
        refine hxE ⟨j, hj, l, hjl, lt_of_le_of_ne (not_lt.1 h3) ?_⟩
        rw [hBj x j hj]; exact hx j hj l
      · rw [Set.indicator_of_notMem hxA, add_zero]
        have h2 := h1.payoff_le le_rfl fun h => absurd h hxE
        simpa using h2
  -- integrability
  have hbd := fun b => integrable_uniformPrice_payoff μ hβ (i := i) hC x₀ b
  have hiA : Integrable (A.indicator fun _ => ((k : ℕ) : ℝ) * ε) (Measure.pi μ) :=
    (integrable_const _).indicator hAm
  have hiE : Integrable (E.indicator fun _ => 2 * (K : ℝ) * ε) (Measure.pi μ) :=
    (integrable_const _).indicator hEm
  have hint := integral_mono_ae ((hbd (β i t)).add hiA) ((hbd a).add hiE) hpt
  have e1 := integral_add (hbd (β i t)) hiA
  have e2 := integral_add (hbd a) hiE
  rw [integral_indicator_const _ hAm, smul_eq_mul] at e1
  rw [integral_indicator_const _ hEm, smul_eq_mul] at e2
  have h1 := hopt a
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ,
    interim_eq_integral uniformPrice_isMeasurable μ hval hβ] at h1
  have h2 := (e1.symm.trans_le hint).trans_eq e2
  have h3 : (Measure.pi μ).real A * ((k : ℕ) * ε) ≤ (Measure.pi μ).real E * (2 * K * ε) := by
    linarith
  have h4 : (Measure.pi μ).real E * (2 * K) < (k : ℕ) * (Measure.pi μ).real A :=
    (lt_div_iff₀ (by positivity)).1 hεP
  nlinarith [mul_lt_mul_of_pos_right h4 hε0]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Demand reduction in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-194).

* `claim_13_demand_reduction`: bids `b ≤ x` with `b ≠ x` are the same as a demand function that is
  nowhere above, and somewhere below, the true demand function.
* `demand_reduction`: in every equilibrium of the uniform-price auction in which the first bid is
  the value of the first unit and no bid exceeds the marginal value, almost all types of every
  bidder shade their bids for all units after the first which they can win when `N - 1` rivals win
  one unit each: units `k ≥ max {2, K - N + 2}`. Values are independent across bidders, and bidders
  may be asymmetric.
* `proposition_13_4`, `proposition_13_4_two`: Proposition 13.4 for these units.
  The module `UnshadedBids` shows that the proposition can fail for the other units.
* `proposition_13_5`: every undominated equilibrium of the uniform-price auction with at least two
  units is inefficient with positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {ω : ℝ}

/-- **p. 192** (Krishna): a bid vector `b` satisfies `b ≤ x` and `b ≠ x` if and only if the demand
function `d` belonging to `b` is never above the true demand function `δ`, and `d(p) < δ(p)` for
some price `p`: demand is reduced. -/
theorem claim_13_demand_reduction {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    ((∀ k, b k ≤ x k) ∧ b ≠ x) ↔
      (∀ p, demand b p ≤ demand x p) ∧ ∃ p, demand b p < demand x p := by
  have h1 : (∀ k, b k ≤ x k) ↔ ∀ p, demand b p ≤ demand x p := by
    constructor
    · intro h p
      exact Finset.card_le_card fun k hk =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans (h k)⟩
    · intro h k
      exact (lt_demand_iff hx k _).1 (((lt_demand_iff hb k _).2 le_rfl).trans_le (h _))
  rw [← h1]
  refine and_congr_right fun hle => ?_
  constructor
  · intro hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine ⟨x k, ?_⟩
    have h2 : demand b (x k) ≤ k := not_lt.1 fun h =>
      absurd ((lt_demand_iff hb k _).1 h) (not_le.2 (lt_of_le_of_ne (hle k) hk))
    exact h2.trans_lt ((lt_demand_iff hx k _).2 le_rfl)
  · rintro ⟨p, hp⟩ rfl
    exact lt_irrefl _ hp

/-! ### Rivals with one high value -/

variable {μ : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (μ i)]

/-- An open set of value vectors that contains an element of `X` has positive probability. -/
theorem pos_of_isOpen {ν : Measure (valueSet ω K)} (hν : IsValueLaw ω K (ν.map (↑)))
    {U : Set (Fin K → ℝ)} (hU : IsOpen U) (hne : (U ∩ valueSet ω K).Nonempty) :
    0 < ν {t | t.1 ∈ U} := by
  have h := hν.pos U hU hne
  rwa [Measure.map_apply measurable_subtype_coe hU.measurableSet] at h

/-- With positive probability the bidders in `J` have a first value above `v` and all other values
below `v`, and the others have only values below `v`. -/
theorem pos_one_high (hK : 0 < K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) {v : ℝ} (hv : 0 < v)
    (hvω : v < ω) (J : Finset ι) :
    0 < Measure.pi μ {x | ∀ j, (if j ∈ J then v < (x j).1 ⟨0, hK⟩ else (x j).1 ⟨0, hK⟩ < v) ∧
      ∀ l : Fin K, (l : ℕ) ≠ 0 → (x j).1 l < v} := by
  set U : ι → Set (Fin K → ℝ) := fun j =>
    {z | (if j ∈ J then v < z ⟨0, hK⟩ else z ⟨0, hK⟩ < v) ∧ ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v}
    with hU
  have hset : {x : ∀ _ : ι, valueSet ω K | ∀ j,
      (if j ∈ J then v < (x j).1 ⟨0, hK⟩ else (x j).1 ⟨0, hK⟩ < v) ∧
      ∀ l : Fin K, (l : ℕ) ≠ 0 → (x j).1 l < v} = Set.univ.pi fun j => {t | t.1 ∈ U j} := by
    ext x
    simp [hU]
  rw [hset, Measure.pi_pi]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (pos_of_isOpen (hμ j) ?_ ?_).ne')
  · have h1 : IsOpen {z : Fin K → ℝ | if j ∈ J then v < z ⟨0, hK⟩ else z ⟨0, hK⟩ < v} := by
      split_ifs
      · exact isOpen_lt continuous_const (continuous_apply _)
      · exact isOpen_lt (continuous_apply _) continuous_const
    have h2 : IsOpen {z : Fin K → ℝ | ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v} := by
      have : {z : Fin K → ℝ | ∀ l : Fin K, (l : ℕ) ≠ 0 → z l < v} =
          ⋂ l : Fin K, {z | (l : ℕ) ≠ 0 → z l < v} := by ext z; simp
      rw [this]
      refine isOpen_iInter_of_finite fun l => ?_
      by_cases hl : (l : ℕ) = 0
      · simp [hl]
      · simpa [hl] using isOpen_lt (continuous_apply l) (continuous_const (y := v))
    exact h1.inter h2
  · set s : ℝ := if j ∈ J then (v + ω) / 2 else v / 2 with hs
    have hs0 : v / 2 ≤ s ∧ s ≤ ω := by
      rw [hs]; split_ifs <;> constructor <;> linarith
    refine ⟨fun l => if (l : ℕ) = 0 then s else v / 2, ⟨?_, fun l hl => ?_⟩, fun l m hlm => ?_,
      fun l => ?_⟩
    · simp only [↓reduceIte, hs]
      split_ifs <;> linarith
    · simp only [hl, ↓reduceIte]
      linarith
    · have : (l : ℕ) ≤ m := hlm
      dsimp only
      split_ifs
      · exact le_rfl
      · omega
      · exact hs0.1
      · exact le_rfl
    · dsimp only
      split_ifs <;> constructor <;> linarith [hs0.1, hs0.2]

variable [Nontrivial ι]

/-- The core of Propositions 13.4 and 13.5: suppose the rivals almost surely bid their values for
the first unit and at most their values for the others, and consider a type `t` who bids at most his
values. If his bid for unit `k` is his value `t_k ∈ (0, ω)`, where `k ≥ max {2, K - N + 2}` in the
book's numbering, and almost surely no rival bid is equal to `t_k`, his bids are not optimal. -/
theorem truthful_not_optimal (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i)) {i : ι} {t : valueSet ω K}
    (hopt : ∀ a, ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).interim β i t a ≤ ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).interim β i t (β i t))
    (hle : ∀ l, (β i t).1 l ≤ t.1 l)
    (hr : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → (∀ l : Fin K, (l : ℕ) = 0 → (β j (x j)).1 l =
      (x j).1 l) ∧ ∀ l, (β j (x j)).1 l ≤ (x j).1 l)
    {k : Fin K} (hk : (k : ℕ) ≠ 0) (hkN : K < k + Fintype.card ι) (hk0 : 0 < t.1 k)
    (hkω : t.1 k < ω)
    (hatom : ∀ᵐ x ∂(Measure.pi μ), ∀ j, j ≠ i → ∀ l, (β j (x j)).1 l ≠ t.1 k) :
    (β i t).1 k ≠ t.1 k := by
  intro htruth
  have hK := Fin.pos k
  have hkK := k.2
  have h1 := shading_profitable μ (fun _ => measurable_valueBid) hβ (i := i) (t := t) hopt hle
    (C := ω) (by
      filter_upwards [hr] with x hx j hj l
      exact ((hx j hj).2 l).trans ((x j).2.2 l).2) hk htruth hk0 hatom
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i) (n := K - k) (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  refine (pos_one_high hK hμ hk0 hkω J).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h1, hr] with x hx hxr hxJ
  refine hx ?_
  rw [← hJc]
  symm
  refine Finset.card_bij (fun j _ => (j, ⟨0, hK⟩)) (fun j hj => ?_)
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).1) fun c hc => ?_
  · have hji := Finset.ne_of_mem_erase (hJ hj)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, ?_⟩
    have h2 := (hxJ j).1
    simp only [hj, ↓reduceIte] at h2
    change t.1 k < (β j (x j)).1 ⟨0, hK⟩
    rw [(hxr j hji).1 _ rfl]
    exact h2
  · obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hc
    have h4 : t.1 k < (x c.1).1 c.2 := h3.trans_le ((hxr _ h2).2 _)
    have h5 : c.2 = ⟨0, hK⟩ := by
      by_contra h
      exact absurd ((hxJ c.1).2 c.2 fun h' => h (Fin.ext h')) (not_lt.2 h4.le)
    refine ⟨c.1, ?_, Prod.ext rfl h5.symm⟩
    by_contra h6
    have h7 := (hxJ c.1).1
    simp only [h6, ↓reduceIte] at h7
    rw [h5] at h4
    exact absurd h7 (not_lt.2 h4.le)

/-! ### Proposition 13.4 -/

omit [Nontrivial ι] in
/-- In an undominated equilibrium all types submit undominated bid vectors. -/
theorem undominated_bids {A : MultiunitFormat ι K} {β : ι → valueSet ω K → BidVec K}
    (heq : (A.privateGame (SignalStructure.indep μ) fun _ => valueBid).IsUndominatedEq β) (i : ι)
    (t : valueSet ω K) : BidUndominated A i (valueBid t).1 (β i t) := by
  have : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i)
  exact (isUndominated_iff_bids A (SignalStructure.indep μ) (fun _ => valueBid) i (β i)).1
    (heq.2 i) t

/-- **Demand reduction** (Krishna, pp. 192-194). Consider any equilibrium of the uniform-price
auction, symmetric or not, in which the bid for the first unit is always the value of this unit and
no bid exceeds the marginal value; by the results on dominated bids this is what "undominated"
means on p. 194. Then, for almost all types of every bidder, the bid for unit `k` is less than its
value if `k ≥ 2` and `k ≥ K - N + 2`. (In the formal statement units are numbered from `0`.) Bids
may have atoms. -/
theorem demand_reduction (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ) fun _ => valueBid).IsBNE β)
    (hfirst : ∀ i t, ∀ k : Fin K, (k : ℕ) = 0 → (β i t).1 k = t.1 k)
    (hle : ∀ i t k, (β i t).1 k ≤ t.1 k) (i : ι) :
    ∀ᵐ t ∂(μ i), ∀ k : Fin K, (k : ℕ) ≠ 0 → K < k + Fintype.card ι → (β i t).1 k < t.1 k := by
  -- the atoms of the rival bids
  set D : Set ℝ := ⋃ j, ⋃ l, {d | 0 < μ j {s | (β j s).1 l = d}} with hD
  have hDc : D.Countable := Set.countable_iUnion fun j => Set.countable_iUnion fun l =>
    Measure.countable_meas_level_set_pos
      ((measurable_pi_apply l).comp (measurable_subtype_coe.comp (hβ j)))
  have h1 := ae_of_ae_map measurable_subtype_coe.aemeasurable ((hμ i).ae_notMem hDc)
  have h2 := ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo
  filter_upwards [h1, h2] with t ht1 ht2 k hk hkN
  refine lt_of_le_of_ne (hle i t k) (truthful_not_optimal hμ hβ (fun a => heq i t a) (hle i t)
    (Filter.Eventually.of_forall fun x j _ => ⟨hfirst j (x j), hle j (x j)⟩) hk hkN (ht2.2 k).1
    (ht2.2 k).2 ?_)
  refine ae_all_iff.2 fun j => ?_
  have h3 : ∀ᵐ s ∂(μ j), ∀ l, (β j s).1 l ≠ t.1 k := ae_all_iff.2 fun l => by
    by_contra h
    have h0 : 0 < μ j {s | (β j s).1 l = t.1 k} := pos_iff_ne_zero.2 fun h0 =>
      h (measure_eq_zero_iff_ae_notMem.1 h0)
    exact ht1 k (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨l, h0⟩⟩)
  filter_upwards [(measurePreserving_eval μ j).quasiMeasurePreserving.ae h3] with x hx _
  exact hx

/-- **Proposition 13.4** (Krishna, p. 194), with the provisos it needs: in every undominated
equilibrium of the uniform-price auction the bid for the first unit is equal to its value, no bid
exceeds the marginal value, and for almost all types the bid for unit `k` is less than its value
if `k ≥ max {2, K - N + 2}`; if there are at least as many bidders as units these are all units
after the first. (In the formal statement units are numbered from `0`.)

`hover` excludes bids above the value of their unit that are equal to a bid below the value of
its unit; see the module `BidDominanceTies`. -/
theorem proposition_13_4 (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β)
    (hover : ∀ i t, ∀ l j : Fin K, (β i t).1 l = (β i t).1 j → t.1 l < (β i t).1 l →
      t.1 j ≤ (β i t).1 j) (i : ι) :
    (∀ t, (∀ k : Fin K, (k : ℕ) = 0 → (β i t).1 k = t.1 k) ∧ ∀ k, (β i t).1 k ≤ t.1 k) ∧
      ∀ᵐ t ∂(μ i), ∀ k : Fin K, (k : ℕ) ≠ 0 → K < k + Fintype.card ι →
        (β i t).1 k < t.1 k := by
  have h1 := fun i t => (claim_13_undominated_iff i (valueBid t) (β i t) (hover i t)).1
    (undominated_bids heq i t)
  exact ⟨h1 i, demand_reduction hμ hβ heq.1 (fun i t => (h1 i t).1) (fun i t => (h1 i t).2) i⟩

/-- **Proposition 13.4** (Krishna, p. 194) for two units: no proviso is needed. In every undominated
equilibrium the bid for the first unit is its value, and for almost all types the bid for the
second unit is less than its value. -/
theorem proposition_13_4_two {μ : ι → Measure (valueSet ω 2)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, IsValueLaw ω 2 ((μ i).map (↑)))
    {β : ι → valueSet ω 2 → BidVec 2} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι 2).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) (i : ι) :
    (∀ t, (β i t).1 0 = t.1 0) ∧ ∀ᵐ t ∂(μ i), (β i t).1 1 < t.1 1 := by
  have h1 := fun i t => (claim_13_undominated_two i (valueBid t) (β i t)).1
    (undominated_bids heq i t)
  refine ⟨fun t => (h1 i t).1, ?_⟩
  have h2 := demand_reduction hμ hβ heq.1 (fun i t k hk => ?_)
    (fun i t => Fin.forall_fin_two.2 ⟨(h1 i t).1.le, (h1 i t).2⟩) i
  · filter_upwards [h2] with t ht
    have := Fintype.one_lt_card (α := ι)
    exact ht 1 (by decide) (by change 2 < 1 + _; omega)
  · obtain rfl : k = 0 := Fin.ext hk
    exact (h1 i t).1

/-! ### Proposition 13.5 -/

/-- An undominated first bid is at most the value of the first unit and at least the value of the
last one. No proviso about ties is needed. -/
theorem undominated_first {i : ι} {x : Fin K → ℝ} {b : BidVec K} {hx : Antitone x ∧ ∀ k, 0 ≤ x k}
    (h : BidUndominated (uniformPrice ι K) i (⟨x, hx⟩ : BidVec K).1 b) {f : Fin K}
    (hf : (f : ℕ) = 0) : b.1 f ≤ x f ∧ ∀ e, (∀ l, l ≤ e) → x e ≤ b.1 f := by
  have hfl : ∀ l : Fin K, f ≤ l := fun l => Fin.mk_le_of_le_val (by omega)
  constructor
  · refine not_lt.1 fun hlt => ?_
    obtain ⟨b', hb', -⟩ := claim_13_overbid i ⟨x, hx⟩ b (l := f) hlt fun j _ =>
      (hx.1 (hfl j)).trans hlt.le
    exact h ⟨b', hb'⟩
  · intro e hel
    refine not_lt.1 fun hlt => ?_
    refine h ⟨_, claim_13_first_unit i ⟨x, hx⟩ b (k₀ := f) hf
      (hlt.trans_le (hx.1 (hfl e))) fun l j _ _ hl => ?_⟩
    have h1 : b.1 l ≤ b.1 f := b.2.1 (hfl l)
    have h2 : x e ≤ x l := hx.1 (hel l)
    have h3 : x l < b.1 l := hl
    linarith

/-- Proposition 13.3 for strategies on the set `X` of value vectors: if the allocation is efficient
almost surely, the bids are given by one increasing function of the marginal values. -/
theorem efficient_bids (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K}
    (h : ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S)) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Ioo 0 ω) ∧
      ∀ i, ∀ᵐ t ∂(μ i), ∀ k, (β i t).1 k = φ (t.1 k) := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  obtain ⟨z⟩ : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i₀)
  have hms : MeasurableSet (valueSet ω K) := by
    have h1 : valueSet ω K = {x | Antitone x} ∩ ⋂ k, {x | 0 ≤ x k ∧ x k ≤ ω} := by
      ext x; simp [valueSet]
    rw [h1]
    refine (measurableSet_antitone_vec K).inter (MeasurableSet.iInter fun k => ?_)
    exact (measurableSet_le measurable_const (measurable_pi_apply k)).inter
      (measurableSet_le (measurable_pi_apply k) measurable_const)
  set r : (Fin K → ℝ) → valueSet ω K := fun x => if h : x ∈ valueSet ω K then ⟨x, h⟩ else z with hr
  have hrm : Measurable r := Measurable.dite (f := fun x : valueSet ω K => x)
    (g := fun _ => z) measurable_id measurable_const hms
  have hrx : ∀ t : valueSet ω K, r t.1 = t := fun t => by simp [hr]
  have hprob : ∀ i, IsProbabilityMeasure ((μ i).map ((↑) : valueSet ω K → Fin K → ℝ)) :=
    fun i => (hμ i).prob
  have hback : ∀ i, MeasurePreserving r ((μ i).map (↑)) (μ i) := fun i => ⟨hrm, by
    rw [Measure.map_map hrm measurable_subtype_coe]
    have : r ∘ ((↑) : valueSet ω K → Fin K → ℝ) = id := funext hrx
    rw [this, Measure.map_id]⟩
  have hpi := measurePreserving_pi _ _ hback
  have h1 : ∀ᵐ w ∂(Measure.pi fun i => (μ i).map ((↑) : valueSet ω K → Fin K → ℝ)),
      EfficientAt (fun i y => (β i (r y)).1) w := by
    have h2 : ∀ᵐ w ∂(Measure.pi fun i => (μ i).map ((↑) : valueSet ω K → Fin K → ℝ)),
        ∀ i, w i ∈ valueSet ω K := ae_all_iff.2 fun i =>
      (measurePreserving_eval _ i).quasiMeasurePreserving.ae (hμ i).mem
    filter_upwards [hpi.quasiMeasurePreserving.ae h, h2] with w hw hw2 S hS
    have h3 := hw S hS
    have h4 : (fun j => (r (w j)).1) = w := funext fun j => by simp [hr, hw2 j]
    rwa [h4] at h3
  obtain ⟨φ, hφ, h2⟩ := (proposition_13_3 hμ (fun i x _ => (β i (r x)).2.1)).1 h1
  refine ⟨φ, hφ, fun i => ?_⟩
  filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable (h2 i)] with t ht k
  have := ht k
  rwa [hrx] at this

/-- **Proposition 13.5** (Krishna, p. 194): every undominated equilibrium of the uniform-price
auction is inefficient: with positive probability there is a way of breaking the ties that leads to
an inefficient allocation. There are at least two units and two bidders, values are independent
across bidders and have full support; bidders may be asymmetric, and equilibria need not be
symmetric. -/
theorem proposition_13_5 (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S) := by
  intro h
  have hund := undominated_bids heq
  obtain ⟨φ, hmono, hφ⟩ := efficient_bids hμ h
  set f : Fin K := ⟨0, by omega⟩ with hf
  set e : Fin K := ⟨K - 1, by omega⟩ with he
  have hel : ∀ l : Fin K, l ≤ e := fun l => by
    have := l.2
    exact Fin.mk_le_mk.2 (by omega)
  -- the first bid is between the lowest and the highest value
  have hup : ∀ i t, (β i t).1 f ≤ t.1 f := fun i t => (undominated_first (hund i t) rfl).1
  have hlow : ∀ i t, t.1 e ≤ (β i t).1 f := fun i t => (undominated_first (hund i t) rfl).2 e hel
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  -- hence everybody bids truthfully
  have hid : ∀ s ∈ Set.Ioo 0 ω, φ s = s := by
    have hbet : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ ω → ∃ z ∈ Set.Ioo a b, a < φ z ∧ φ z < b := by
      intro a b ha hab hb
      have h1 := (hμ i).pos_between ha hab hb
      rw [Measure.map_apply measurable_subtype_coe (isOpen_between a b).measurableSet] at h1
      obtain ⟨t, ht1, ht2⟩ : ∃ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo a b) ∧
          ∀ k, (β i t).1 k = φ (t.1 k) := by
        by_contra h'
        push Not at h'
        refine h1.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
        filter_upwards [hφ i] with t ht htab
        obtain ⟨k, hk⟩ := h' t htab
        exact hk (ht k)
      have h2 := hup i t
      have h3 := hlow i t
      rw [ht2] at h2 h3
      exact ⟨t.1 f, ht1 f, (ht1 e).1.trans_le h3, h2.trans_lt (ht1 f).2⟩
    intro s hs
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_)
      (le_of_forall_lt_imp_le_of_dense fun a ha => ?_)
    · rcases lt_or_ge ω b with hbω | hbω
      · obtain ⟨z, hz, -, h2⟩ := hbet hs.1.le hs.2 le_rfl
        exact ((hmono hs ⟨hs.1.trans hz.1, hz.2⟩ hz.1).trans h2).le.trans hbω.le
      · obtain ⟨z, hz, -, h2⟩ := hbet hs.1.le hb hbω
        exact ((hmono hs ⟨hs.1.trans hz.1, hz.2.trans_le hbω⟩ hz.1).trans h2).le
    · rcases lt_or_ge a 0 with ha0 | ha0
      · obtain ⟨z, hz, h1, -⟩ := hbet le_rfl hs.1 hs.2.le
        exact ha0.le.trans (h1.trans (hmono ⟨hz.1, hz.2.trans hs.2⟩ hs hz.2)).le
      · obtain ⟨z, hz, h1, -⟩ := hbet ha0 ha hs.2.le
        exact (h1.trans (hmono ⟨ha0.trans_lt hz.1, hz.2.trans hs.2⟩ hs hz.2)).le
  have htr : ∀ i, ∀ᵐ t ∂(μ i), (∀ k, t.1 k ∈ Set.Ioo 0 ω) ∧ ∀ k, (β i t).1 k = t.1 k := fun i => by
    filter_upwards [hφ i, ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo]
      with t h1 h2
    exact ⟨h2.2, fun k => (h1 k).trans (hid _ (h2.2 k))⟩
  -- but then it pays to shade the bid for the last unit
  obtain ⟨t, ht1, ht2⟩ : ∃ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo 0 ω) ∧
      ∀ k, (β i t).1 k = t.1 k := (htr i).exists
  have hall : ∀ᵐ x ∂(Measure.pi μ), ∀ j, ∀ k, (β j (x j)).1 k = (x j).1 k := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae ((htr j).mono fun _ h => h.2)
  have hne : ∀ᵐ x ∂(Measure.pi μ), ∀ j, ∀ k, (x j).1 k ≠ t.1 e := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      ((ae_of_ae_map measurable_subtype_coe.aemeasurable ((hμ j).ae_notMem
        (Set.countable_singleton (t.1 e)))).mono fun _ h => h)
  have hN := Fintype.one_lt_card (α := ι)
  refine truthful_not_optimal hμ hβ (fun a => heq.1 i t a) (fun l => (ht2 l).le) ?_ (k := e)
    (by change K - 1 ≠ 0; omega) (by change K < K - 1 + _; omega) (ht1 e).1 (ht1 e).2 ?_ (ht2 e)
  · filter_upwards [hall] with x hx j _
    exact ⟨fun l _ => hx j l, fun l => (hx j l).le⟩
  · filter_upwards [hall, hne] with x hx hx' j _ l
    rw [hx]
    exact hx' j l

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The payoff in the uniform-price auction, unit by unit

Krishna, *Auction Theory*, §13.4 (pp. 192-193).

* `uniformPrice_units_identity`: the payoff of a bidder is a sum over the units of terms each of
  which depends only on the bid for one unit and on the bids to be defeated for this unit and the
  one before it.
* `uniformPrice_payoff_le_units`, `le_uniformPrice_payoff_units`, `uniformPrice_payoff_eq_units`:
  bounds for the payoff with a lottery among tied bids, and an exact formula without ties.
* `integral_max_sub`: `E[max {b - Y, 0}] = ∫₀ᵇ P(Y ≤ t) dt`. `integral_unitSurplus`: the expected
  value of the terms above in terms of the distribution functions of the bids to be defeated.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### An identity -/

/-- The bid that has to be defeated to win one unit less than with unit `l` (units are numbered
from `0`); it is irrelevant for the first unit. -/
noncomputable def prevBid (B : ι → Fin K → ℝ) (i : ι) (l : Fin K) : ℝ :=
  if (l : ℕ) = 0 then 0 else competing B i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩)

/-- The contribution of unit `m` (numbered from `0`) to the payoff if its value is `x`, the bid
for it is `b`, the bid to be defeated is `c`, and the one for the unit before it is `c'`. -/
noncomputable def unitSurplus (m : ℕ) (x b c c' : ℝ) : ℝ :=
  (if c < b then x + m * b - (m + 1) * c else 0) - m * max (b - c') 0

/-- An upper bound for the additional gain on a unit if the bid for it is tied. -/
noncomputable def unitTie (x b c : ℝ) : ℝ := if c = b then max (x - b) 0 else 0

variable [Nontrivial ι]

/-- **p. 193** (Krishna), for any number of units: for every way of breaking ties, the payoff in the
uniform-price auction is a sum of terms each of which involves the bid for one unit only. -/
theorem uniformPrice_units_identity {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) {S : Finset (ι × Fin K)} (hS : IsWinning B S) :
    totalValue (fun k => x k - clearingPrice B) (units S i) =
      ∑ l : Fin K, ((if (l : ℕ) < units S i then
        x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) -
          (l : ℕ) * max (B i l - prevBid B i l) 0) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [totalValue]
  set n := units S i with hn
  have hnK : n ≤ K := units_le S i
  set c : Fin K → ℝ := fun l => competing B i (Fin.rev l) with hc
  have hcm : Monotone c := fun l m hlm => competing_antitone B i (Fin.rev_le_rev.2 hlm)
  -- the bid to be defeated for the unit before unit `m`
  set C : ℕ → ℝ := fun m => if h : 0 < m ∧ m ≤ K then c ⟨m - 1, by omega⟩ else 0 with hC
  have hCs : ∀ m (h : m < K), C (m + 1) = c ⟨m, h⟩ := fun m h => by
    simp only [hC, Nat.succ_pos, Nat.succ_le_of_lt h, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hCp : ∀ l : Fin K, (l : ℕ) ≠ 0 → prevBid B i l = C l := fun l hl => by
    have h1 : 0 < (l : ℕ) ∧ (l : ℕ) ≤ K := ⟨Nat.pos_of_ne_zero hl, l.2.le⟩
    simp only [prevBid, hl, ↓reduceIte, hC, h1, and_self, ↓reduceDIte, hc]
  have hwon : ∀ l : Fin K, (l : ℕ) < n → c l ≤ B i l := fun l hl => hS.competing_le hB hl
  have hlost : ∀ l : Fin K, n ≤ (l : ℕ) → B i l ≤ c l := fun l hl => hS.le_competing hB hl
  -- the revenue raised from the bidder, computed from the first `j` units
  set R : ℕ → ℝ := fun j => if j ≤ n then j * C j else
    if h : n < K then n * max (B i ⟨n, h⟩) (C n) else 0 with hR
  set T : Fin K → ℝ := fun l => (if (l : ℕ) < n then
    x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * c l else 0) -
      (l : ℕ) * max (B i l - prevBid B i l) 0 with hT
  have key : ∀ j ≤ K, totalValue T j = totalValue x (min j n) - R j := by
    intro j
    induction j with
    | zero => intro _; simp [totalValue_zero, hR]
    | succ j ih =>
      intro hj
      have hjK : j < K := hj
      rw [show j + 1 = ((⟨j, hjK⟩ : Fin K) : ℕ) + 1 from rfl, totalValue_succ]
      change totalValue T j + T ⟨j, hjK⟩ = totalValue x (min (j + 1) n) - R (j + 1)
      rw [ih hjK.le]
      have hmul : ((j : ℕ) : ℝ) * max (B i ⟨j, hjK⟩ - prevBid B i ⟨j, hjK⟩) 0 =
          j * max (B i ⟨j, hjK⟩ - C j) 0 := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · rw [hCp ⟨j, hjK⟩ hj0]
      rcases lt_trichotomy j n with h | h | h
      · have h1 : min j n = j := min_eq_left h.le
        have h2 : min (j + 1) n = j + 1 := min_eq_left h
        have h3 : R j = j * C j := ite_eq_left h.le
        have h4 : R (j + 1) = ((j + 1 : ℕ) : ℝ) * C (j + 1) := ite_eq_left (Nat.succ_le_of_lt h)
        have h5 : totalValue x (j + 1) = totalValue x j + x ⟨j, hjK⟩ :=
          totalValue_succ x ⟨j, hjK⟩
        have h6 : ((j : ℕ) : ℝ) * max (B i ⟨j, hjK⟩ - C j) 0 = j * (B i ⟨j, hjK⟩ - C j) := by
          by_cases hj0 : j = 0
          · simp [hj0]
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [max_eq_left]
            have h7 : C (m + 1) ≤ c ⟨m + 1, hjK⟩ := by
              rw [hCs m (by omega)]
              exact hcm (Fin.mk_le_mk.2 (Nat.le_succ m))
            linarith [hwon ⟨m + 1, hjK⟩ h]
        rw [h1, h2, h3, h4, h5, hCs j hjK]
        simp only [hT, h, ↓reduceIte]
        rw [hmul, h6]
        push_cast
        ring
      · have h1 : min j n = j := min_eq_left h.le
        have h2 : min (j + 1) n = j := by omega
        have h3 : R j = j * C j := ite_eq_left h.le
        have h4 : R (j + 1) = j * max (B i ⟨j, hjK⟩) (C j) := by
          have h5 : ¬ j + 1 ≤ n := by omega
          have h6 : n < K := h ▸ hjK
          simp only [hR, h5, ↓reduceIte, h6, ↓reduceDIte]
          subst h
          rfl
        rw [h1, h2, h3, h4]
        have hnn : ¬ j < n := by omega
        simp only [hT, hnn, ↓reduceIte]
        rw [hmul]
        have h5 : max (B i ⟨j, hjK⟩) (C j) = C j + max (B i ⟨j, hjK⟩ - C j) 0 := by
          rw [← max_add_add_left]
          simp
        rw [h5]
        ring
      · have h1 : min j n = n := min_eq_right h.le
        have h2 : min (j + 1) n = n := by omega
        have h3 : R (j + 1) = R j := by
          have h5 : ¬ j + 1 ≤ n := by omega
          have h6 : ¬ j ≤ n := by omega
          simp only [hR, h5, h6, ↓reduceIte]
        rw [h1, h2, h3]
        have h4 : ¬ j < n := by omega
        simp only [hT, h4, ↓reduceIte]
        rw [hmul]
        have h5 : max (B i ⟨j, hjK⟩ - C j) 0 = 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          refine max_eq_right (sub_nonpos.2 ?_)
          rw [hCs m (by omega)]
          exact (hB i (Fin.mk_le_mk.2 (Nat.le_succ m))).trans
            (hlost ⟨m, by omega⟩ (by change n ≤ m; omega))
        rw [h5]
        ring
  have h1 := key K le_rfl
  have h2 : totalValue T K = ∑ l, T l := Finset.sum_congr rfl fun l _ => ite_eq_left l.2
  rw [← h2, h1, min_eq_right hnK, ← totalValue_sub_totalValue]
  congr 1
  rw [totalValue_eq_sum_fin _ hnK]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the price
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have h3 : ¬ K ≤ n := by omega
    have h4 : n < K := by omega
    simp only [hR, h3, h4, ↓reduceIte, ↓reduceDIte]
    simp [h0]
  · have h3 := claim_12_price_a hB hS (i := i) (k := ⟨n - 1, by omega⟩)
      (by change units S i = n - 1 + 1; omega)
    have h5 : C n = c ⟨n - 1, by omega⟩ := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have h6 := hCs m (by omega)
      rw [show m + 1 = n from hm.symm] at h6
      rw [h6]
      congr 1
      exact Fin.ext (by change m = n - 1; omega)
    rcases hnK.eq_or_lt with h4 | h4
    · have h6 := h3.2 (by change n - 1 + 1 = K; omega)
      have h7 : K ≤ n := h4.ge
      simp only [hR, h7, ↓reduceIte]
      have h8 : C K = C n := congrArg C h4.symm
      have h9 : (n : ℝ) = K := by exact_mod_cast h4
      rw [h6, h8, h5, h9]
    · have h6 := h3.1 ⟨n, h4⟩ (by change n = n - 1 + 1; omega)
      have h7 : ¬ K ≤ n := not_le.2 h4
      simp only [hR, h7, h4, ↓reduceIte, ↓reduceDIte]
      rw [h6, h5]

/-- The payoff is at most the sum of the contributions of the units, with a gain at every tie. -/
theorem uniformPrice_payoff_le_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤ ∑ l : Fin K,
      (unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) +
        unitTie (x l) (B i l) (competing B i (Fin.rev l))) := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : (if (l : ℕ) < units S i then
      x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) ≤
      (if competing B i (Fin.rev l) < B i l then
        x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) +
        unitTie (x l) (B i l) (competing B i (Fin.rev l)) := by
    unfold unitTie
    by_cases h : (l : ℕ) < units S i
    · have h2 := hS.competing_le hB h
      rcases h2.eq_or_lt with h3 | h3
      · simp only [h, h3, lt_self_iff_false, ↓reduceIte, zero_add]
        exact (le_of_eq (by ring)).trans (le_max_left _ _)
      · simp only [h, h3, h3.ne, ↓reduceIte, add_zero, le_refl]
    · have h2 := hS.le_competing hB (not_lt.1 h)
      simp only [h, not_lt.2 h2, ↓reduceIte, zero_add]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
  unfold unitSurplus
  linarith

/-- If no bid exceeds the marginal value, the payoff is at least the sum of the contributions of
the units, without any gain at ties. -/
theorem le_uniformPrice_payoff_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    {x : Fin K → ℝ} (hx : ∀ l, B i l ≤ x l) :
    ∑ l : Fin K, unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) ≤
      (uniformPrice ι K).payoff B i (totalValue x) := by
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold unitSurplus
  refine sub_le_sub_right ?_ _
  by_cases h : (l : ℕ) < units S i
  · have h2 := hS.competing_le hB h
    simp only [h, ↓reduceIte]
    split_ifs with h3
    · exact le_rfl
    · rw [le_antisymm h2 (not_lt.1 h3)]
      linarith [hx l]
  · have h2 := hS.le_competing hB (not_lt.1 h)
    simp only [h, not_lt.2 h2, ↓reduceIte, le_refl]

/-- Without ties, the payoff is the sum of the contributions of the units. -/
theorem uniformPrice_payoff_eq_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) (h : ∀ l, competing B i (Fin.rev l) ≠ B i l) :
    (uniformPrice ι K).payoff B i (totalValue x) =
      ∑ l : Fin K, unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold unitSurplus
  congr 1
  by_cases h1 : (l : ℕ) < units S i
  · have h2 := lt_of_le_of_ne (hS.competing_le hB h1) (h l)
    simp only [h1, h2, ↓reduceIte]
  · have h2 := hS.le_competing hB (not_lt.1 h1)
    simp only [h1, not_lt.2 h2, ↓reduceIte]

/-! ### Expected values -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- For a random variable `Y ≥ 0`, `E[max {b - Y, 0}]` is the integral of the distribution function
from `0` to `b`. -/
theorem integral_max_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => max (b - Y w) 0) P ∧
      ∫ w, max (b - Y w) 0 ∂P = ∫ t in (0 : ℝ)..b, P.real {w | Y w ≤ t} := by
  have hint : Integrable (fun w => max (b - Y w) 0) P := by
    refine Integrable.of_bound (C := b)
      ((measurable_const.sub hY).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [h0] with w hw
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hb
  refine ⟨hint, ?_⟩
  set S : Set (Ω × ℝ) := {q | Y q.1 ≤ q.2} with hS
  have hSm : MeasurableSet S := measurableSet_le (hY.comp measurable_fst) measurable_snd
  have h1 : ∀ᵐ w ∂P, max (b - Y w) 0 =
      ∫ t in Set.Ioc 0 b, S.indicator (fun _ => (1 : ℝ)) (w, t) := by
    filter_upwards [h0] with w hw
    have h2 : (fun t => S.indicator (fun _ => (1 : ℝ)) (w, t)) =
        (Set.Ici (Y w)).indicator fun _ => 1 := by
      funext t
      simp [Set.indicator_apply, hS]
    rw [h2, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    rcases hw.eq_or_lt with h3 | h3
    · have h4 : Set.Ioc 0 b ∩ Set.Ici (Y w) = Set.Ioc 0 b :=
        Set.inter_eq_left.2 fun t ht => by rw [← h3]; exact ht.1.le
      rw [h4, ← h3, sub_zero, max_eq_left hb, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hb]
    · have h4 : Set.Ioc 0 b ∩ Set.Ici (Y w) = Set.Icc (Y w) b := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨-, h5⟩, h6⟩; exact ⟨h6, h5⟩
        · rintro ⟨h5, h6⟩; exact ⟨⟨h3.trans_le h5, h6⟩, h5⟩
      rw [h4, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm, max_comm]
  rw [integral_congr_ae h1, integral_integral_swap (f := fun w t =>
    S.indicator (fun _ => (1 : ℝ)) (w, t)) ((integrable_const (1 : ℝ)).indicator hSm),
    intervalIntegral.integral_of_le hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h2 : (fun w => S.indicator (fun _ => (1 : ℝ)) (w, t)) =
      {w | Y w ≤ t}.indicator fun _ => 1 := by
    funext w
    simp [Set.indicator_apply, hS]
  change ∫ w, S.indicator (fun _ => (1 : ℝ)) (w, t) ∂P = _
  rw [h2, integral_indicator_const _ (measurableSet_le hY measurable_const), smul_eq_mul, mul_one]

/-- **p. 193** (Krishna), without densities: the expected contribution of a unit in terms of the
distribution functions of the bid to be defeated for this unit and for the one before it. -/
theorem integral_unitSurplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Y' : Ω → ℝ} (hY : Measurable Y) (hY' : Measurable Y')
    (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) (h0' : ∀ᵐ w ∂P, 0 ≤ Y' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => unitSurplus m x b (Y w) (Y' w)) P ∧
      ∫ w, unitSurplus m x b (Y w) (Y' w) ∂P = P.real {w | Y w < b} * (x - b) +
        (m + 1) * (∫ t in (0 : ℝ)..b, P.real {w | Y w ≤ t}) -
          m * ∫ t in (0 : ℝ)..b, P.real {w | Y' w ≤ t} := by
  have h1 := integral_max_sub hY h0 hb
  have h2 := integral_max_sub hY' h0' hb
  have hm : MeasurableSet {w | Y w < b} := measurableSet_lt hY measurable_const
  have h3 : ∀ w, unitSurplus m x b (Y w) (Y' w) = {w | Y w < b}.indicator (fun _ => x - b) w +
      (m + 1) * max (b - Y w) 0 - m * max (b - Y' w) 0 := fun w => by
    unfold unitSurplus
    by_cases h : Y w < b
    · have h4 : w ∈ {w | Y w < b} := h
      rw [Set.indicator_of_mem h4, max_eq_left (by linarith : 0 ≤ b - Y w)]
      simp only [h, ↓reduceIte]
      ring
    · have h4 : w ∉ {w | Y w < b} := h
      rw [Set.indicator_of_notMem h4, max_eq_right (by linarith : b - Y w ≤ 0)]
      simp only [h, ↓reduceIte]
      ring
  simp only [h3]
  have i1 : Integrable ({w | Y w < b}.indicator fun _ => x - b) P :=
    (integrable_const _).indicator hm
  have i2 : Integrable (fun w => ((m : ℝ) + 1) * max (b - Y w) 0) P := h1.1.const_mul _
  have i3 : Integrable (fun w => (m : ℝ) * max (b - Y' w) 0) P := h2.1.const_mul _
  refine ⟨(i1.add i2).sub i3, ?_⟩
  have e1 := integral_sub (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1
  rw [e1, e2, integral_indicator_const _ hm, integral_const_mul, integral_const_mul, h1.2, h2.2,
    smul_eq_mul]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The expected payoff in the uniform-price auction and its derivative

Krishna, *Auction Theory*, §13.4.1 (pp. 192-193).

* `claim_13_payoff_units`: the interim payoff in the uniform-price auction for any number of units
  and bidders, in terms of the distribution functions of the competing bids; no densities are
  needed.
* `claim_13_payoff_regions`: with two units, the payoff `Π(b, x)` as the sum of the two integrals on
  p. 192, over the events that two units and that one unit are won.
* `claim_13_payoff_density`: the formula for `Π(b, x)` on p. 193, if `c_1` and `c_2` have densities.
* `equation_13_5`: the derivative of `Π` with respect to `b_2`. Only `H_1` has to be differentiable.
* `claim_13_derivative_at_value`: at `b_2 = x_2` the derivative is `-(H_2(x_2) - H_1(x_2))`, that is
  `-P(c_2 ≤ x_2 < c_1)`. It is never positive, and it is negative if and only if this probability is
  positive. Stochastic dominance of `H_1` over `H_2` alone does not imply this, see `problem_13_3`,
  where `H_1 = H_2` is possible. `claim_13_derivative_neg`: the probability is positive if the first
  bids of the rivals are truthful and the values have full support.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-! ### The interim payoff -/

/-- The `(k + 1)`-th highest of the bids of the rivals of bidder `i` at the signals `x`. -/
noncomputable def rivalBid (β : ∀ i, X i → BidVec K) (i : ι) (k : Fin K) (x : ∀ j, X j) : ℝ :=
  competing (fun j => (β j (x j)).1) i k

omit [Nontrivial ι] [(i : ι) → MeasurableSpace (X i)] in
theorem competing_bidsWith (β : ∀ i, X i → BidVec K) (i : ι) (a : BidVec K) (x : ∀ j, X j)
    (k : Fin K) : competing (bidsWith (playAt β x) i a) i k = rivalBid β i k x :=
  congrFun (competing_congr fun _ hj => bidsWith_of_ne _ hj a) k

omit [(i : ι) → MeasurableSpace (X i)] in
theorem rivalBid_nonneg (β : ∀ i, X i → BidVec K) (i : ι) (k : Fin K) (x : ∀ j, X j) :
    0 ≤ rivalBid β i k x := competing_nonneg (fun j => (β j (x j)).2.2) i k

omit [Nontrivial ι] in
theorem measurable_rivalBid {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) (i : ι)
    (k : Fin K) : Measurable (rivalBid β i k) :=
  (measurable_competing i k).comp (measurable_pi_iff.2 fun j =>
    measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j)))

variable [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} {β : ∀ i, X i → BidVec K}

/-- **p. 193** (Krishna), for any number of units and bidders and without densities: suppose that a
bidder of type `t` submits the bids `a`, and that almost surely there are no ties. With the units
numbered from `0`, his expected payoff is the sum over the units `l` of
`P(c^l < a_l) (x_l - a_l) + (l + 1) ∫₀^{a_l} P(c^l ≤ z) dz - l ∫₀^{a_l} P(c^{l-1} ≤ z) dz`,
where `c^l` is the competing bid to be defeated for unit `l`. -/
theorem claim_13_payoff_units (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (i : ι) (t : X i) (a : BidVec K)
    (hties : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l) :
    ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∑ l : Fin K, ((Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} *
        ((val i t).1 l - a.1 l) +
        ((l : ℕ) + 1) * (∫ z in (0 : ℝ)..a.1 l,
          (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ z}) -
        (l : ℕ) * ∫ z in (0 : ℝ)..a.1 l, (Measure.pi μ).real
          {x | rivalBid β i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩) x ≤ z}) := by
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ]
  have h1 := fun l : Fin K => integral_unitSurplus (P := Measure.pi μ)
    (measurable_rivalBid hβ i (Fin.rev l))
    (measurable_rivalBid hβ i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩))
    (Filter.Eventually.of_forall (rivalBid_nonneg β i _))
    (Filter.Eventually.of_forall (rivalBid_nonneg β i _)) l ((val i t).1 l) (a.2.2 l)
  have h2 : ∀ᵐ x ∂(Measure.pi μ), (uniformPrice ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue (val i t).1) = ∑ l : Fin K, unitSurplus l ((val i t).1 l) (a.1 l)
        (rivalBid β i (Fin.rev l) x)
        (rivalBid β i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩) x) := by
    filter_upwards [hties] with x hx
    rw [uniformPrice_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
      rw [competing_bidsWith, bidsWith_self]; exact hx l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [competing_bidsWith, bidsWith_self]
    unfold unitSurplus
    congr 1
    by_cases hl : (l : ℕ) = 0
    · simp [hl]
    · simp only [prevBid, hl, ↓reduceIte, competing_bidsWith]
  rw [integral_congr_ae h2, integral_finsetSum _ fun l _ => (h1 l).1]
  exact Finset.sum_congr rfl fun l _ => (h1 l).2

/-! ### Two units -/

/-- The expected payoff from the bids `(b₁, b₂)` for two units with the values `(x₁, x₂)` in terms
of the distribution functions `H₁` and `H₂` of the competing bids `c_1 ≥ c_2`. -/
noncomputable def twoUnitPayoff (H₁ H₂ : ℝ → ℝ) (x₁ x₂ b₁ b₂ : ℝ) : ℝ :=
  H₂ b₁ * (x₁ - b₁) + (∫ z in (0 : ℝ)..b₁, H₂ z) + H₁ b₂ * (x₂ - b₂) +
    2 * (∫ z in (0 : ℝ)..b₂, H₁ z) - ∫ z in (0 : ℝ)..b₂, H₂ z

variable {val₂ : ∀ i, X i → BidVec 2} {β₂ : ∀ i, X i → BidVec 2}

/-- **p. 192** (Krishna): with two units, the expected payoff is the sum of
`∫ (x_1 + x_2 - 2 c_1)` over the event `c_1 < b_2` and of `∫ (x_1 - max {b_2, c_2})` over the event
`c_2 < b_1`, `c_1 > b_2`. -/
theorem claim_13_payoff_regions (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      ∫ x, ({x | rivalBid β₂ i 0 x < a.1 1}.indicator (fun x =>
          (val₂ i t).1 0 + (val₂ i t).1 1 - 2 * rivalBid β₂ i 0 x) x +
        {x | rivalBid β₂ i 1 x < a.1 0 ∧ a.1 1 < rivalBid β₂ i 0 x}.indicator (fun x =>
          (val₂ i t).1 0 - max (a.1 1) (rivalBid β₂ i 1 x)) x) ∂(Measure.pi μ) := by
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ]
  refine integral_congr_ae ?_
  filter_upwards [hties] with x hx
  have h10 : rivalBid β₂ i 1 x ≤ rivalBid β₂ i 0 x := competing_antitone _ i (by decide)
  have ha : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  rw [uniformPrice_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
    rw [competing_bidsWith, bidsWith_self]
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
    · exact hx.2
    · exact hx.1]
  rw [Fin.sum_univ_two, competing_bidsWith, competing_bidsWith, bidsWith_self]
  have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have hp : prevBid (bidsWith (playAt β₂ x) i a) i 1 = rivalBid β₂ i 1 x := by
    rw [← competing_bidsWith β₂ i a x]; rfl
  rw [hr0, hr1, hp]
  unfold unitSurplus
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one]
  push_cast
  rcases lt_or_gt_of_ne hx.1 with h1 | h1
  · have h2 : rivalBid β₂ i 1 x < a.1 0 := (h10.trans_lt h1).trans_le ha
    have h3 : max (a.1 1 - rivalBid β₂ i 1 x) 0 = a.1 1 - rivalBid β₂ i 1 x :=
      max_eq_left (by linarith)
    simp only [h1, h2, not_lt.2 h1.le, and_false, ↓reduceIte, h3]
    ring
  · rcases lt_or_gt_of_ne hx.2 with h2 | h2
    · have h3 : max (a.1 1) (rivalBid β₂ i 1 x) =
          rivalBid β₂ i 1 x + max (a.1 1 - rivalBid β₂ i 1 x) 0 := by
        rw [← max_add_add_left]; simp
      simp only [h1, h2, not_lt.2 h1.le, and_self, ↓reduceIte, h3]
      ring
    · have h3 : max (a.1 1 - rivalBid β₂ i 1 x) 0 = 0 := max_eq_right (by linarith)
      simp only [not_lt.2 h1.le, not_lt.2 h2.le, false_and, ↓reduceIte, h3]
      ring

/-- **p. 193** (Krishna), without densities: with two units the expected payoff is `twoUnitPayoff`,
where `H₁` and `H₂` are the distribution functions of the competing bids `c_1` and `c_2`. -/
theorem claim_13_payoff_two (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      twoUnitPayoff (fun z => (Measure.pi μ).real {x | rivalBid β₂ i 0 x ≤ z})
        (fun z => (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ z})
        ((val₂ i t).1 0) ((val₂ i t).1 1) (a.1 0) (a.1 1) := by
  rw [claim_13_payoff_units μ hval hβ i t a (by
    filter_upwards [hties] with x hx l
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
    · exact hx.2
    · exact hx.1), Fin.sum_univ_two]
  have h1 : (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} =
      (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ a.1 0} := measureReal_congr (by
    filter_upwards [hties] with x hx
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.2⟩)
  have h2 : (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} =
      (Measure.pi μ).real {x | rivalBid β₂ i 0 x ≤ a.1 1} := measureReal_congr (by
    filter_upwards [hties] with x hx
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.1⟩)
  change (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} * _ + (((0 : ℕ) : ℝ) + 1) * _ -
    ((0 : ℕ) : ℝ) * _ + ((Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} * _ +
      (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..a.1 1, (Measure.pi μ).real
        {x | rivalBid β₂ i 0 x ≤ z}) - ((1 : ℕ) : ℝ) * ∫ z in (0 : ℝ)..a.1 1,
          (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ z}) = _
  rw [h1, h2]
  unfold twoUnitPayoff
  push_cast
  ring

/-! ### Densities -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- The distribution function `H` of a nonnegative random variable with the density `h`, and
`∫₀ᵇ H(z) dz = b H(b) - ∫₀ᵇ y h(y) dy`. -/
theorem density_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) {h : ℝ → ℝ} (hh : Measurable h)
    (hh0 : ∀ y, 0 ≤ h y) (hd : P.map Y = volume.withDensity fun y => ENNReal.ofReal (h y))
    {b : ℝ} (hb : 0 ≤ b) :
    P.real {w | Y w ≤ b} = (∫ y in (0 : ℝ)..b, h y) ∧
      ∫ z in (0 : ℝ)..b, P.real {w | Y w ≤ z} =
        b * (∫ y in (0 : ℝ)..b, h y) - ∫ y in (0 : ℝ)..b, y * h y := by
  -- integrals over the event `Y ≤ b`
  have key : ∀ g : ℝ → ℝ, Measurable g →
      ∫ w, {w | Y w ≤ b}.indicator (fun w => g (Y w)) w ∂P = ∫ y in (0 : ℝ)..b, h y * g y := by
    intro g hg
    have h1 : ∫ w, {w | Y w ≤ b}.indicator (fun w => g (Y w)) w ∂P =
        ∫ y, (Set.Iic b).indicator g y ∂(P.map Y) := by
      rw [integral_map hY.aemeasurable
        (hg.indicator measurableSet_Iic).aestronglyMeasurable]
      rfl
    have h2 : ∀ᵐ y ∂(P.map Y), (Set.Iic b).indicator g y = (Set.Ioc 0 b).indicator g y := by
      have h3 : ∀ᵐ y ∂(P.map Y), 0 ≤ y :=
        (ae_map_iff hY.aemeasurable (measurableSet_le measurable_const measurable_id)).2 h0
      have h4 : ∀ᵐ y ∂(P.map Y), y ≠ 0 := by
        rw [hd]
        exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)
      filter_upwards [h3, h4] with y h5 h6
      have h7 : 0 < y := lt_of_le_of_ne h5 h6.symm
      simp [Set.indicator_apply, h7]
    rw [h1, integral_congr_ae h2, hd, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hb,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hh.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    simp only [ENNReal.toReal_ofReal (hh0 y), smul_eq_mul]
  have hint : IntervalIntegrable h volume 0 b := by
    have h1 : Integrable h volume := by
      refine ⟨hh.aestronglyMeasurable, ?_⟩
      have h2 : ∫⁻ y, ENNReal.ofReal (h y) = 1 := by
        have h3 : IsProbabilityMeasure (P.map Y) := 
          (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
        have h4 := h3.measure_univ
        rwa [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h4
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hh0), h2]
      exact ENNReal.one_lt_top
    exact h1.intervalIntegrable
  constructor
  · have h1 := key (fun _ => 1) measurable_const
    rw [integral_indicator_const _ (measurableSet_le hY measurable_const), smul_eq_mul,
      mul_one] at h1
    simpa using h1
  · rw [← (integral_max_sub hY h0 hb).2]
    have h1 := key (fun y => b - y) (measurable_const.sub measurable_id)
    have h2 : ∀ w, max (b - Y w) 0 = {w | Y w ≤ b}.indicator (fun w => b - Y w) w := fun w => by
      by_cases hw : Y w ≤ b
      · rw [Set.indicator_of_mem (show w ∈ {w | Y w ≤ b} from hw), max_eq_left (by linarith)]
      · rw [Set.indicator_of_notMem (show w ∉ {w | Y w ≤ b} from hw),
          max_eq_right (by linarith)]
    simp only [h2]
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hint.const_mul b) (hint.continuousOn_mul (g := fun y => y) continuousOn_id)]
    exact intervalIntegral.integral_congr fun y _ => by ring

/-- **p. 193** (Krishna): if the competing bids `c_1` and `c_2` have the densities `h_1` and `h_2`
and the distribution functions `H_1` and `H_2`, the expected payoff from the bids `(b_1, b_2)` is
`H_1(b_2) (x_1 + x_2) - 2 ∫₀^{b_2} c h_1(c) dc + [H_2(b_1) - H_1(b_2)] x_1`
`- [H_2(b_2) - H_1(b_2)] b_2 - ∫_{b_2}^{b_1} c h_2(c) dc`. -/
theorem claim_13_payoff_density (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2) {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (h₁0 : ∀ y, 0 ≤ h₁ y) (h₂0 : ∀ y, 0 ≤ h₂ y)
    (hd₁ : (Measure.pi μ).map (rivalBid β₂ i 0) =
      volume.withDensity fun y => ENNReal.ofReal (h₁ y))
    (hd₂ : (Measure.pi μ).map (rivalBid β₂ i 1) =
      volume.withDensity fun y => ENNReal.ofReal (h₂ y)) :
    let H₁ := fun z => ∫ y in (0 : ℝ)..z, h₁ y
    let H₂ := fun z => ∫ y in (0 : ℝ)..z, h₂ y
    let x := (val₂ i t).1
    let b := a.1
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      H₁ (b 1) * (x 0 + x 1) - 2 * (∫ c in (0 : ℝ)..b 1, c * h₁ c) +
        (H₂ (b 0) - H₁ (b 1)) * x 0 - (H₂ (b 1) - H₁ (b 1)) * b 1 -
          ∫ c in b 1..b 0, c * h₂ c := by
  intro H₁ H₂ x b
  have hm := fun k => measurable_rivalBid hβ i k
  have hnt : ∀ (k : Fin 2) (h : ℝ → ℝ), (Measure.pi μ).map (rivalBid β₂ i k) =
      volume.withDensity (fun y => ENNReal.ofReal (h y)) → ∀ v,
        ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i k x ≠ v := fun k h hd v => by
    have h1 : ∀ᵐ y ∂((Measure.pi μ).map (rivalBid β₂ i k)), y ≠ v := by
      rw [hd]
      exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume v)
    exact ae_of_ae_map (hm k).aemeasurable h1
  rw [claim_13_payoff_two μ hval hβ i t a ((hnt 0 h₁ hd₁ _).and (hnt 1 h₂ hd₂ _))]
  have hn := fun k => Filter.Eventually.of_forall (f := ae (Measure.pi μ)) (rivalBid_nonneg β₂ i k)
  have f1 := density_facts (hm 0) (hn 0) hh₁ h₁0 hd₁ (a.2.2 1)
  have f2 := density_facts (hm 1) (hn 1) hh₂ h₂0 hd₂ (a.2.2 1)
  have f3 := density_facts (hm 1) (hn 1) hh₂ h₂0 hd₂ (a.2.2 0)
  have hint : ∀ u v, 0 ≤ u → 0 ≤ v → IntervalIntegrable (fun c => c * h₂ c) volume u v := by
    have h1 : Integrable h₂ volume := by
      refine ⟨hh₂.aestronglyMeasurable, ?_⟩
      have h3 : IsProbabilityMeasure ((Measure.pi μ).map (rivalBid β₂ i 1)) :=
        (Measure.isProbabilityMeasure_map_iff (hm 1).aemeasurable).2 inferInstance
      have h4 := h3.measure_univ
      rw [hd₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h4
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h₂0), h4]
      exact ENNReal.one_lt_top
    exact fun u v _ _ => h1.intervalIntegrable.continuousOn_mul (g := fun c => c)
      continuousOn_id
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (b 1) le_rfl (a.2.2 1)) (hint (b 1) (b 0) (a.2.2 1) (a.2.2 0))
  unfold twoUnitPayoff
  dsimp only
  rw [f1.1, f3.1, f1.2, f2.2, f3.2, ← h4]
  change H₂ (b 0) * (x 0 - b 0) + (b 0 * H₂ (b 0) - _) + H₁ (b 1) * (x 1 - b 1) +
    2 * (b 1 * H₁ (b 1) - _) - (b 1 * H₂ (b 1) - _) = _
  ring

/-! ### The derivative -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- **Equation (13.5)** (Krishna, p. 193): the derivative of the expected payoff with respect to the
bid for the second unit is `h_1(b_2) (x_2 - b_2) - [H_2(b_2) - H_1(b_2)]`. Here `h_1(b_2)` is the
derivative of `H_1` at `b_2`; it is enough that `H_2` is continuous there, so that `c_2` may have
atoms elsewhere. -/
theorem equation_13_5 {H₁ H₂ : ℝ → ℝ} (hm₁ : Monotone H₁) (hm₂ : Monotone H₂) {b₂ h₁ : ℝ}
    (hd : HasDerivAt H₁ h₁ b₂) (hc : ContinuousAt H₂ b₂) (x₁ x₂ b₁ : ℝ) :
    HasDerivAt (fun b => twoUnitPayoff H₁ H₂ x₁ x₂ b₁ b)
      (h₁ * (x₂ - b₂) - (H₂ b₂ - H₁ b₂)) b₂ := by
  have d1 := intervalIntegral.integral_hasDerivAt_right (a := 0) hm₁.intervalIntegrable
    (hm₁.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hd.continuousAt
  have d2 := intervalIntegral.integral_hasDerivAt_right (a := 0) hm₂.intervalIntegrable
    (hm₂.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hc
  have d3 := hd.mul ((hasDerivAt_const b₂ x₂).sub (hasDerivAt_id b₂))
  have d4 := (((d3.const_add (H₂ b₁ * (x₁ - b₁) + ∫ z in (0 : ℝ)..b₁, H₂ z)).add
    (d1.const_mul 2)).sub d2)
  refine (d4.congr_deriv ?_)
  simp only [Pi.sub_apply, id]
  ring

omit [∀ (i : ι), MeasurableSingletonClass (X i)] in
/-- **p. 193** (Krishna): at `b_2 = x_2` the derivative (13.5) is `-[H_2(x_2) - H_1(x_2)]`, which is
`-P(c_2 ≤ x_2 < c_1)`. It is at most zero, and it is negative if and only if this probability is
positive. -/
theorem claim_13_derivative_at_value (hβ : ∀ i, Measurable (β₂ i)) (i : ι) (h₁ x₂ : ℝ) :
    let H := fun (k : Fin 2) z => (Measure.pi μ).real {x | rivalBid β₂ i k x ≤ z}
    h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) =
        -(Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} ∧
      H 0 x₂ ≤ H 1 x₂ ∧ (h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) < 0 ↔
        0 < Measure.pi μ {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x}) := by
  intro H
  have h1 : {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} =
      {x | rivalBid β₂ i 1 x ≤ x₂} \ {x | rivalBid β₂ i 0 x ≤ x₂} := by
    ext x; simp
  have h2 : {x | rivalBid β₂ i 0 x ≤ x₂} ⊆ {x | rivalBid β₂ i 1 x ≤ x₂} := fun x hx =>
    (competing_antitone _ i (by decide)).trans hx
  have h3 := measureReal_sdiff (μ := Measure.pi μ) h2
    (measurableSet_le (measurable_rivalBid hβ i 0) measurable_const)
  have h4 : h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) =
      -(Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} := by
    rw [h1, h3]; ring
  refine ⟨h4, measureReal_mono h2, ?_⟩
  rw [h4, neg_lt_zero, measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩

/-- **p. 193** (Krishna): in an equilibrium in which the first bids are truthful and no bid exceeds
the marginal value, `H_1(x_2) < H_2(x_2)` for `0 < x_2 < ω`: with positive probability exactly one
rival bid exceeds `x_2`. Hence the derivative (13.5) is negative at `b_2 = x_2`. -/
theorem claim_13_derivative_neg {ω : ℝ} {ν : ι → Measure (valueSet ω 2)}
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, IsValueLaw ω 2 ((ν i).map (↑)))
    {β : ι → valueSet ω 2 → BidVec 2} (hfirst : ∀ i t, (β i t).1 0 = t.1 0)
    (hle : ∀ i t, (β i t).1 1 ≤ t.1 1) (i : ι) {v : ℝ} (hv : 0 < v) (hvω : v < ω) :
    0 < Measure.pi ν {x | rivalBid β i 1 x ≤ v ∧ v < rivalBid β i 0 x} := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine (pos_one_high (K := 2) (by decide) hν hv hvω {j}).trans_le (measure_mono fun x hx => ?_)
  have hx1 : ∀ l, l ≠ j → (x l).1 0 < v := fun l hl => by
    have := (hx l).1
    simpa [hl] using this
  have hx2 : v < (x j).1 0 := by
    have := (hx j).1
    simpa using this
  have hx3 : ∀ l, (x l).1 1 < v := fun l => (hx l).2 1 (by decide)
  constructor
  · refine not_lt.1 fun h => ?_
    unfold rivalBid at h
    rw [competing, lt_orderStat_iff (by omega)
      ((Nat.succ_le_of_lt (1 : Fin 2).2).trans (le_card_rivalBids i))] at h
    refine absurd h (not_le.2 (Nat.lt_succ_of_le (Finset.card_le_one.2 fun c hc d hd => ?_)))
    have h1 : ∀ c : {l // l ≠ i} × Fin 2, v < (β c.1 (x c.1)).1 c.2 →
        c = (⟨j, hj⟩, 0) := fun c hc => by
      rcases Fin.exists_fin_two.1 ⟨c.2, rfl⟩ with h2 | h2
      · rw [h2, hfirst] at hc
        refine Prod.ext (Subtype.ext ?_) h2
        by_contra h3
        linarith [hx1 _ h3]
      · rw [h2] at hc
        linarith [hle c.1 (x c.1), hx3 c.1]
    rw [h1 c (Finset.mem_filter.1 hc).2, h1 d (Finset.mem_filter.1 hd).2]
  · refine (hx2.trans_eq (hfirst j (x j)).symm).trans_le ?_
    exact le_competing_of_ne (b := fun l => (β l (x l)).1) hj (β j (x j)).2.1 0

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Symmetric equilibria of the uniform-price auction with two bidders

Tools for the examples in Krishna, *Auction Theory*, §13.4 and Problems 13.1 and 13.3.

* `unitValue`: the expected contribution of one unit to the payoff in terms of the distributions of
  the bids to be defeated.
* `twoBidder_isBNEOn`: in a symmetric model with two bidders and independent signals, a strategy is
  an equilibrium of the uniform-price auction if the bid for every unit maximizes the contribution
  of this unit. All bid vectors are allowed as deviations.
* `valueLawOn`: a distribution of value vectors as a measure on the set `X`; `uniformValues K`: the
  order statistics of `K` uniform draws; `uniformValues_cdf`: their distribution functions.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The contribution of one unit -/

/-- The expected contribution of unit `m` (numbered from `0`) to the payoff if its value is `x`, the
bid for it is `b`, and `c`, `c'` are the bids to be defeated for this unit and for the one before
it. At a tie the unit is counted as won if this is a gain. -/
noncomputable def unitValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c c' : Ω → ℝ) (m : ℕ)
    (x b : ℝ) : ℝ :=
  P.real {w | c w < b} * (x - b) + P.real {w | c w = b} * max (x - b) 0 +
    (m + 1) * (∫ z in (0 : ℝ)..b, P.real {w | c w ≤ z}) -
      m * ∫ z in (0 : ℝ)..b, P.real {w | c' w ≤ z}

theorem unitValue_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h0 : ∀ w, 0 ≤ c w)
    (h0' : ∀ w, 0 ≤ c' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => unitSurplus m x b (c w) (c' w)) P ∧
      Integrable (fun w => unitTie x b (c w)) P ∧
        ∫ w, unitSurplus m x b (c w) (c' w) ∂P + ∫ w, unitTie x b (c w) ∂P =
          unitValue P c c' m x b := by
  have h1 := integral_unitSurplus (P := P) hc hc' (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall h0') m x hb
  have hm : MeasurableSet {w | c w = b} := hc (measurableSet_singleton b)
  have h2 : (fun w => unitTie x b (c w)) = {w | c w = b}.indicator fun _ => max (x - b) 0 := by
    funext w
    by_cases h : c w = b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w = b} from h), unitTie, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w = b} from h), unitTie, ite_eq_right h]
  refine ⟨h1.1, ?_, ?_⟩
  · rw [h2]
    exact (integrable_const _).indicator hm
  · rw [h1.2, h2, integral_indicator_const _ hm, smul_eq_mul, unitValue]
    ring

/-! ### Two bidders -/

variable {K : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The bid of the rival to be defeated for the unit before unit `l`, or `0` for the first unit. -/
noncomputable def prevRival (β : X → BidVec K) (l : Fin K) (y : X) : ℝ :=
  if (l : ℕ) = 0 then 0 else (β y).1 (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem prevRival_nonneg (β : X → BidVec K) (l : Fin K) (y : X) : 0 ≤ prevRival β l y := by
  unfold prevRival
  split_ifs
  · exact le_rfl
  · exact (β y).2.2 _

omit [MeasurableSingletonClass X] in
theorem measurable_prevRival {β : X → BidVec K} (hβ : Measurable β) (l : Fin K) :
    Measurable (prevRival β l) := by
  unfold prevRival
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)

/-- With two bidders the bids to be defeated by one of them are the bids of the other one. -/
theorem two_competing (i : Fin 2) (a : BidVec K) (b : BidVec K) (l : Fin K) :
    competing (bidsWith (fun _ => b) i a) i l = b.1 l := by
  have h1 : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  rw [competing_of_two (bidsWith_antitone _ _ _) (h1 i).1 (h1 i).2, bidsWith_of_ne _ (h1 i).1]

/-- With two bidders and signals that are independent draws from `μ`, the interim payoff in a
standard auction is an integral over the signal of the rival. -/
theorem twoBidder_interim {A : MultiunitFormat (Fin 2) K} (hA : A.IsMeasurable) (μ : Measure X)
    [IsProbabilityMeasure μ] {val β : X → BidVec K} (hval : Measurable val) (hβ : Measurable β)
    (i : Fin 2) (t : X) (a : BidVec K) :
    (A.privateGame (SignalStructure.indep fun _ : Fin 2 => μ) fun _ => val).interim
        (fun _ => β) i t a =
      ∫ y, A.payoff (bidsWith (fun _ => β y) i a) i (totalValue (val t).1) ∂μ := by
  have hu : ∀ i j : Fin 2, j ≠ i → j = i + 1 := by decide
  have h1 : ∀ x : Fin 2 → X, bidsWith (playAt (fun _ => β) x) i a =
      bidsWith (fun _ => β (x (i + 1))) i a := fun x => funext fun j => by
    by_cases hj : j = i
    · subst hj; rw [bidsWith_self, bidsWith_self]
    · rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj, hu i j hj]; rfl
  have h2 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
  have h3 : Measurable fun y => A.payoff (bidsWith (fun _ => β y) i a) i
      (totalValue (val t).1) := by
    refine hA.payoff i (measurable_pi_iff.2 fun j => ?_) fun n => measurable_const
    by_cases hj : j = i
    · subst hj
      simp only [bidsWith_self]
      exact measurable_const
    · simp only [bidsWith_of_ne _ hj]
      exact measurable_subtype_coe.comp hβ
  rw [interim_eq_integral hA (fun _ => μ) (fun _ => hval) fun _ => hβ]
  simp only [h1]
  have h4 := integral_map h2.measurable.aemeasurable (f := fun y => A.payoff
    (bidsWith (fun _ => β y) i a) i (totalValue (val t).1))
    (by rw [h2.map_eq]; exact h3.aestronglyMeasurable)
  rw [h2.map_eq] at h4
  exact h4.symm

/-- **A sufficient condition for equilibrium** in the uniform-price auction with two bidders whose
signals are independent draws from `μ`. Suppose the strategy `β` has bounded bids and the types
in `T` do not bid more than their marginal values. If for every type in `T` and every unit `l` the
bid for unit `l` maximizes the expected contribution of this unit, even if ties are broken in favour
of the deviating bidder, then no type in `T` can gain by another bid vector. -/
theorem twoBidder_isBNEOn (μ : Measure X) [IsProbabilityMeasure μ] {val β : X → BidVec K}
    (hval : Measurable val) (hβ : Measurable β) {C : ℝ} (hC : ∀ t l, (β t).1 l ≤ C)
    (T : Set X) (hle : ∀ t ∈ T, ∀ l, (β t).1 l ≤ (val t).1 l)
    (hopt : ∀ t ∈ T, ∀ l : Fin K, ∀ b, 0 ≤ b →
      unitValue μ (fun y => (β y).1 (Fin.rev l)) (prevRival β l) l ((val t).1 l) b ≤
        ∫ y, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l)) (prevRival β l y) ∂μ) :
    ((uniformPrice (Fin 2) K).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => val).IsBNEOn (fun _ => T) fun _ => β := by
  intro i t ht a
  have hN : ∀ i : Fin 2, i + 1 ≠ i := by decide
  have hu : ∀ i j : Fin 2, j ≠ i → j = i + 1 := by decide
  -- the interim payoff is an integral over the signal of the rival
  have hint : ∀ a : BidVec K, ((uniformPrice (Fin 2) K).privateGame
      (SignalStructure.indep fun _ : Fin 2 => μ) fun _ => val).interim (fun _ => β) i t a =
        ∫ y, (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
          (totalValue (val t).1) ∂μ ∧
      Integrable (fun y => (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
          (totalValue (val t).1)) μ := fun a => by
    have h1 : ∀ x : Fin 2 → X, bidsWith (playAt (fun _ => β) x) i a =
        bidsWith (fun _ => β (x (i + 1))) i a := fun x => funext fun j => by
      by_cases hj : j = i
      · subst hj; rw [bidsWith_self, bidsWith_self]
      · rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj, hu i j hj]; rfl
    have h2 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
    have h3 : Measurable fun y => (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
        (totalValue (val t).1) := by
      refine uniformPrice_isMeasurable.payoff i (measurable_pi_iff.2 fun j => ?_)
        fun n => measurable_const
      by_cases hj : j = i
      · subst hj
        simp only [bidsWith_self]
        exact measurable_const
      · simp only [bidsWith_of_ne _ hj]
        exact measurable_subtype_coe.comp hβ
    constructor
    · exact twoBidder_interim uniformPrice_isMeasurable μ hval hβ i t a
    · have h4 := integrable_uniformPrice_payoff (fun _ : Fin 2 => μ) (β := fun _ => β)
        (fun _ => hβ) (i := i) (C := C) (Filter.Eventually.of_forall fun x j _ l => hC (x j) l)
        (val t) a
      simp only [h1] at h4
      have h5 := h2.integrable_comp (g := fun y => (uniformPrice (Fin 2) K).payoff
        (bidsWith (fun _ => β y) i a) i (totalValue (val t).1)) h3.aestronglyMeasurable
      exact h5.1 h4
  have hprev : ∀ (y : X) (a : BidVec K) (l : Fin K),
      prevBid (bidsWith (fun _ => β y) i a) i l = prevRival β l y := fun y a l => by
    unfold prevBid prevRival
    split_ifs
    · rfl
    · exact two_competing _ _ _ _
  have hmr : ∀ l : Fin K, Measurable fun y => (β y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)
  have hv := fun (l : Fin K) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) => unitValue_eq (P := μ) (hmr l)
    (measurable_prevRival hβ l) (fun y => (β y).2.2 _) (prevRival_nonneg β l) l x hb
  have hadd : ∀ l : Fin K, Integrable (fun y => unitSurplus l ((val t).1 l) (a.1 l)
      ((β y).1 (Fin.rev l)) (prevRival β l y) + unitTie ((val t).1 l) (a.1 l)
        ((β y).1 (Fin.rev l))) μ := fun l => (hv l _ (a.2.2 l)).1.add (hv l _ (a.2.2 l)).2.1
  rw [(hint a).1, (hint (β t)).1]
  calc ∫ y, (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
        (totalValue (val t).1) ∂μ
      ≤ ∫ y, ∑ l : Fin K, (unitSurplus l ((val t).1 l) (a.1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) + unitTie ((val t).1 l) (a.1 l) ((β y).1 (Fin.rev l))) ∂μ := by
        refine integral_mono (hint a).2 (integrable_finsetSum _ fun l _ => hadd l) fun y => ?_
        have h1 := uniformPrice_payoff_le_units (bidsWith_antitone (fun _ => β y) i a) i (val t).1
        simp only [two_competing, hprev, bidsWith_self] at h1
        exact h1
    _ = ∑ l : Fin K, unitValue μ (fun y => (β y).1 (Fin.rev l)) (prevRival β l) l
          ((val t).1 l) (a.1 l) := by
        rw [integral_finsetSum _ fun l _ => hadd l]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← (hv l _ (a.2.2 l)).2.2]
        exact integral_add (hv l _ (a.2.2 l)).1 (hv l _ (a.2.2 l)).2.1
    _ ≤ ∑ l : Fin K, ∫ y, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) ∂μ :=
        Finset.sum_le_sum fun l _ => hopt t ht l _ (a.2.2 l)
    _ = ∫ y, ∑ l : Fin K, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) ∂μ :=
        (integral_finsetSum _ fun l _ => (hv l _ ((β t).2.2 l)).1).symm
    _ ≤ _ := by
        refine integral_mono (integrable_finsetSum _ fun l _ => (hv l _ ((β t).2.2 l)).1)
          (hint (β t)).2 fun y => ?_
        have h1 := le_uniformPrice_payoff_units (bidsWith_antitone (fun _ => β y) i (β t)) i
          (x := (val t).1) (by rw [bidsWith_self]; exact hle t ht)
        simp only [two_competing, hprev, bidsWith_self] at h1
        exact h1

/-- The bid to be defeated is almost surely `0`: whatever the bid for the unit, its contribution is
at most its value. -/
theorem unitValue_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : ∀ w, c w = 0) (hc' : ∀ w, c' w = 0) (m : ℕ) {x b : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ b) : unitValue P c c' m x b ≤ x ∧ ∫ w, unitSurplus m x x (c w) (c' w) ∂P = x := by
  have h1 : ∀ d : Ω → ℝ, (∀ w, d w = 0) → ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} = b :=
    fun d hd => by
      have : ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} = ∫ _z in (0 : ℝ)..b, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le hb] at hz
        simp [hd, hz.1]
      rw [this]; simp
  constructor
  · rw [unitValue, h1 c hc, h1 c' hc']
    simp only [hc]
    rcases hb.eq_or_lt with h | h
    · simp [← h, hx]
    · simp [h, h.ne]
      linarith
  · simp only [hc, hc', unitSurplus]
    rw [integral_const, probReal_univ, one_smul]
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · simp only [h, ↓reduceIte, sub_zero, max_eq_left hx]
      ring

/-- If the values and the bids to be defeated are at most `1`, a bid above `1` is no better than the
bid `1`. -/
theorem unitValue_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h1 : ∀ w, c w ≤ 1)
    (h1' : ∀ w, c' w ≤ 1) (m : ℕ) {x b : ℝ} (hx : x ≤ 1) (hb : 1 < b) :
    unitValue P c c' m x b ≤ unitValue P c c' m x 1 := by
  have key : ∀ d : Ω → ℝ, Measurable d → (∀ w, d w ≤ 1) → ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} =
      (∫ z in (0 : ℝ)..1, P.real {w | d w ≤ z}) + (b - 1) := fun d hd hd1 => by
    have hm : Monotone fun z => P.real {w | d w ≤ z} := fun z z' hz =>
      measureReal_mono fun w hw => le_trans hw hz
    rw [← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (a := 0) (b := 1))
      (hm.intervalIntegrable (a := 1) (b := b))]
    congr 1
    have : ∫ z in (1 : ℝ)..b, P.real {w | d w ≤ z} = ∫ _z in (1 : ℝ)..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hb.le] at hz
      have h2 : {w | d w ≤ z} = Set.univ := Set.eq_univ_of_forall fun w => (hd1 w).trans hz.1
      simp only [h2, probReal_univ]
    rw [this]; simp
  have h2 : {w | c w < b} = Set.univ := Set.eq_univ_of_forall fun w => (h1 w).trans_lt hb
  have h3 : {w | c w = b} = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
    absurd (h1 w) (not_le.2 (hb.trans_eq (show c w = b from hw).symm))
  have h4 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
  have h5 : P.real {w | c w < 1} ≤ 1 := measureReal_le_one
  rw [unitValue, unitValue, key c hc h1, key c' hc' h1', h2, h3, h4]
  simp only [probReal_univ, measureReal_empty]
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 hx)]

/-! ### Value distributions on the set of value vectors -/

/-- A distribution of value vectors as a measure on the set `X` of value vectors. -/
noncomputable def valueLawOn (ω : ℝ) (K : ℕ) (ν : Measure (Fin K → ℝ)) : Measure (valueSet ω K) :=
  ν.comap (↑)

theorem measurableSet_valueSet (ω : ℝ) (K : ℕ) : MeasurableSet (valueSet ω K) := by
  have h1 : valueSet ω K = {x | Antitone x} ∩ ⋂ k, {x | 0 ≤ x k ∧ x k ≤ ω} := by
    ext x; simp [valueSet]
  rw [h1]
  refine (measurableSet_antitone_vec K).inter (MeasurableSet.iInter fun k => ?_)
  exact (measurableSet_le measurable_const (measurable_pi_apply k)).inter
    (measurableSet_le (measurable_pi_apply k) measurable_const)

theorem valueLawOn_map {ω : ℝ} {K : ℕ} {ν : Measure (Fin K → ℝ)} (h : ∀ᵐ x ∂ν, x ∈ valueSet ω K) :
    (valueLawOn ω K ν).map (↑) = ν := by
  rw [valueLawOn, map_comap_subtype_coe (measurableSet_valueSet ω K),
    Measure.restrict_eq_self_of_ae_mem h]

theorem isProbabilityMeasure_valueLawOn {ω : ℝ} {K : ℕ} {ν : Measure (Fin K → ℝ)}
    [IsProbabilityMeasure ν] (h : ∀ᵐ x ∂ν, x ∈ valueSet ω K) :
    IsProbabilityMeasure (valueLawOn ω K ν) := by
  have h1 : IsProbabilityMeasure ((valueLawOn ω K ν).map ((↑) : valueSet ω K → Fin K → ℝ)) := by
    rw [valueLawOn_map h]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 h1

/-- The value vectors of the multiuse model with `K` independent uses whose values are uniform on
`[0, 1]`: the order statistics of `K` uniform draws. For `K = 2` this is the uniform distribution on
`X`, with the density `2`. -/
noncomputable def uniformValues (K : ℕ) : Measure (valueSet 1 K) :=
  valueLawOn 1 K ((Measure.pi fun _ : Fin K => (ValueDist.uniformDist 1 one_pos).law).map
    (multiuseValue K))

theorem uniformValues_isValueLaw (K : ℕ) :
    IsValueLaw 1 K ((uniformValues K).map (↑)) ∧ IsProbabilityMeasure (uniformValues K) := by
  have h := uniformValueLaw K
  have := h.prob
  refine ⟨?_, isProbabilityMeasure_valueLawOn h.mem⟩
  rw [uniformValues, valueLawOn_map h.mem]
  exact h

/-- The distribution functions of the marginal values in the model with uniform draws. -/
theorem uniformValues_cdf {K : ℕ} (k : Fin K) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (uniformValues K).real {t | t.1 k ≤ y} = ∑ j ∈ Finset.range (k + 1),
      (K.choose j : ℝ) * (y ^ (K - j) * (1 - y) ^ j) := by
  set D := ValueDist.uniformDist 1 one_pos with hD
  have hprob := D.isProbabilityMeasure_law
  have h1 : (uniformValues K).real {t | t.1 k ≤ y} =
      ((uniformValues K).map ((↑) : valueSet 1 K → Fin K → ℝ)).real {x | x k ≤ y} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_subtype_coe
      (measurableSet_le (measurable_pi_apply k) measurable_const)]
    rfl
  have hself : (multiuseValue K : (Fin K → ℝ) → Fin K → ℝ) = orderStats K := by
    funext z k
    simp [multiuseValue, padUnits]
  rw [h1, uniformValues, valueLawOn_map (uniformValueLaw K).mem, hself, measureReal_def,
    Measure.map_apply (measurable_orderStats K)
      (measurableSet_le (measurable_pi_apply k) measurable_const)]
  have h2 := orderStatCDF_eq D.law (Fintype.card_fin K) (k + 1) y
  have h3 := orderStatCDF_eq_sum D.law (Nat.succ_pos k) (Nat.succ_le_of_lt k.2) y
  rw [orderStat_law_real_Iic, ValueDist.uniformDist_F one_pos hy, div_one] at h3
  rw [← h3, h2, measureReal_def]
  rfl

/-- In the model with uniform draws, a given value of a unit has probability zero. -/
theorem uniformValues_atom {K : ℕ} (k : Fin K) (y : ℝ) :
    (uniformValues K).real {t | t.1 k = y} = 0 ∧
      (uniformValues K).real {t | t.1 k < y} = (uniformValues K).real {t | t.1 k ≤ y} := by
  have := (uniformValues_isValueLaw K).2
  have h1 : ∀ᵐ t ∂(uniformValues K), t.1 k ≠ y :=
    (ae_of_ae_map measurable_subtype_coe.aemeasurable ((uniformValues_isValueLaw K).1.ae_notMem
      (Set.countable_singleton y))).mono fun t ht => ht k
  constructor
  · have h2 : uniformValues K {t | t.1 k = y} = 0 := measure_eq_zero_iff_ae_notMem.2 h1
    rw [measureReal_def, h2, ENNReal.toReal_zero]
  · refine measureReal_congr ?_
    filter_upwards [h1] with t ht
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h ht⟩

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An equilibrium of the uniform-price auction with the price zero

Krishna, *Auction Theory*, Example 13.1 (p. 195).

Two units are sold to two bidders whose value vectors are uniformly distributed on `X` with `ω = 1`
(density `2`). `example_13_1`: bidding `β(x_1, x_2) = (x_1, 0)` is a symmetric equilibrium in
undominated strategies. `example_13_1_outcome`: each bidder wins one unit, and the price is zero.
`example_13_1_derivative`, `example_13_1_bound`: the derivative of the expected payoff in the book.
`example_13_1_inefficient`: the equilibrium is inefficient, as Proposition 13.5 says.

Low revenue and the number of bidders (end of Example 13.1): `claim_13_low_revenue`: if there are
more bidders than units, the price is at least the `(K + 1)`-th highest value of a first unit
whenever the first bids are truthful, so it is positive almost surely in every undominated
equilibrium. `claim_13_low_revenue_printed_false`: without "undominated" the remark is false: with
any numbers of bidders and units there is an equilibrium with the price zero.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The equilibrium -/

/-- The strategy `β(x_1, x_2) = (x_1, 0)`. -/
noncomputable def zeroSecond (t : valueSet 1 2) : BidVec 2 := pairBid (t.1 0) 0 (t.2.2 0).1 le_rfl

theorem zeroSecond_apply (t : valueSet 1 2) : (zeroSecond t).1 0 = t.1 0 ∧ (zeroSecond t).1 1 = 0 :=
  ⟨rfl, rfl⟩

theorem measurable_zeroSecond : Measurable zeroSecond := by
  have h1 : Measurable fun t : valueSet 1 2 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact h1
  · exact measurable_const

/-- **p. 195** (Krishna): `F_1(x_1) = (x_1)²`. -/
theorem example_13_1_cdf {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (uniformValues 2).real {t | t.1 0 ≤ y} = y ^ 2 := by
  rw [uniformValues_cdf 0 hy]
  simp

/-- **p. 195** (Krishna): the derivative of
`F_1(b) (x_1 + x_2) - 2 ∫₀ᵇ y f_1(y) dy + (1 - F_1(b)) (x_1 - b)`, where `F_1(y) = y²` and
`f_1(y) = 2 y`, is `2 b (x_2 - b) - 1 + b²`. -/
theorem example_13_1_derivative (x₁ x₂ b : ℝ) :
    HasDerivAt (fun b : ℝ => b ^ 2 * (x₁ + x₂) - 2 * (∫ y in (0 : ℝ)..b, y * (2 * y)) +
      (1 - b ^ 2) * (x₁ - b)) (2 * b * (x₂ - b) - 1 + b ^ 2) b := by
  have h1 : ∀ b : ℝ, ∫ y in (0 : ℝ)..b, y * (2 * y) = 2 * b ^ 3 / 3 := fun b => by
    have : ∀ y : ℝ, y * (2 * y) = 2 * y ^ 2 := fun y => by ring
    simp only [this, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  simp only [h1]
  have h2 := hasDerivAt_pow 2 b
  have h3 := hasDerivAt_pow 3 b
  have h4 := ((h2.mul_const (x₁ + x₂)).sub (((h3.const_mul 2).div_const 3).const_mul 2)).add
    (((hasDerivAt_const b 1).sub h2).mul ((hasDerivAt_const b x₁).sub (hasDerivAt_id b)))
  refine h4.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  norm_num
  ring

/-- **p. 195** (Krishna): for `b ≤ x_2 ≤ 1` the derivative is at most `-(x_2 - b)² ≤ 0`, and so it
is negative if `b < x_2`. -/
theorem example_13_1_bound {x₂ b : ℝ} (h0 : 0 ≤ x₂) (h1 : x₂ ≤ 1) :
    2 * b * (x₂ - b) - 1 + b ^ 2 ≤ -(x₂ - b) ^ 2 ∧ -(x₂ - b) ^ 2 ≤ 0 ∧
      (b < x₂ → 2 * b * (x₂ - b) - 1 + b ^ 2 < 0) := by
  have h2 : 2 * b * (x₂ - b) - 1 + b ^ 2 ≤ -(x₂ - b) ^ 2 := by nlinarith
  refine ⟨h2, by nlinarith [sq_nonneg (x₂ - b)], fun h => h2.trans_lt ?_⟩
  exact neg_neg_iff_pos.2 (pow_pos (sub_pos.2 h) 2)

/-- **Example 13.1** (Krishna, p. 195): with two units, two bidders, and value vectors uniformly
distributed on `X` with `ω = 1`, bidding `β(x_1, x_2) = (x_1, 0)` is a symmetric equilibrium of the
uniform-price auction: no type gains by any other bid vector. The strategies are undominated. -/
theorem example_13_1 :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) (uniformValues 2)
      (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsUndominatedEq fun _ => zeroSecond := by
  have := (uniformValues_isValueLaw 2).2
  have hne : Nonempty (valueSet 1 2) := nonempty_of_isProbabilityMeasure (uniformValues 2)
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn (uniformValues 2)
    measurable_valueBid measurable_zeroSecond (C := 1)
      (fun t => Fin.forall_fin_two.2 ⟨(t.2.2 0).2, zero_le_one⟩) Set.univ
        (fun t _ => Fin.forall_fin_two.2 ⟨le_rfl, (t.2.2 1).1⟩)
          fun t _ => Fin.forall_fin_two.2 ⟨fun b hb => ?_, fun b hb => ?_⟩), fun i => ?_⟩
  · -- the first unit
    have h1 := unitValue_zero (P := uniformValues 2) (c := fun y => (zeroSecond y).1 (Fin.rev 0))
      (c' := prevRival zeroSecond 0) (fun _ => rfl) (fun _ => rfl) 0 (t.2.2 0).1 hb
    exact h1.1.trans h1.2.ge
  · -- the second unit
    have hx := t.2.2 1
    have hr : ∀ y, prevRival zeroSecond 1 y = 0 := fun _ => rfl
    have h2 : ∫ y, unitSurplus ((1 : Fin 2) : ℕ) ((valueBid t).1 1) ((zeroSecond t).1 1)
        ((zeroSecond y).1 (Fin.rev 1)) (prevRival zeroSecond 1 y) ∂(uniformValues 2) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      have h3 : ¬ (zeroSecond y).1 (Fin.rev 1) < 0 := not_lt.2 ((zeroSecond y).2.2 _)
      simp only [unitSurplus, hr, (zeroSecond_apply t).2, h3, ↓reduceIte]
      simp
    rw [h2]
    have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue (uniformValues 2)
        (fun y => (zeroSecond y).1 (Fin.rev 1)) (prevRival zeroSecond 1) ((1 : Fin 2) : ℕ)
          ((valueBid t).1 1) b ≤ 0 := fun b hb => by
      have e1 : (uniformValues 2).real {y | (zeroSecond y).1 (Fin.rev 1) < b} = b ^ 2 :=
        (uniformValues_atom 0 b).2.trans (example_13_1_cdf hb)
      have e2 : (uniformValues 2).real {y | (zeroSecond y).1 (Fin.rev 1) = b} = 0 :=
        (uniformValues_atom 0 b).1
      have e3 : ∫ z in (0 : ℝ)..b, (uniformValues 2).real
          {y | (zeroSecond y).1 (Fin.rev 1) ≤ z} = b ^ 3 / 3 := by
        rw [intervalIntegral.integral_congr (g := fun z => z ^ 2) fun z hz => ?_, integral_pow]
        · norm_num
        · rw [Set.uIcc_of_le hb.1] at hz
          exact example_13_1_cdf ⟨hz.1, hz.2.trans hb.2⟩
      have e4 : ∫ z in (0 : ℝ)..b, (uniformValues 2).real
          {y | prevRival zeroSecond 1 y ≤ z} = b := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun z hz => ?_]
        · simp
        · rw [Set.uIcc_of_le hb.1] at hz
          simp [hr, hz.1]
      rw [unitValue, e1, e2, e3, e4]
      change b ^ 2 * (t.1 1 - b) + 0 * _ + (((1 : ℕ) : ℝ) + 1) * (b ^ 3 / 3) -
        ((1 : ℕ) : ℝ) * b ≤ 0
      push_cast
      nlinarith [mul_nonneg hb.1 (sub_nonneg.2 hb.2), mul_nonneg (sq_nonneg b) (sub_nonneg.2 hx.2),
        mul_nonneg (mul_nonneg hb.1 hb.1) hb.1]
    rcases le_or_gt b 1 with h | h
    · exact key b ⟨hb, h⟩
    · exact (unitValue_le_one (c := fun y => (zeroSecond y).1 (Fin.rev 1))
        ((measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_zeroSecond))
        (measurable_prevRival measurable_zeroSecond 1) (fun y => (y.2.2 0).2)
          (fun y => (hr y).trans_le zero_le_one) _ hx.2 h).trans (key 1 ⟨zero_le_one, le_rfl⟩)
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact (claim_13_undominated_two i (valueBid t) (zeroSecond t)).2 ⟨rfl, (t.2.2 1).1⟩

/-- **Example 13.1** (Krishna, p. 195): "each bidder wins one unit and the price is zero", so that
revenue is zero. This holds whenever the values of the first units are positive, that is, almost
surely. -/
theorem example_13_1_outcome {x : Fin 2 → valueSet 1 2} (hx : ∀ i, 0 < (x i).1 0) :
    let b := fun j => (zeroSecond (x j)).1
    (∀ S, IsWinning b S → ∀ i, units S i = 1) ∧ clearingPrice b = 0 ∧
      (uniformPrice (Fin 2) 2).revenueAt b = 0 := by
  intro b
  have hb : ∀ j, Antitone (b j) := fun j => (zeroSecond (x j)).2.1
  have h1 : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hc : ∀ i k, competing b i k = b (i + 1) k := fun i k =>
    competing_of_two hb (h1 i).1 (h1 i).2 k
  have hu : ∀ S, IsWinning b S → ∀ i, units S i = 1 := fun S hS i => by
    refine (claim_12_units_iff b hb i (by norm_num)).2 ⟨fun k hk => ?_, fun k hk => ?_⟩ S hS
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [hc]
      exact hx i
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hc]
      exact hx (i + 1)
  have hp : clearingPrice b = 0 := by
    obtain ⟨S, hS⟩ := exists_isWinning b
    have h2 := (claim_12_price_a hb hS (i := 0) (k := 0) (by rw [hu S hS]; rfl)).1 1 rfl
    rw [h2, hc]
    exact max_self _
  refine ⟨hu, hp, Finset.sum_eq_zero fun i _ => tieAverage_eq fun S _ => ?_⟩
  change (units S i : ℝ) * clearingPrice b = 0
  rw [hp, mul_zero]

/-- The first values are positive almost surely in Example 13.1. -/
theorem example_13_1_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2),
    ∀ i, 0 < (x i).1 0 := by
  have := (uniformValues_isValueLaw 2).2
  exact ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 2 => uniformValues 2)
    i).quasiMeasurePreserving.ae ((ae_of_ae_map measurable_subtype_coe.aemeasurable
      (uniformValues_isValueLaw 2).1.ae_mem_Ioo).mono fun _ h => (h.2 0).1)

/-- The equilibrium in Example 13.1 is inefficient with positive probability, as Proposition 13.5
says. -/
theorem example_13_1_inefficient :
    ¬ ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ S,
      IsWinning (fun j => (zeroSecond (x j)).1) S → IsEfficientAlloc (fun j => (x j).1) (units S) :=
  have := (uniformValues_isValueLaw 2).2
  proposition_13_5 le_rfl (fun _ => (uniformValues_isValueLaw 2).1) (fun _ => measurable_zeroSecond)
    example_13_1

/-! ### Low revenue and the number of bidders -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

omit [DecidableEq ι] in
/-- If there are more bidders than units and the first bids are at least `y_j`, the clearing price
is at least the `(K + 1)`-th highest of the numbers `y_j`. -/
theorem orderStat_le_clearingPrice (hK : 0 < K) (hN : K < Fintype.card ι) {b : ι → Fin K → ℝ}
    {y : ι → ℝ} (h : ∀ j, y j ≤ b j ⟨0, hK⟩) : orderStat (K + 1) y ≤ clearingPrice b := by
  rw [le_clearingPrice_iff hK]
  have h1 := (le_orderStat_iff (by omega) (by omega) y (orderStat (K + 1) y)).1 le_rfl
  refine h1.trans ?_
  let e : ι ↪ ι × Fin K := ⟨fun j => (j, ⟨0, hK⟩), fun _ _ h => (Prod.ext_iff.1 h).1⟩
  rw [← Finset.card_map e]
  refine Finset.card_le_card fun c hc => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hc
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.trans (h j)⟩

/-- **p. 195** (Krishna), made precise: "low revenue equilibria of this sort cannot arise if the
number of bidders exceeds the number of units". In every undominated equilibrium of the
uniform-price auction with `N > K` the price is positive almost surely: it is at least the `(K +
1)`-th highest of the bidders' values for their last units, and at least the `(K + 1)`-th highest of
their values for their first units if the first bids are truthful, as they are for `K = 2`. -/
theorem claim_13_low_revenue {ω : ℝ} {μ : ι → Measure (valueSet ω K)}
    [∀ i, IsProbabilityMeasure (μ i)] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) {β : ι → valueSet ω K → BidVec K}
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) :
    (∀ x : ι → valueSet ω K, orderStat (K + 1) (fun j => (x j).1 ⟨K - 1, by omega⟩) ≤
        clearingPrice fun j => (β j (x j)).1) ∧
      (∀ x : ι → valueSet ω K, (∀ j, (β j (x j)).1 ⟨0, hK⟩ = (x j).1 ⟨0, hK⟩) →
        orderStat (K + 1) (fun j => (x j).1 ⟨0, hK⟩) ≤ clearingPrice fun j => (β j (x j)).1) ∧
      ∀ᵐ x ∂(Measure.pi μ), 0 < clearingPrice fun j => (β j (x j)).1 := by
  have h1 : ∀ x : ι → valueSet ω K, orderStat (K + 1) (fun j => (x j).1 ⟨K - 1, by omega⟩) ≤
      clearingPrice fun j => (β j (x j)).1 := fun x =>
    orderStat_le_clearingPrice hK hN fun j =>
      (undominated_first (undominated_bids heq j (x j)) (f := ⟨0, hK⟩) rfl).2 _ fun l =>
        Fin.mk_le_mk.2 (by have := l.2; omega)
  refine ⟨h1, fun x hx => orderStat_le_clearingPrice hK hN fun j => (hx j).ge, ?_⟩
  have h2 : ∀ᵐ x ∂(Measure.pi μ), ∀ j, 0 < (x j).1 ⟨K - 1, by omega⟩ := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      ((ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ j).ae_mem_Ioo).mono
        fun _ h => (h.2 _).1)
  filter_upwards [h2] with x hx
  refine lt_of_lt_of_le ?_ (h1 x)
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K + 1) (by omega) (by omega)
    fun j => (x j).1 ⟨K - 1, by omega⟩
  rw [hj]
  exact hx j

/-- The bidders in `J` bid `ω` for one unit and `0` for the others; the other bidders bid `0`. -/
noncomputable def cornerBids {ω : ℝ} (hω : 0 < ω) (J : Finset ι) (i : ι) : BidVec K :=
  if i ∈ J then stepBid K 1 ω hω.le else flatBid K 0 le_rfl

omit [Fintype ι] [Nontrivial ι] in
theorem cornerBids_apply {ω : ℝ} (hω : 0 < ω) (J : Finset ι) (i : ι) :
    (i ∈ J → ∀ k : Fin K, (cornerBids hω J i).1 k = if (k : ℕ) < 1 then ω else 0) ∧
      (i ∉ J → ∀ k : Fin K, (cornerBids hω J i).1 k = 0) :=
  ⟨fun hi k => by simp only [cornerBids, hi, ↓reduceIte, stepBid],
    fun hi k => by simp only [cornerBids, hi, ↓reduceIte, flatBid]⟩

theorem cornerBids_price (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) : clearingPrice (fun j => (cornerBids (K := K) hω J j).1) = 0 := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  have h0 : ∀ i k, 0 ≤ (cornerBids (K := K) hω J i).1 k := fun i => (cornerBids hω J i).2.2
  set b₀ := cornerBids (K := K) hω J with hb₀
  refine le_antisymm (not_lt.1 fun h => ?_) (clearingPrice_nonneg hK h0)
  rw [lt_clearingPrice_iff hK] at h
  refine absurd h (not_le.2 (Nat.lt_succ_of_le ?_))
  have h1 : bidsAbove (fun j => (b₀ j).1) 0 ≤
      (J.image fun j => (j, (⟨0, hK⟩ : Fin K))).card := Finset.card_le_card fun c hc => by
    have hc1 : 0 < (b₀ c.1).1 c.2 := (Finset.mem_filter.1 hc).2
    have hcJ : c.1 ∈ J := by
      by_contra hcJ
      rw [hb₀N _ hcJ] at hc1
      exact lt_irrefl _ hc1
    rw [hb₀J _ hcJ] at hc1
    refine Finset.mem_image.2 ⟨c.1, hcJ, Prod.ext rfl (Fin.ext ?_)⟩
    by_contra hc2
    have hc3 : ¬ (c.2 : ℕ) < 1 := fun h' => hc2 (by change 0 = (c.2 : ℕ); omega)
    simp only [hc3, ↓reduceIte, lt_irrefl] at hc1
  exact h1.trans (Finset.card_image_le.trans_eq hJ)

theorem cornerBids_competing (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι} (i : ι)
    (a : BidVec K) (l : Fin K) (hl : K - l ≤ (J.erase i).card) :
    ω ≤ competing (bidsWith (cornerBids hω J) i a) i (Fin.rev l) := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  set b₀ := cornerBids (K := K) hω J with hb₀
  rw [competing, le_orderStat_iff (by omega)
    ((Nat.succ_le_of_lt (Fin.rev l).2).trans (le_card_rivalBids i))]
  have h1 : ((Fin.rev l : Fin K) : ℕ) + 1 = K - l := by
    rw [Fin.val_rev]; have := l.2; omega
  change ((Fin.rev l : Fin K) : ℕ) + 1 ≤ _
  rw [h1]
  refine hl.trans ?_
  refine Finset.card_le_card_of_injOn (fun j => if hj : j ≠ i then (⟨j, hj⟩, ⟨0, hK⟩) else
    (⟨_, (exists_ne i).choose_spec⟩, ⟨0, hK⟩)) (fun j hj => ?_) fun j hj j' hj' h => ?_
  · obtain ⟨h2, h3⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hj)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    simp only [ne_eq, h2, not_false_eq_true, ↓reduceDIte]
    rw [bidsWith_of_ne _ h2, hb₀J _ h3]
    simp
  · have h2 := (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).1
    have h3 := (Finset.mem_erase.1 (Finset.mem_coe.1 hj')).1
    simp only [ne_eq, h2, h3, not_false_eq_true, ↓reduceDIte, Prod.mk.injEq, and_true] at h
    exact congrArg Subtype.val h

/-- A bidder who wins more units than the rivals in `J` leave to him pays at least `ω` per unit. -/
theorem cornerBids_le_price (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι} (i : ι)
    (a : BidVec K) (S' : Finset (ι × Fin K)) (hS' : IsWinning (bidsWith (cornerBids hω J) i a) S')
    (l : Fin K) (hl : (l : ℕ) < units S' i) (hlJ : K - l ≤ (J.erase i).card) :
    ω ≤ clearingPrice (bidsWith (cornerBids hω J) i a) := by
  have hcomp := cornerBids_competing hK hω (J := J)
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hn := units_le S' i
  have hn1 : units S' i - 1 < K := by omega
  have h1 := claim_12_price_a (bidsWith_antitone b₀ i a) hS' (i := i)
    (k := ⟨units S' i - 1, hn1⟩) (by change _ = units S' i - 1 + 1; omega)
  have h2 := hcomp i a ⟨units S' i - 1, hn1⟩ (by change K - (units S' i - 1) ≤ _; omega)
  rcases hn.eq_or_lt with h3 | h3
  · rw [h1.2 (by change units S' i - 1 + 1 = K; omega)]; exact h2
  · rw [h1.1 ⟨units S' i, h3⟩ (by change units S' i = units S' i - 1 + 1; omega)]
    exact h2.trans (le_max_right _ _)

/-- At these bids the bidders in `J` get one unit each for nothing. -/
theorem cornerBids_payoff (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) (i : ι) (v : BidVec K) :
    (if i ∈ J then v.1 ⟨0, hK⟩ else 0) ≤
      (uniformPrice ι K).payoff (fun j => (cornerBids hω J j).1) i (totalValue v.1) := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hprice : clearingPrice (fun j => (b₀ j).1) = 0 := cornerBids_price hK hω hJ
  have hf : ∀ k : Fin K, (k : ℕ) < 1 → k = ⟨0, hK⟩ := fun k hk => Fin.ext (by simpa using hk)
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S' hS' => ?_
  simp only [hprice, sub_zero]
  split_ifs with hi
  · have h1 : 0 < units S' i := by
      have hmem : (i, (⟨0, hK⟩ : Fin K)) ∈ S' := by
        by_contra hn
        have h2 : S' ⊆ (J.erase i).image fun j => (j, (⟨0, hK⟩ : Fin K)) := fun c hc => by
          have h3 := hS'.2 c hc _ hn
          change (b₀ i).1 ⟨0, hK⟩ ≤ (b₀ c.1).1 c.2 at h3
          rw [hb₀J i hi] at h3
          simp only [zero_lt_one, ↓reduceIte] at h3
          have hcJ : c.1 ∈ J := by
            by_contra hcJ
            rw [hb₀N _ hcJ] at h3
            exact absurd h3 (not_le.2 hω)
          rw [hb₀J _ hcJ] at h3
          have hc2 : (c.2 : ℕ) < 1 := by
            by_contra hc2
            simp only [hc2, ↓reduceIte] at h3
            exact absurd h3 (not_le.2 hω)
          have hc3 : c = (c.1, (⟨0, hK⟩ : Fin K)) := Prod.ext rfl (hf _ hc2)
          refine Finset.mem_image.2 ⟨c.1, Finset.mem_erase.2 ⟨fun h => hn ?_, hcJ⟩, hc3.symm⟩
          rw [← h, ← hc3]
          exact hc
        have h4 := (Finset.card_le_card h2).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hi, hJ, hS'.1] at h4
        omega
      exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hmem, rfl⟩⟩
    have h5 := Finset.single_le_sum (f := fun k : Fin K => if (k : ℕ) < units S' i then
      v.1 k else 0) (fun k _ => by split_ifs; exacts [v.2.2 k, le_rfl])
        (Finset.mem_univ (⟨0, hK⟩ : Fin K))
    simp only [h1, ↓reduceIte] at h5
    exact h5
  · exact totalValue_nonneg v.2.2 _

/-- No other bid vector gives more, if the values are at most `ω`. -/
theorem cornerBids_deviation (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) (i : ι) (v a : BidVec K) (hv : ∀ k, v.1 k ≤ ω) :
    (uniformPrice ι K).payoff (bidsWith (cornerBids hω J) i a) i (totalValue v.1) ≤
      if i ∈ J then v.1 ⟨0, hK⟩ else 0 := by
  have hpr := cornerBids_le_price hK hω (J := J)
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hf : ∀ k : Fin K, (k : ℕ) < 1 → k = ⟨0, hK⟩ := fun k hk => Fin.ext (by simpa using hk)
  have h0' : 0 ≤ if i ∈ J then v.1 ⟨0, hK⟩ else 0 := by split_ifs; exacts [v.2.2 _, le_rfl]
  have hp0 := clearingPrice_nonneg hK (bidsWith_nonneg b₀ i a)
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S' hS' => ?_
  by_cases hp : ω ≤ clearingPrice (bidsWith b₀ i a)
  · refine le_trans (Finset.sum_nonpos fun k _ => ?_) h0'
    split_ifs
    · linarith [hv k]
    · exact le_rfl
  · have h1 : units S' i ≤ if i ∈ J then 1 else 0 := by
      have hn := units_le S' i
      by_contra h2
      split_ifs at h2 with hi
      · refine hp (hpr i a S' hS' ⟨units S' i - 1, by omega⟩
          (by change units S' i - 1 < _; omega) ?_)
        rw [Finset.card_erase_of_mem hi, hJ]
        change K - (units S' i - 1) ≤ K - 1
        omega
      · refine hp (hpr i a S' hS' ⟨0, hK⟩ (by change 0 < _; omega) ?_)
        rw [Finset.erase_eq_of_notMem hi, hJ]
        exact Nat.sub_le _ _
    split_ifs at h1 ⊢ with hi
    · refine (Finset.sum_le_sum (g := fun k : Fin K => if k = ⟨0, hK⟩ then v.1 k else 0)
        fun k _ => ?_).trans_eq (by simp)
      split_ifs with h2 h3 h3
      · linarith
      · exact absurd (hf k (by omega)) h3
      · exact v.2.2 k
      · exact le_rfl
    · rw [Nat.le_zero.1 h1, totalValue_zero]

/-- **p. 195** (Krishna), as printed, is false for equilibria in dominated strategies: let the
values be at most `ω > 0`. For any number of bidders `N ≥ K`, also for `N > K`, there is an ex post
equilibrium of the uniform-price auction in which the price is always zero: `K` bidders bid `ω` for
one unit and `0` for the others, and the other bidders bid `0`. -/
theorem claim_13_low_revenue_printed_false {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (hK : 0 < K) (hN : K ≤ Fintype.card ι) {ω : ℝ} (hω : 0 < ω) (S : SignalStructure X)
    (val : ∀ i, X i → BidVec K) (hval : ∀ i, Measurable (val i))
    (hle : ∀ i t k, (val i t).1 k ≤ ω) :
    ∃ α : ∀ i, X i → BidVec K, ((uniformPrice ι K).privateGame S val).IsExPost α ∧
      ∀ x, clearingPrice (fun j => (playAt α x j).1) = 0 := by
  classical
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := K)
    (by rwa [Finset.card_univ])
  have hprice := cornerBids_price hK hω hJ
  have hge := cornerBids_payoff hK hω hJ
  have hdev := cornerBids_deviation hK hω hJ
  set b₀ := cornerBids (K := K) hω J with hb₀
  refine ⟨fun i _ => b₀ i, noRegret_isExPost (C := fun i t => (val i t).1 ⟨0, hK⟩)
    (fun i x a => ?_) (fun i => ?_) (fun i x => ?_) fun i x => ?_, fun _ => hprice⟩
  · change (uniformPrice ι K).payoff (bidsWith b₀ i a) i (totalValue (val i (x i)).1) ≤
      (uniformPrice ι K).payoff (fun j => (b₀ j).1) i (totalValue (val i (x i)).1)
    exact (hdev i _ a fun k => hle i _ k).trans (hge i _)
  · have h1 : ∀ n, Measurable fun x : ∀ i, X i => totalValue (val i (x i)).1 n := fun n =>
      (measurable_totalValue n).comp
        (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
    have h2 : Measurable fun _ : ∀ i, X i => fun j => (b₀ j).1 := measurable_const
    have h3 := uniformPrice_isMeasurable.payoff i h2 h1
    exact h3
  · refine le_trans ?_ (hge i (val i (x i)))
    split_ifs
    exacts [(val i (x i)).2.2 _, le_rfl]
  · have h1 := hdev i (val i (x i)) (b₀ i) fun k => hle i _ k
    have h2 : bidsWith b₀ i (b₀ i) = fun j => (b₀ j).1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; exact bidsWith_self _ _ _
      · exact bidsWith_of_ne _ hj _
    rw [h2] at h1
    refine h1.trans ?_
    split_ifs
    exacts [le_rfl, (val i (x i)).2.2 _]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The uniform-price auction with single-unit demand

Krishna, *Auction Theory*, §13.4.2 (p. 196) and Problem 13.2 (p. 201).

* `single_payoff_le`, `single_payoff_truthful`: a bidder who has use for one unit gets at most
  `max {x_1 - c_K, 0}`, where `c_K` is the `K`-th highest competing bid, and truthful bidding gives
  him this payoff: "there is no possibility that a winning bidder will influence the price paid".
* `claim_13_single_dominant`: truthful bidding is a dominant strategy equilibrium of the
  uniform-price auction; `claim_13_single_efficient`: it is efficient.
* `problem_13_2`: the same with an uncertain number of units.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### Payoffs with single-unit demand -/

/-- A bidder who wins at least `k` units pays for each of them at least the competing bid that he
defeats for his `k`-th unit. -/
theorem IsWinning.competing_le_price {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {l : Fin K} (hl : (l : ℕ) < units S i) :
    competing b i (Fin.rev l) ≤ clearingPrice b := by
  have hn := units_le S i
  have hn1 : units S i - 1 < K := by omega
  have h1 := claim_12_price_a hb hS (i := i)
    (k := ⟨units S i - 1, hn1⟩) (by change _ = units S i - 1 + 1; omega)
  have h2 : competing b i (Fin.rev l) ≤ competing b i (Fin.rev ⟨units S i - 1, hn1⟩) :=
    competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 (by change _ ≤ units S i - 1; omega)))
  refine h2.trans ?_
  rcases hn.eq_or_lt with h3 | h3
  · exact (h1.2 (by change units S i - 1 + 1 = K; omega)).ge
  · rw [h1.1 ⟨units S i, h3⟩ (by change units S i = units S i - 1 + 1; omega)]
    exact le_max_right _ _

/-- With single-unit demand, winning at least one unit at the price `p ≥ 0` for each is worth at
most `x_1 - p`. -/
theorem single_sum_le {x : Fin K → ℝ} {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x k = 0) {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) :
    totalValue (fun k => x k - p) n ≤ x f - p := by
  refine (Finset.sum_le_sum (g := fun k : Fin K => if k = f then x f - p else 0)
    fun k _ => ?_).trans_eq (by simp)
  by_cases h : k = f
  · subst h
    have h1 : (k : ℕ) < n := by omega
    simp only [h1, ↓reduceIte, le_refl]
  · have h1 : (k : ℕ) ≠ 0 := fun h' => h (Fin.ext (h'.trans hf.symm))
    simp only [h, ↓reduceIte, hx k h1]
    split_ifs
    · linarith
    · exact le_rfl

/-- **p. 196** (Krishna): with single-unit demand no bid vector gives more than
`max {x_1 - c_K, 0}`, where `c_K` is the `K`-th highest competing bid. -/
theorem single_payoff_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    (i : ι) {x : Fin K → ℝ} {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x k = 0) :
    (uniformPrice ι K).payoff b i (totalValue x) ≤ max (x f - competing b i (Fin.rev f)) 0 := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rcases Nat.eq_zero_or_pos (units S i) with h | h
  · rw [h, totalValue_zero]
    exact le_max_right _ _
  · refine (single_sum_le hf hx (clearingPrice_nonneg (Fin.pos f) h0) h).trans
      (le_max_of_le_left ?_)
    exact sub_le_sub_left (hS.competing_le_price hb (by omega)) _

/-- **p. 196** (Krishna): with single-unit demand, truthful bidding gives `max {x_1 - c_K, 0}`: the
price paid by a winner is a competing bid. -/
theorem single_payoff_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) (i : ι) {f : Fin K} (hf : (f : ℕ) = 0)
    (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → b i k = 0) :
    (uniformPrice ι K).payoff b i (totalValue (b i)) =
      max (b i f - competing b i (Fin.rev f)) 0 := by
  refine le_antisymm (single_payoff_le hb h0 i hf hx)
    (max_le ?_ (uniformPrice_payoff_nonneg hb fun k => le_rfl))
  rcases le_or_gt (b i f) (competing b i (Fin.rev f)) with h | h
  · exact (sub_nonpos.2 h).trans (uniformPrice_payoff_nonneg hb fun k => le_rfl)
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  have hc0 := competing_nonneg h0 i (Fin.rev f)
  have h1 : (f : ℕ) < units S i := not_le.1 fun h' => absurd (hS.le_competing hb h') (not_le.2 h)
  have hp : clearingPrice b ≤ competing b i (Fin.rev f) := by
    rcases Nat.lt_or_ge 1 (units S i) with h2 | h2
    · have h3 : 1 < K := h2.trans_le (units_le S i)
      have h4 := hS.clearingPrice_le hb (i := i) (k := ⟨1, h3⟩) h2
      rw [hx _ one_ne_zero] at h4
      exact h4.trans hc0
    · have h3 := claim_12_price_a hb hS (i := i) (k := f) (by omega)
      rcases Nat.lt_or_ge 1 K with h4 | h4
      · rw [h3.1 ⟨1, h4⟩ (by change 1 = (f : ℕ) + 1; omega), hx _ one_ne_zero, max_eq_right hc0]
      · exact (h3.2 (by have := f.2; omega)).le
  have h2 : ∀ k : Fin K, 0 ≤ if (k : ℕ) < units S i then b i k - clearingPrice b else 0 :=
    fun k => by
      split_ifs with hk
      · exact sub_nonneg.2 (hS.clearingPrice_le hb hk)
      · exact le_rfl
  have h3 := Finset.single_le_sum (fun k _ => h2 k) (Finset.mem_univ f)
  simp only [h1, ↓reduceIte] at h3
  exact le_trans (by linarith) h3

/-- With single-unit demand, truthful bidding weakly dominates every other bid vector. -/
theorem single_bidDominates (i : ι) (x a : BidVec K) (hx : ∀ k : Fin K, (k : ℕ) ≠ 0 → x.1 k = 0)
    (ha : a ≠ x) : BidDominates (uniformPrice ι K) i x.1 x a := by
  have hle : ∀ c : ι → BidVec K, (uniformPrice ι K).payoff (bidsWith c i a) i (totalValue x.1) ≤
      (uniformPrice ι K).payoff (bidsWith c i x) i (totalValue x.1) := fun c => by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact absurd (Subtype.ext (funext fun k => absurd k.2 (by omega))) ha
    have h1 := single_payoff_le (bidsWith_antitone c i a) (bidsWith_nonneg c i a) i
      (f := ⟨0, hK⟩) rfl hx
    have h2 := single_payoff_truthful (bidsWith_antitone c i x) (bidsWith_nonneg c i x) i
      (f := ⟨0, hK⟩) rfl (by rw [bidsWith_self]; exact hx)
    rw [bidsWith_self] at h2
    rw [h2]
    refine h1.trans_eq ?_
    rw [competing_congr fun j hj => (bidsWith_of_ne c hj a).trans (bidsWith_of_ne c hj x).symm]
  refine ⟨hle, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact absurd (Subtype.ext (funext fun k => absurd k.2 (by omega))) ha
    · exact hK
  set f : Fin K := ⟨0, hK⟩ with hf
  have hfl : ∀ l, f ≤ l := fun l => Fin.mk_le_of_le_val (Nat.zero_le _)
  rcases lt_trichotomy (a.1 f) (x.1 f) with h | h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_between h
    have hq := (a.2.2 f).trans hq1.le
    refine ⟨oneRival j q hq, ?_⟩
    rw [oneRival_payoff hj hq _ fun k => ((a.2.1 (hfl k)).trans_lt hq1).ne,
      oneRival_payoff hj hq _ fun k => ?_, Finset.sum_eq_zero fun k _ =>
        ite_eq_right (not_lt.2 ((a.2.1 (hfl k)).trans hq1.le))]
    · refine Finset.sum_pos' (fun k _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
      · split_ifs with h'
        exacts [(sub_pos.2 h').le, le_rfl]
      · simp only [hq2, ↓reduceIte, sub_pos]
    · by_cases hk : (k : ℕ) = 0
      · rw [show k = f from Fin.ext hk]; exact hq2.ne'
      · rw [hx k hk]; exact ((a.2.2 f).trans_lt hq1).ne
  · -- the first bids agree, so the second bid is positive
    obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ x.1 k := by
      by_contra h'
      push Not at h'
      exact ha (Subtype.ext (funext h'))
    have hk0 : (k : ℕ) ≠ 0 := fun h' => hk (by rw [show k = f from Fin.ext h']; exact h)
    have hK1 : 1 < K := by have := k.2; omega
    have h1 : 0 < a.1 ⟨1, hK1⟩ := by
      rw [hx k hk0] at hk
      exact ((a.2.2 k).lt_of_ne hk.symm).trans_le (a.2.1 (Fin.le_def.2 (by
        change 1 ≤ (k : ℕ); omega)))
    have hlt : ∀ l : Fin K, l < ⟨1, hK1⟩ → l = f := fun l hl => Fin.ext (by
      have : (l : ℕ) < 1 := hl
      change (l : ℕ) = 0; omega)
    have h2 : 0 < x.1 f := h ▸ h1.trans_le (a.2.1 (hfl _))
    have hM : 0 ≤ a.1 ⟨1, hK1⟩ + 1 := by linarith
    refine ⟨fun l => if l = j then stepBid K (K - ((⟨1, hK1⟩ : Fin K) : ℕ)) _ hM else
      flatBid K 0 le_rfl, ?_⟩
    rw [stepRival_payoff hj hM _ one_ne_zero (fun l hl => by rw [hlt l hl, h]; exact h2)
      (lt_add_one _), stepRival_payoff hj hM _ one_ne_zero (fun l hl => by rw [hlt l hl]; exact h2)
        (by rw [hx _ one_ne_zero]; linarith)]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
    · split_ifs
      · rw [hx ⟨1, hK1⟩ one_ne_zero]; linarith
      · exact le_rfl
    · have h3 : f < ⟨1, hK1⟩ := Fin.mk_lt_mk.2 zero_lt_one
      simp only [h3, ↓reduceIte]
      rw [hx ⟨1, hK1⟩ one_ne_zero]; linarith
  · obtain ⟨q, hq1, hq2, hne⟩ : ∃ q, x.1 f < q ∧ q < a.1 f ∧ ∀ k, a.1 k ≠ q := by
      obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite h).exists_notMem_finset (Finset.univ.image a.1)
      exact ⟨q, hq.1, hq.2, fun k hk => hn (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩
    have hq := (x.2.2 f).trans hq1.le
    refine ⟨oneRival j q hq, lt_of_lt_of_le ?_ (uniformPrice_payoff_nonneg
      (bidsWith_antitone _ _ _) fun k => by rw [bidsWith_self])⟩
    rw [oneRival_payoff hj hq _ hne]
    refine Finset.sum_neg' (fun k _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
    · split_ifs
      · linarith [x.2.1 (hfl k)]
      · exact le_rfl
    · simp only [hq2, ↓reduceIte, sub_neg]
      exact hq1

/-! ### Equilibrium and efficiency -/

/-- **p. 196** (Krishna), §13.4.2: if all bidders have single-unit demand, truthful bidding (that is
`b_1 = x_1` and `b_k = 0` for `k > 1`) is an equilibrium in dominant strategies of the uniform-price
auction, for any numbers of units and bidders and any joint distribution of the values. -/
theorem claim_13_single_dominant {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (val : ∀ i, X i → BidVec K)
    (hx : ∀ i t, ∀ k : Fin K, (k : ℕ) ≠ 0 → (val i t).1 k = 0) :
    ((uniformPrice ι K).privateGame S val).IsDominantEq val := by
  classical
  intro i α hα
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  have hw : ∀ (t : X i) (a : BidVec K) (c : ι → BidVec K),
      (uniformPrice ι K).payoff (bidsWith c i a) i (totalValue (val i t).1) ≤
        (uniformPrice ι K).payoff (bidsWith c i (val i t)) i (totalValue (val i t).1) :=
    fun t a c => by
      by_cases ha : a = val i t
      · rw [ha]
      · exact (single_bidDominates i _ a (hx i t) ha).1 c
  refine ⟨fun x a => hw (x i) _ a, ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hα
  obtain ⟨c, hc⟩ := (single_bidDominates i (val i t) (α t) (hx i t) ht).2
  refine ⟨Function.update x₀ i t, c, ?_⟩
  change (uniformPrice ι K).payoff (bidsWith c i (α (Function.update _ i t i))) i
    (totalValue (val i (Function.update _ i t i)).1) < (uniformPrice ι K).payoff
      (bidsWith c i (val i (Function.update _ i t i))) i (totalValue (val i _).1)
  rw [Function.update_self]
  exact hc

omit [Nontrivial ι] in
/-- **p. 196** (Krishna), §13.4.2: "with single-unit demand the uniform-price auction is
efficient". (If all bidders bid truthfully, every standard auction is efficient.) -/
theorem claim_13_single_efficient {X : ι → Type*} (val : ∀ i, X i → BidVec K) (x : ∀ i, X i)
    {S : Finset (ι × Fin K)} (hS : IsWinning (fun j => (val j (x j)).1) S) :
    IsEfficientAlloc (fun j => (val j (x j)).1) (units S) :=
  hS.isEfficientAlloc (fun j => (val j (x j)).2.1) fun j => (val j (x j)).2.2

/-! ### Uncertain supply -/

/-- The bid vector of a bidder who bids `b` for one unit when `K` units are for sale. -/
noncomputable def oneUnitBid (K : ℕ) (b : {b : ℝ // 0 ≤ b}) : BidVec K := stepBid K 1 b.1 b.2

theorem oneUnitBid_first {f : Fin K} (hf : (f : ℕ) = 0) (b : {b : ℝ // 0 ≤ b}) :
    (oneUnitBid K b).1 f = b.1 := ite_eq_left (by omega)

theorem oneUnitBid_zero (b : {b : ℝ // 0 ≤ b}) (k : Fin K) (hk : (k : ℕ) ≠ 0) :
    (oneUnitBid K b).1 k = 0 := ite_eq_right (by omega)

/-- **Problem 13.2** (Krishna, p. 201), the model: every bidder has use for one unit and submits one
bid. The number of units is `m + 1` with the probability `p m`, for `m < K`; so it is between `1`
and `K`. The auction is a uniform-price auction for the units that turn out to be available. -/
noncomputable def uncertainSupply (p : Fin K → ℝ) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) :
    IncompleteGame (fun _ : ι => {b : ℝ // 0 ≤ b}) X where
  signals := S
  payoff i b x := ∑ m : Fin K, p m * (uniformPrice ι (m + 1)).payoff
    (fun j => (oneUnitBid (m + 1) (b j)).1) i (totalValue (oneUnitBid (m + 1) (v i (x i))).1)

omit [Nontrivial ι] in
theorem uncertainSupply_payoff (p : Fin K → ℝ) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) (i : ι) (b : ι → {b : ℝ // 0 ≤ b})
    (x : ∀ i, X i) : (uncertainSupply p S v).payoff i b x =
      ∑ m : Fin K, p m * (uniformPrice ι (m + 1)).payoff
        (fun j => (oneUnitBid (m + 1) (b j)).1) i (totalValue (oneUnitBid (m + 1) (v i (x i))).1) :=
  rfl

omit [Nontrivial ι] [Fintype ι] in
theorem oneUnitBid_update (a : ι → {b : ℝ // 0 ≤ b}) (i : ι) (b : {b : ℝ // 0 ≤ b}) :
    (fun j => (oneUnitBid K (Function.update a i b j)).1) =
      bidsWith (fun j => oneUnitBid K (a j)) i (oneUnitBid K b) := funext fun j => by
  by_cases hj : j = i
  · subst hj; rw [bidsWith_self, Function.update_self]
  · rw [bidsWith_of_ne _ hj, Function.update_of_ne hj]

/-- **Problem 13.2** (Krishna, p. 201), for a given number of units: whatever the number of units
turns out to be, no bid gives more than the bid `v`. -/
theorem problem_13_2_supply (a : ι → {b : ℝ // 0 ≤ b}) (i : ι) (b v : {b : ℝ // 0 ≤ b}) :
    (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update a i b j)).1) i
        (totalValue (oneUnitBid K v).1) ≤
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update a i v j)).1) i
        (totalValue (oneUnitBid K v).1) := by
  rw [oneUnitBid_update, oneUnitBid_update]
  by_cases h : oneUnitBid K b = oneUnitBid K v
  · rw [h]
  · exact (single_bidDominates i _ _ (oneUnitBid_zero v) h).1 _

/-- If there are more bidders than units and all rivals bid `q` for one unit, a bid on the wrong
side of `q` is worse than the bid `v`. -/
theorem problem_13_2_strict (hK : 0 < K) (hN : K < Fintype.card ι) (i : ι)
    {b v : {b : ℝ // 0 ≤ b}} (hbv : b ≠ v) : ∃ q : {b : ℝ // 0 ≤ b},
      (min b.1 v.1 < q.1 ∧ q.1 < max b.1 v.1) ∧ ∀ q : {b : ℝ // 0 ≤ b},
        min b.1 v.1 < q.1 → q.1 < max b.1 v.1 →
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update (fun _ => q) i b j)).1) i
        (totalValue (oneUnitBid K v).1) <
      (uniformPrice ι K).payoff (fun j => (oneUnitBid K (Function.update (fun _ => q) i v j)).1) i
        (totalValue (oneUnitBid K v).1) := by
  have hne : b.1 ≠ v.1 := fun h => hbv (Subtype.ext h)
  obtain ⟨q, hq1, hq2⟩ := exists_between (min_lt_max.2 hne)
  have hpos : ∀ q : ℝ, min b.1 v.1 < q → 0 < q := fun q h => (le_min b.2 v.2).trans_lt h
  refine ⟨⟨q, (hpos q hq1).le⟩, ⟨hq1, hq2⟩, fun q hq1 hq2 => ?_⟩
  rw [oneUnitBid_update, oneUnitBid_update]
  set f : Fin K := ⟨0, hK⟩ with hf
  have hq := hpos q.1 hq1
  have hcomp : ∀ a : BidVec K,
      competing (bidsWith (fun _ => oneUnitBid K q) i a) i (Fin.rev f) = q.1 := fun a => by
    have hcard := le_card_rivalBids (K := K) i
    have hr : ((Fin.rev f : Fin K) : ℕ) + 1 ≤ K := (Fin.rev f).2
    refine le_antisymm ?_ ?_
    · refine (orderStat_le_iff (by omega) (hr.trans hcard) _ _).2 (Nat.lt_succ_of_le ?_)
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => not_lt.2 ?_)]
      · exact Nat.zero_le _
      · rw [bidsWith_of_ne _ c.1.2]
        change (if (c.2 : ℕ) < 1 then q.1 else 0) ≤ q.1
        split_ifs
        exacts [le_rfl, hq.le]
    · have h1 := cornerBids_competing hK hq (J := (Finset.univ : Finset ι)) i a f (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        change K - 0 ≤ _
        omega)
      have h2 : cornerBids hq (Finset.univ : Finset ι) = fun _ => oneUnitBid K q := funext fun j =>
        ite_eq_left (Finset.mem_univ j)
      rwa [h2] at h1
  have ht := single_payoff_truthful
    (bidsWith_antitone (fun _ : ι => oneUnitBid K q) i (oneUnitBid K v)) (bidsWith_nonneg _ _ _) i
      (f := f) rfl (by rw [bidsWith_self]; exact oneUnitBid_zero v)
  rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at ht
  rw [ht]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le] at hq1
    rw [max_eq_right h.le] at hq2
    refine lt_of_le_of_lt (b := 0) ?_ (lt_max_of_lt_left (sub_pos.2 hq2))
    rw [uniformPrice_payoff_eq]
    refine tieAverage_le fun S hS => ?_
    have h1 : units S i = 0 := by
      by_contra h'
      have h2 := hS.competing_le (bidsWith_antitone _ _ _) (i := i) (k := f)
        (Nat.pos_of_ne_zero h')
      rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at h2
      exact absurd h2 (not_le.2 hq1)
    rw [h1, totalValue_zero]
  · rw [min_eq_right h.le] at hq1
    rw [max_eq_left h.le] at hq2
    refine lt_of_lt_of_le (b := 0) ?_ (le_max_right _ _)
    rw [uniformPrice_payoff_eq]
    refine lt_of_le_of_lt (tieAverage_le (a := v.1 - q.1) fun S hS => ?_) (sub_neg.2 hq1)
    have h1 : 0 < units S i := by
      by_contra h'
      have h2 := hS.le_competing (bidsWith_antitone _ _ _) (i := i) (k := f) (by omega)
      rw [hcomp, bidsWith_self, oneUnitBid_first rfl] at h2
      exact absurd h2 (not_le.2 hq2)
    have h2 := single_sum_le (f := f) rfl (oneUnitBid_zero v)
      (clearingPrice_nonneg hK (bidsWith_nonneg (fun _ : ι => oneUnitBid K q) i
        (oneUnitBid K b))) h1
    rw [oneUnitBid_first rfl] at h2
    have h3 := hS.competing_le_price (bidsWith_antitone _ _ _) (i := i) (l := f) h1
    rw [hcomp] at h3
    linarith

/-- **Problem 13.2** (Krishna, p. 201): if every bidder has use for one unit and the number of units
is uncertain, between `1` and `K < N`, bidding one's value is a weakly dominant strategy, with a
strict gain against every other strategy for some bids of the others. The number of units has any
distribution that does not depend on the values. -/
theorem problem_13_2 (hN : K < Fintype.card ι) {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (hp1 : ∑ m, p m = 1) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (v : ∀ i, X i → {b : ℝ // 0 ≤ b}) :
    (uncertainSupply p S v).IsDominantEq v := by
  classical
  intro i α hα
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  have hsum : ∀ (x : ∀ i, X i) (a : ι → {b : ℝ // 0 ≤ b}) (b : {b : ℝ // 0 ≤ b}),
      (uncertainSupply p S v).payoff i (Function.update a i b) x ≤
        (uncertainSupply p S v).payoff i (Function.update a i (v i (x i))) x := fun x a b => by
    rw [uncertainSupply_payoff, uncertainSupply_payoff]
    refine Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_left (problem_13_2_supply (K := (m : ℕ) + 1) a i b (v i (x i)))
      (hp m)
  refine ⟨fun x a => hsum x a _, ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hα
  obtain ⟨m, hm⟩ : ∃ m, 0 < p m := by
    by_contra h
    push Not at h
    have : ∑ m, p m ≤ 0 := Finset.sum_nonpos fun m _ => h m
    linarith
  obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := problem_13_2_strict (K := K) (Fin.pos m) hN i ht
  refine ⟨Function.update x₀ i t, fun _ => q, ?_⟩
  rw [uncertainSupply_payoff, uncertainSupply_payoff]
  refine Finset.sum_lt_sum (fun (m : Fin K) _ =>
    mul_le_mul_of_nonneg_left (problem_13_2_supply (K := (m : ℕ) + 1) _ i _ _) (hp m))
      ⟨m, Finset.mem_univ _, ?_⟩
  have hm2 := m.2
  obtain ⟨-, -, h⟩ := problem_13_2_strict (K := (m : ℕ) + 1) (Nat.succ_pos _) (by omega) i ht
  refine mul_lt_mul_of_pos_left ?_ hm
  rw [Function.update_self]
  exact h q hq1 hq2

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two problems on the uniform-price auction

Krishna, *Auction Theory*, Problems 13.1 and 13.3 (p. 201).

* `problem_13_1`: with three units, two bidders, `F_1(x_1) = x_1²` and `F_2(x_2) = (2 - x_2) x_2`,
  bidding `(x_1, (x_2)², 0)` is a symmetric equilibrium in undominated strategies.
  `problem_13_1_instance`: such distributions exist.
* `problem_13_3_degenerate`: if the marginal distributions of `X_1 ≥ X_2` are the same, then
  `X_1 = X_2` almost surely; so the value vector has no density (`problem_13_3_no_density`).
* `problem_13_3`: if both marginal distributions are uniform, then for every weakly increasing
  function `γ` with `0 ≤ γ(z) ≤ z` no type with `x_1 = x_2` can gain by a deviation from
  `(x_1, γ(x_1))`. `problem_13_3_everywhere`: bidding `(x_1, γ(x_2))` is an equilibrium for all
  types, and in undominated strategies. `problem_13_3_truthful`: for `γ(z) = z` there is no demand
  reduction, so that Proposition 13.4 needs the assumption that the values have full support.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Tools -/

/-- The bid for the first unit: bidding the value is optimal against every distribution of the
competing bids. -/
theorem unitValue_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h0 : ∀ w, 0 ≤ c w)
    (h0' : ∀ w, 0 ≤ c' w) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    unitValue P c c' 0 x b ≤ ∫ w, unitSurplus 0 x x (c w) (c' w) ∂P := by
  have h1 := unitValue_eq (P := P) hc hc' h0 h0' 0 x hb
  have h2 := unitValue_eq (P := P) hc hc' h0 h0' 0 x hx
  rw [← h1.2.2, ← integral_add h1.1 h1.2.1]
  refine integral_mono (h1.1.add h1.2.1) h2.1 fun w => ?_
  simp only [unitSurplus, unitTie, Nat.cast_zero, zero_mul, add_zero, zero_add,
    one_mul, sub_zero]
  have h3 : (0 : ℝ) ≤ if c w < x then x - c w else 0 := by split_ifs <;> linarith
  rcases lt_trichotomy (c w) b with h | h | h
  · have h' : c w ≠ b := h.ne
    simp only [h, h', ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · simp only [h, lt_irrefl, ↓reduceIte, zero_add]
    rw [← h]
    split_ifs with h4
    · exact max_le le_rfl (by linarith)
    · exact max_le (by linarith) le_rfl
  · have h' : c w ≠ b := h.ne'
    simp only [not_lt.2 h.le, h', ↓reduceIte, add_zero]
    exact h3

/-- If the bid to be defeated is almost surely different from `b`, the contribution of the unit is
the integral of `unitSurplus`. -/
theorem unitValue_eq_of_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c')
    (h0 : ∀ w, 0 ≤ c w) (h0' : ∀ w, 0 ≤ c' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : P.real {w | c w = b} = 0) :
    unitValue P c c' m x b = ∫ w, unitSurplus m x b (c w) (c' w) ∂P := by
  have h1 := integral_unitSurplus (P := P) hc hc' (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall h0') m x hb
  rw [h1.2, unitValue, h]
  ring

/-- A continuous distribution function on `[0, 1]` has no atoms. -/
theorem cdf_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, P.real {w | Y w ≤ y} = G y) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    P.real {w | Y w = b} = 0 ∧ P.real {w | Y w < b} = G b := by
  have h1 : P.real {w | Y w = b} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    rcases hb.1.eq_or_lt with h0 | h0
    · rw [← hG0, ← h 0 ⟨le_rfl, zero_le_one⟩]
      exact measureReal_mono fun w hw => (show Y w = b from hw).trans h0.symm |>.le
    · have h2 : ∀ a ∈ Set.Ioo 0 b, P.real {w | Y w = b} ≤ G b - G a := fun a ha => by
        have h3 : P.real {w | Y w = b} ≤ P.real ({w | Y w ≤ b} \ {w | Y w ≤ a}) :=
          measureReal_mono fun w hw => ⟨(show Y w = b from hw).le, fun h' =>
            absurd ((show Y w = b from hw).symm.le.trans h') (not_le.2 ha.2)⟩
        have h4 : {w | Y w ≤ a} ⊆ {w | Y w ≤ b} := fun w (hw : Y w ≤ a) => hw.trans ha.2.le
        rwa [measureReal_sdiff h4 (measurableSet_le hY measurable_const), h b hb,
            h a ⟨ha.1.le, ha.2.le.trans hb.2⟩] at h3
      have h4 : Filter.Tendsto (fun a => G b - G a) (nhdsWithin b (Set.Iio b)) (nhds 0) := by
        have : Filter.Tendsto (fun a => G b - G a) (nhdsWithin b (Set.Iio b)) (nhds (G b - G b)) :=
          tendsto_const_nhds.sub ((hG.tendsto b).mono_left nhdsWithin_le_nhds)
        rwa [sub_self] at this
      exact ge_of_tendsto h4 (Filter.eventually_of_mem (Ioo_mem_nhdsLT h0) h2)
  refine ⟨h1, ?_⟩
  have h2 : {w | Y w < b} = {w | Y w ≤ b} \ {w | Y w = b} := by
    ext w
    exact lt_iff_le_and_ne (a := Y w) (b := b)
  have h3 : {w | Y w = b} ⊆ {w | Y w ≤ b} := fun w (hw : Y w = b) => hw.le
  have h4 : MeasurableSet {w | Y w = b} := hY (measurableSet_singleton b)
  rw [h2, measureReal_sdiff h3 h4, h1, h b hb, sub_zero]

/-! ### Problem 13.1 -/

/-- The strategy `β(x_1, x_2, x_3) = (x_1, (x_2)², 0)` of Problem 13.1. -/
noncomputable def squareSecond (t : valueSet 1 3) : BidVec 3 :=
  ⟨![t.1 0, t.1 1 ^ 2, 0], by
    have h0 := t.2.2 0
    have h1 := t.2.2 1
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    refine ⟨?_, ?_⟩
    · refine Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · change t.1 1 ^ 2 ≤ t.1 0
        nlinarith [h1.1, h1.2]
      · change 0 ≤ t.1 1 ^ 2
        positivity
    · refine Fin.forall_fin_succ.2 ⟨h0.1, Fin.forall_fin_two.2 ⟨?_, le_rfl⟩⟩
      change 0 ≤ t.1 1 ^ 2
      positivity⟩

theorem measurable_squareSecond : Measurable squareSecond := by
  have h0 : Measurable fun t : valueSet 1 3 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have h1 : Measurable fun t : valueSet 1 3 => t.1 1 ^ 2 :=
    ((measurable_pi_apply 1).comp measurable_subtype_coe).pow_const 2
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [h0, h1, measurable_const]

/-- The integral of `2 √z - z`, the distribution function of `(X_2)²` in Problem 13.1. -/
theorem integral_sqrt_cdf {b : ℝ} (hb : 0 ≤ b) :
    ∫ z in (0 : ℝ)..b, (2 * √z - z) = 4 / 3 * √b ^ 3 - √b ^ 4 / 2 := by
  have h1 : ∫ z in (0 : ℝ)..b, √z = 2 / 3 * √b ^ 3 := by
    simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), ← Real.rpow_natCast, ← Real.rpow_mul hb]
    norm_num
    ring
  have h2 : ∫ z in (0 : ℝ)..b, z = √b ^ 4 / 2 := by
    rw [integral_id, show √b ^ 4 = (√b ^ 2) ^ 2 by ring, Real.sq_sqrt hb]
    ring
  have h3 : IntervalIntegrable (fun z => 2 * √z) volume 0 b :=
    (Real.continuous_sqrt.const_mul 2).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun z : ℝ => z) volume 0 b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h3 h4, intervalIntegral.integral_const_mul, h1, h2]
  ring

/-- **Problem 13.1** (Krishna, p. 201): three units are sold to two bidders in a uniform-price
auction. The value vectors are independent draws from a distribution `μ` on `X` (with `ω = 1`) with
the marginal distributions `F_1(x_1) = (x_1)²` and `F_2(x_2) = (2 - x_2) x_2`; `F_3` is arbitrary.
Then the strategy `β(x_1, x_2, x_3) = (x_1, (x_2)², 0)` is a symmetric equilibrium, and it is
undominated. -/
theorem problem_13_1 (μ : Measure (valueSet 1 3)) (hμ : IsProbabilityMeasure μ)
    (h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 0 ≤ y} = y ^ 2)
    (h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ≤ y} = (2 - y) * y) :
    ((uniformPrice (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => squareSecond := by
  have hne : Nonempty (valueSet 1 3) := nonempty_of_isProbabilityMeasure μ
  have hle : ∀ t k, (squareSecond t).1 k ≤ (valueBid t).1 k := fun t =>
    Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2 ⟨by
      change t.1 1 ^ 2 ≤ t.1 1
      nlinarith [(t.2.2 1).1, (t.2.2 1).2], (t.2.2 2).1⟩⟩
  have h1le : ∀ t k, (squareSecond t).1 k ≤ 1 := fun t k => (hle t k).trans (t.2.2 k).2
  have hmp := fun l => measurable_prevRival measurable_squareSecond l
  have hmr : ∀ l : Fin 3, Measurable fun y => (squareSecond y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_squareSecond)
  have hp1 : ∀ l y, prevRival squareSecond l y ≤ 1 := fun l y => by
    unfold prevRival
    split_ifs
    exacts [zero_le_one, h1le y _]
  -- the distribution of the rival's second bid
  have hS : ∀ b ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ^ 2 ≤ b} = 2 * √b - b := fun b hb => by
    have h3 : {t : valueSet 1 3 | t.1 1 ^ 2 ≤ b} = {t | t.1 1 ≤ √b} := by
      ext t
      exact (Real.le_sqrt (t.2.2 1).1 hb.1).symm
    rw [h3, h2 _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hb.2⟩]
    nlinarith [Real.sq_sqrt hb.1]
  have hSint : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {t | t.1 1 ^ 2 ≤ z} =
      4 / 3 * √b ^ 3 - √b ^ 4 / 2 := fun b hb => by
    rw [← integral_sqrt_cdf hb.1]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hb.1] at hz
    exact hS z ⟨hz.1, hz.2.trans hb.2⟩
  have hF : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {t | t.1 0 ≤ z} = b ^ 3 / 3 :=
    fun b hb => by
      rw [integral_cdf_eq h1 (P := fun y => y ^ 3 / 3) (fun y =>
        ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by norm_num)) (by fun_prop) hb]
      norm_num
  have e0 : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {_t | (0 : ℝ) ≤ z} = b :=
    fun b hb => by
      rw [integral_cdf_eq (p := fun _ => 1) (P := fun y => y) (fun y hy => ?_)
        (fun y => hasDerivAt_id y) continuous_const hb, sub_zero]
      simp [hy.1]
  have hm0 : Measurable fun t : valueSet 1 3 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hm1 : Measurable fun t : valueSet 1 3 => t.1 1 ^ 2 :=
    ((measurable_pi_apply 1).comp measurable_subtype_coe).pow_const 2
  have hA0 := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm0 (G := fun y => y ^ 2) (by fun_prop) (by norm_num) h1 hb
  have hA1 := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm1 (G := fun y => 2 * √y - y) (by fun_prop) (by norm_num) hS hb
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn μ
    measurable_valueBid measurable_squareSecond h1le Set.univ (fun t _ => hle t)
      fun t _ l b hb => ?_),
      fun i => ?_⟩
  · -- the contribution of the second unit
    have hV1 : ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue μ (fun y => (squareSecond y).1 (Fin.rev 1))
        (prevRival squareSecond 1) ((1 : Fin 3) : ℕ) (t.1 1) b =
          2 * t.1 1 * √b - (1 + t.1 1) * √b ^ 2 + 2 / 3 * √b ^ 3 := fun b hb => by
      change μ.real {y | y.1 1 ^ 2 < b} * (t.1 1 - b) +
        μ.real {y | y.1 1 ^ 2 = b} * max (t.1 1 - b) 0 +
          (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 1 ^ 2 ≤ z}) -
            ((1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, μ.real {_y | (0 : ℝ) ≤ z}) = _
      rw [(hA1 hb).1, (hA1 hb).2, hSint b hb, e0 b hb]
      have h3 := Real.sq_sqrt hb.1
      set s := √b
      rw [← h3]
      push_cast
      ring
    have key : ∀ l : Fin 3, unitValue μ
        (fun y => (squareSecond y).1 (Fin.rev l)) (prevRival squareSecond l) l
          ((valueBid t).1 l) b ≤
        unitValue μ (fun y => (squareSecond y).1 (Fin.rev l)) (prevRival squareSecond l) l
          ((valueBid t).1 l) (min b 1) := fun l => by
      rcases le_or_gt b 1 with h' | h'
      · rw [min_eq_left h']
      · rw [min_eq_right h'.le]
        exact unitValue_le_one (hmr l) (hmp l) (fun y => h1le y _) (hp1 l) _ (t.2.2 l).2 h'
    have hb' : min b 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hb zero_le_one, min_le_right _ _⟩
    set b' := min b 1
    fin_cases l
    · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (squareSecond y).2.2 _)
        (prevRival_nonneg _ _) (t.2.2 0).1 hb
    · have hx := t.2.2 1
      have hx2 : t.1 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩
      refine (key 1).trans ?_
      have h3 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1) (fun y => (squareSecond y).2.2 _)
        (prevRival_nonneg _ _) ((1 : Fin 3) : ℕ) (t.1 1) hx2.1 (hA1 hx2).1
      refine le_of_le_of_eq ?_ h3
      refine le_of_eq_of_le (hV1 b' hb') (le_of_le_of_eq ?_ (hV1 _ hx2).symm)
      rw [Real.sqrt_sq hx.1]
      have hs0 := Real.sqrt_nonneg b'
      have hs1 := Real.sqrt_le_one.2 hb'.2
      set s := √b'
      set x := t.1 1
      have h4 : 0 ≤ (x - s) ^ 2 * (1 - (x + 2 * s) / 3) :=
        mul_nonneg (sq_nonneg _) (by linarith [hx.2])
      nlinarith
    · have hx := t.2.2 2
      refine (key 2).trans ?_
      have h3 : ∫ y, unitSurplus ((2 : Fin 3) : ℕ) ((valueBid t).1 2) ((squareSecond t).1 2)
          ((squareSecond y).1 (Fin.rev 2)) (prevRival squareSecond 2 y) ∂μ = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        exact unitSurplus_zero ((squareSecond y).2.2 _) (prevRival_nonneg _ _ _)
      refine le_of_le_of_eq ?_ h3.symm
      change μ.real {y | y.1 0 < b'} * (t.1 2 - b') +
        μ.real {y | y.1 0 = b'} * max (t.1 2 - b') 0 +
          (((2 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b', μ.real {y | y.1 0 ≤ z}) -
            ((2 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b', μ.real {y | y.1 1 ^ 2 ≤ z}) ≤ 0
      rw [(hA0 hb').1, (hA0 hb').2, hSint b' hb', hF b' hb']
      have h4 := Real.sq_sqrt hb'.1
      have hs0 := Real.sqrt_nonneg b'
      have hs1 := Real.sqrt_le_one.2 hb'.2
      set s := √b'
      rw [← h4]
      push_cast
      have h5 := mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.2 hs1)
      have h6 := mul_nonneg (pow_nonneg hs0 4) (sub_nonneg.2 hx.2)
      have h7 := pow_nonneg hs0 3
      nlinarith
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact claim_13_undominated_of_le i (valueBid t) (squareSecond t) (fun k hk => by
      obtain rfl : k = 0 := Fin.ext hk
      rfl) (hle t)

/-- The model of Problem 13.1 is not empty: if a bidder has two uses with values that are
independent and uniform on `[0, 1]`, and no use for a third unit, then `F_1` and `F_2` are as in the
problem. -/
theorem problem_13_1_instance : ∃ μ : Measure (valueSet 1 3), IsProbabilityMeasure μ ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 0 ≤ y} = y ^ 2) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ≤ y} = (2 - y) * y := by
  have hpad : Measurable (padUnits 3 : (Fin 2 → ℝ) → Fin 3 → ℝ) := by
    refine measurable_pi_iff.2 fun k => ?_
    unfold padUnits
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  set g : valueSet 1 2 → valueSet 1 3 := fun t =>
    ⟨padUnits 3 t.1, ((claim_13_limited zero_le_one (by norm_num : 2 ≤ 3)).1 t.2).1⟩ with hg
  have hgm : Measurable g := Measurable.subtype_mk (hpad.comp measurable_subtype_coe)
  have hU := (uniformValues_isValueLaw 2).2
  have hcdf : ∀ (k : Fin 3) (l : Fin 2) (y : ℝ), (∀ t, (g t).1 k = t.1 l) →
      ((uniformValues 2).map g).real {t | t.1 k ≤ y} = (uniformValues 2).real {t | t.1 l ≤ y} :=
    fun k l y h => by
      have hm : MeasurableSet {t : valueSet 1 3 | t.1 k ≤ y} := measurableSet_le
        ((measurable_pi_apply k).comp measurable_subtype_coe) measurable_const
      rw [measureReal_def, Measure.map_apply hgm hm, measureReal_def]
      congr 2
      ext t
      change (g t).1 k ≤ y ↔ t.1 l ≤ y
      rw [h t]
  refine ⟨(uniformValues 2).map g, (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 hU,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [hcdf 0 0 y fun t => rfl, example_13_1_cdf hy]
  · rw [hcdf 1 1 y fun t => rfl, uniformValues_cdf 1 hy]
    have : (((1 : Fin 2) : ℕ) + 1) = 2 := rfl
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring

/-! ### Problem 13.3 -/

/-- **Problem 13.3** (Krishna, p. 201): if the marginal values `X_1 ≥ X_2` have the same marginal
distribution, they are equal almost surely. -/
theorem problem_13_3_degenerate {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
    (h : ∀ y, μ.real {t | t.1 0 ≤ y} = μ.real {t | t.1 1 ≤ y}) : ∀ᵐ t ∂μ, t.1 0 = t.1 1 := by
  have h1 : ∀ q : ℚ, ∀ᵐ t ∂μ, ¬ (t.1 1 ≤ (q : ℝ) ∧ (q : ℝ) < t.1 0) := fun q => by
    have hm : MeasurableSet {t : valueSet ω 2 | t.1 0 ≤ (q : ℝ)} := measurableSet_le
      ((measurable_pi_apply 0).comp measurable_subtype_coe) measurable_const
    have hsub : {t : valueSet ω 2 | t.1 0 ≤ (q : ℝ)} ⊆
        {t | t.1 1 ≤ (q : ℝ)} := fun t (ht : t.1 0 ≤ (q : ℝ)) =>
      (t.2.1 (Fin.zero_le (1 : Fin 2))).trans ht
    have h2 := measureReal_sdiff (μ := μ) hsub hm
    rw [h, sub_self, measureReal_eq_zero_iff] at h2
    refine (measure_eq_zero_iff_ae_notMem.1 h2).mono fun t ht hn => ht ⟨hn.1, not_le.2 hn.2⟩
  filter_upwards [ae_all_iff.2 h1] with t ht
  refine le_antisymm (not_lt.1 fun hlt => ?_) (t.2.1 (Fin.zero_le (1 : Fin 2)))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  exact ht q ⟨hq1.le, hq2⟩

/-- **Problem 13.3** (Krishna, p. 201) and the assumption of p. 185 that the value vectors have a
density on `X` are not compatible: no distribution on `X` with equal marginal distributions has a
density. -/
theorem problem_13_3_no_density {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
    (h : ∀ y, μ.real {t | t.1 0 ≤ y} = μ.real {t | t.1 1 ≤ y}) :
    ¬ μ.map (↑) ≪ (volume : Measure (Fin 2 → ℝ)) := by
  intro hac
  let D : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker
    ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 1)
  have hD : ∀ x : Fin 2 → ℝ, x ∈ D ↔ x 0 = x 1 := fun x => by
    simp [D, sub_eq_zero]
  have h1 : volume (D : Set (Fin 2 → ℝ)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h2 : (![1, 0] : Fin 2 → ℝ) ∈ D := htop ▸ Submodule.mem_top
    have h3 := (hD _).1 h2
    norm_num at h3
  have h2 := hac h1
  rw [Measure.map_apply measurable_subtype_coe D.closed_of_finiteDimensional.measurableSet] at h2
  have h3 : ∀ᵐ t ∂μ, False := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, problem_13_3_degenerate h] with t ht ht'
    exact ht ((hD _).2 ht')
  exact (IsProbabilityMeasure.ne_zero μ) (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h3))

/-- The strategy `(x_1, γ(x_k))`, for `k = 1` or `k = 2`. -/
noncomputable def gammaBid (γ : ℝ → ℝ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) (k : Fin 2)
    (t : valueSet 1 2) : BidVec 2 :=
  pairBid (t.1 0) (γ (t.1 k)) (((h _ (t.2.2 k)).2).trans (t.2.1 (Fin.zero_le k)))
    (h _ (t.2.2 k)).1

/-- The common part of the two versions of Problem 13.3: the rival uses the strategy
`(x_1, γ(x_k))`, and `T` is a set of types `x` with `γ(x_k) = γ(x_2)`. -/
theorem gammaBid_isBNEOn {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) (k : Fin 2)
    {T : Set (valueSet 1 2)} (hT : ∀ t ∈ T, γ (t.1 k) = γ (t.1 1)) :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsBNEOn (fun _ => T) fun _ => gammaBid γ h k := by
  have hγm : Measurable fun t : valueSet 1 2 => γ (t.1 k) := by
    have h1 : Monotone (Set.IccExtend (zero_le_one' ℝ) fun z : Set.Icc (0 : ℝ) 1 => γ z) :=
      Monotone.IccExtend (h := zero_le_one' ℝ) fun x y hxy => hγ x.2 y.2 hxy
    have h2 : (fun t : valueSet 1 2 => γ (t.1 k)) = fun t =>
        Set.IccExtend (zero_le_one' ℝ) (fun z : Set.Icc (0 : ℝ) 1 => γ z) (t.1 k) :=
      funext fun t => (Set.IccExtend_of_mem (zero_le_one' ℝ)
        (fun z : Set.Icc (0 : ℝ) 1 => γ z) (t.2.2 k)).symm
    rw [h2]
    exact h1.measurable.comp ((measurable_pi_apply k).comp measurable_subtype_coe)
  have hm0 : Measurable fun t : valueSet 1 2 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hβ : Measurable (gammaBid γ h k) := by
    refine Measurable.subtype_mk (measurable_pi_iff.2 fun l => ?_)
    fin_cases l
    exacts [hm0, hγm]
  have hle1 : ∀ t l, (gammaBid γ h k t).1 l ≤ 1 := fun t => Fin.forall_fin_two.2
    ⟨(t.2.2 0).2, ((h _ (t.2.2 k)).2).trans (t.2.2 k).2⟩
  have hmp := fun l => measurable_prevRival hβ l
  have hmr : ∀ l : Fin 2, Measurable fun y => (gammaBid γ h k y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)
  have hA := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm0 (G := fun y => y) (by fun_prop) rfl (hu 0) hb
  -- the distribution of the rival's second bid
  set G : ℝ → ℝ := fun z => μ.real {t | γ (t.1 k) ≤ z} with hG
  have hGmono : Monotone G := fun z z' hz => measureReal_mono fun w hw => le_trans hw hz
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hGmono.intervalIntegrable
  have hV : ∀ x, ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue μ (fun y => (gammaBid γ h k y).1 (Fin.rev 1))
      (prevRival (gammaBid γ h k) 1) ((1 : Fin 2) : ℕ) x b = b * x - ∫ z in (0 : ℝ)..b, G z :=
    fun x b hb => by
      change μ.real {y | y.1 0 < b} * (x - b) + μ.real {y | y.1 0 = b} * max (x - b) 0 +
        (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z}) -
          ((1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, G z) = _
      rw [(hA hb).1, (hA hb).2, integral_cdf_eq (hu 0) (P := fun y => y ^ 2 / 2) (fun y =>
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)) continuous_id hb]
      push_cast
      ring
  refine twoBidder_isBNEOn μ measurable_valueBid hβ hle1 T (fun t ht => Fin.forall_fin_two.2
    ⟨le_rfl, ?_⟩) fun t ht => Fin.forall_fin_two.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact (hT t ht).trans_le (h _ (t.2.2 1)).2
  · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (gammaBid γ h k y).2.2 _)
      (prevRival_nonneg _ _) (t.2.2 0).1 hb
  · have hx := t.2.2 1
    set x := t.1 1 with hxdef
    have hg := h x hx
    set g := γ x with hgdef
    have hg1 : g ∈ Set.Icc (0 : ℝ) 1 := ⟨hg.1, hg.2.trans hx.2⟩
    have h3 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1) (fun y => (gammaBid γ h k y).2.2 _)
      (prevRival_nonneg _ _) ((1 : Fin 2) : ℕ) x hg1.1 (hA hg1).1
    have h4 : (gammaBid γ h k t).1 1 = g := hT t ht
    rw [h4]
    refine le_of_le_of_eq ?_ h3
    rw [hV x g hg1]
    -- bids up to `1`
    have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, b * x - ∫ z in (0 : ℝ)..b, G z ≤
        g * x - ∫ z in (0 : ℝ)..g, G z := fun b hb => by
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hGi 0 g) (hGi g b)
      suffices (b - g) * x ≤ ∫ z in g..b, G z by linarith
      rcases le_total g b with h6 | h6
      · have h7 := intervalIntegral.integral_mono_on (f := fun _ => x) h6
          intervalIntegrable_const (hGi g b) fun z hz => by
            rw [← hu k x hx]
            exact measureReal_mono fun w (hw : w.1 k ≤ x) =>
              (hγ (w.2.2 k) hx hw).trans hz.1
        rwa [intervalIntegral.integral_const, smul_eq_mul] at h7
      · have h7 := intervalIntegral.integral_mono_on_of_le_Ioo (g := fun _ => x) h6
          (hGi b g) intervalIntegrable_const fun z hz => by
            rw [← hu k x hx]
            refine measureReal_mono fun w (hw : γ (w.1 k) ≤ z) => ?_
            by_contra h8
            exact absurd ((hγ hx (w.2.2 k) (not_le.1 h8).le).trans hw) (not_le.2 hz.2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h7
        rw [intervalIntegral.integral_symm]
        linarith
    rcases le_or_gt b 1 with h5 | h5
    · exact (hV x b ⟨hb, h5⟩).trans_le (key b ⟨hb, h5⟩)
    · refine (unitValue_le_one (hmr 1) (hmp 1) (fun y => hle1 y _) (fun y => ?_) _ hx.2 h5).trans
        ((hV x 1 ⟨zero_le_one, le_rfl⟩).trans_le (key 1 ⟨zero_le_one, le_rfl⟩))
      exact hle1 y _

/-- **Problem 13.3** (Krishna, p. 201), in the form that holds for all types: two units are sold to
two bidders, the value vectors are independent draws from `μ`, and both marginal distributions are
uniform on `[0, 1]`. For every weakly increasing `γ` with `0 ≤ γ(z) ≤ z`, bidding `(x_1, γ(x_2))` is
a symmetric equilibrium of the uniform-price auction in undominated strategies. -/
theorem problem_13_3_everywhere {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => gammaBid γ h 1 := by
  have hne : Nonempty (valueSet 1 2) := nonempty_of_isProbabilityMeasure μ
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (gammaBid_isBNEOn hμ hu hγ h 1
    fun _ _ => rfl), fun i => (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_⟩
  exact (claim_13_undominated_two i (valueBid t) (gammaBid γ h 1 t)).2 ⟨rfl, (h _ (t.2.2 1)).2⟩

/-- **Problem 13.3** (Krishna, p. 201): two units are sold to two bidders, the value vectors are
independent draws from `μ`, and both marginal distributions are uniform on `[0, 1]`. Then for every
weakly increasing `γ` with `0 ≤ γ(z) ≤ z` the strategy `β(x_1, x_2) = (x_1, γ(x_1))` is a symmetric
equilibrium of the uniform-price auction: almost surely the values are equal, and no type with equal
values gains by another bid vector. -/
theorem problem_13_3 {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) :
    (∀ᵐ t ∂μ, t.1 0 = t.1 1) ∧ ((uniformPrice (Fin 2) 2).privateGame
      (symmetricSignals (Fin 2) μ hμ) fun _ => valueBid).IsBNEOn
        (fun _ => {t | t.1 0 = t.1 1}) fun _ => gammaBid γ h 0 := by
  refine ⟨problem_13_3_degenerate fun y => ?_, gammaBid_isBNEOn hμ hu hγ h 0
    fun t ht => congrArg γ ht⟩
  rcases lt_or_ge y 0 with h0 | h0
  · have h1 : ∀ k : Fin 2, {t : valueSet 1 2 | t.1 k ≤ y} = ∅ := fun k =>
      Set.eq_empty_of_forall_notMem fun t ht => absurd ((t.2.2 k).1.trans ht) (not_le.2 h0)
    rw [h1, h1]
  rcases le_or_gt y 1 with h1 | h1
  · rw [hu 0 y ⟨h0, h1⟩, hu 1 y ⟨h0, h1⟩]
  · have h2 : ∀ k : Fin 2, {t : valueSet 1 2 | t.1 k ≤ y} = Set.univ := fun k =>
      Set.eq_univ_of_forall fun t => (t.2.2 k).2.trans h1.le
    rw [h2, h2]

/-- The model of Problem 13.3 is not empty: both values can be equal to the same uniform draw. -/
theorem problem_13_3_instance : ∃ μ : Measure (valueSet 1 2), IsProbabilityMeasure μ ∧
    ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y := by
  have hU := (uniformValues_isValueLaw 1).2
  set g : valueSet 1 1 → valueSet 1 2 := fun t =>
    ⟨fun _ => t.1 0, fun _ _ _ => le_rfl, fun _ => t.2.2 0⟩ with hg
  have hm0 : Measurable fun t : valueSet 1 1 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hgm : Measurable g := Measurable.subtype_mk (measurable_pi_iff.2 fun _ => hm0)
  refine ⟨(uniformValues 1).map g, (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 hU,
    fun k y hy => ?_⟩
  have hm : MeasurableSet {t : valueSet 1 2 | t.1 k ≤ y} := measurableSet_le
    ((measurable_pi_apply k).comp measurable_subtype_coe) measurable_const
  have h1 := uniformValues_cdf (0 : Fin 1) hy
  rw [measureReal_def, Measure.map_apply hgm hm]
  rw [measureReal_def] at h1
  refine Eq.trans ?_ (h1.trans (by simp))
  rfl

/-- With `γ(z) = z` in Problem 13.3 truthful bidding is an equilibrium: there is no demand
reduction, although there are as many bidders as units. So Proposition 13.4 needs value vectors with
full support, not only independent private values. The equilibrium is also efficient. -/
theorem problem_13_3_truthful : ∃ (μ : Measure (valueSet 1 2)) (hμ : IsProbabilityMeasure μ),
    (∀ᵐ t ∂μ, 0 < t.1 1) ∧ ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => valueBid := by
  obtain ⟨μ, hμ, hu⟩ := problem_13_3_instance
  refine ⟨μ, hμ, ?_, ?_⟩
  · have h1 := hu 1 0 ⟨le_rfl, zero_le_one⟩
    rw [measureReal_eq_zero_iff] at h1
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun t ht => not_le.1 ht
  · have h1 := problem_13_3_everywhere hμ hu (γ := fun z => z) (fun _ _ _ _ h => h)
      fun z hz => ⟨hz.1, le_rfl⟩
    have h2 : gammaBid (fun z => z) (fun z hz => ⟨hz.1, le_rfl⟩) 1 = valueBid := funext fun t =>
      Subtype.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    rwa [h2] at h1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payoffs in the discriminatory auction

Krishna, *Auction Theory*, §13.5 (pp. 196-197).

* `discriminatory_payoff_le_units`, `le_discriminatory_payoff_units`,
  `discriminatory_payoff_eq_units`: the payoff is a sum of the contributions of the units; the
  contribution of unit `k` is `x_k - b_k` if the bid `b_k` defeats the competing bid `c_{K-k+1}`.
* `claim_13_discriminatory_truthful`: winning a unit with a bid equal to its value is no gain.
* `claim_13_discriminatory_units`: the expected payoff for any numbers of units and bidders.
* `equation_13_7`: the two forms of the expected payoff for two units.
* `claim_13_optimal_convex`: if a bid vector is optimal for the value vectors `x` and `z`, it is
  optimal for all convex combinations of them.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### The contribution of a unit -/

/-- The contribution of a unit with the value `x` in a discriminatory auction if the bid for it is
`b`, the bid to be defeated is `c`, and there is no tie. -/
noncomputable def bidGain (x b c : ℝ) : ℝ := if c < b then x - b else 0

omit [Nontrivial ι] in
/-- A bidder who wins `n` units with the bids `b` gets `∑_{k ≤ n} (x_k - b_k)`. -/
theorem discriminatory_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (discriminatory ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - b i k) (units S i) :=
  tieAverage_congr fun S _ => totalValue_sub_totalValue x (b i) (units S i)

/-- The payoff is at most the sum of the contributions of the units if every tie is resolved in
favour of the bidder. -/
theorem discriminatory_payoff_le_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    (x : Fin K → ℝ) : (discriminatory ι K).payoff b i (totalValue x) ≤
      ∑ l : Fin K, (bidGain (x l) (b i l) (competing b i (Fin.rev l)) +
        unitTie (x l) (b i l) (competing b i (Fin.rev l))) := by
  rw [discriminatory_payoff_eq]
  refine tieAverage_le fun S hS => Finset.sum_le_sum fun l _ => ?_
  unfold bidGain unitTie
  by_cases h : (l : ℕ) < units S i
  · rcases (hS.competing_le hb h).lt_or_eq with h1 | h1
    · simp only [h, h1, h1.ne, ↓reduceIte, add_zero, le_refl]
    · simp only [h, h1, lt_irrefl, ↓reduceIte, zero_add]
      exact le_max_left _ _
  · rcases (hS.le_competing hb (not_lt.1 h)).lt_or_eq with h1 | h1
    · simp only [h, not_lt.2 h1.le, h1.ne', ↓reduceIte, add_zero, le_refl]
    · simp only [h, h1, lt_irrefl, ↓reduceIte, zero_add]
      exact le_max_right _ _

/-- The payoff is at least the sum of the contributions of the units without ties, if no bid that is
part of a tie exceeds the value of its unit. -/
theorem le_discriminatory_payoff_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    {x : Fin K → ℝ} (h : ∀ l, competing b i (Fin.rev l) = b i l → b i l ≤ x l) :
    ∑ l : Fin K, bidGain (x l) (b i l) (competing b i (Fin.rev l)) ≤
      (discriminatory ι K).payoff b i (totalValue x) := by
  rw [discriminatory_payoff_eq]
  refine le_tieAverage fun S hS => Finset.sum_le_sum fun l _ => ?_
  unfold bidGain
  by_cases h' : (l : ℕ) < units S i
  · rcases (hS.competing_le hb h').lt_or_eq with h1 | h1
    · simp only [h', h1, ↓reduceIte, le_refl]
    · simp only [h', h1, lt_irrefl, ↓reduceIte]
      exact sub_nonneg.2 (h l h1)
  · simp only [h', not_lt.2 (hS.le_competing hb (not_lt.1 h')), ↓reduceIte, le_refl]

/-- The payoff if there are no ties. -/
theorem discriminatory_payoff_eq_units {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι)
    (x : Fin K → ℝ) (h : ∀ l, competing b i (Fin.rev l) ≠ b i l) :
    (discriminatory ι K).payoff b i (totalValue x) =
      ∑ l : Fin K, bidGain (x l) (b i l) (competing b i (Fin.rev l)) := by
  refine le_antisymm ((discriminatory_payoff_le_units hb i x).trans_eq
    (Finset.sum_congr rfl fun l _ => ?_))
    (le_discriminatory_payoff_units hb i fun l hl => absurd hl (h l))
  rw [unitTie, ite_eq_right (h l), add_zero]

omit [Nontrivial ι] in
/-- **p. 196** (Krishna): "to bid `b_k = x_k` would ensure only that there is no gain from winning
the `k`th object": if the bids for some units are equal to their values, these units do not add
anything to the payoff, whatever the other bids are. -/
theorem claim_13_discriminatory_truthful (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (discriminatory ι K).payoff b i (totalValue x) = tieAverage b fun S =>
      ∑ k ∈ Finset.univ.filter fun k => b i k ≠ x k,
        if (k : ℕ) < units S i then x k - b i k else 0 := by
  rw [discriminatory_payoff_eq]
  refine tieAverage_congr fun S _ => ?_
  refine (Finset.sum_filter_of_ne (p := fun k => b i k ≠ x k) fun k _ hk h => hk ?_).symm
  change (if (k : ℕ) < units S i then x k - b i k else 0) = 0
  rw [h, sub_self, ite_self]

/-! ### Expected payoffs -/

theorem measurable_bidGain {Ω : Type*} [MeasurableSpace Ω] {c : Ω → ℝ} (hc : Measurable c)
    (x b : ℝ) : Measurable fun w => bidGain x b (c w) :=
  Measurable.ite (measurableSet_lt hc measurable_const) measurable_const measurable_const

theorem integral_bidGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℝ} (hc : Measurable c) (x b : ℝ) : Integrable (fun w => bidGain x b (c w)) P ∧
      ∫ w, bidGain x b (c w) ∂P = P.real {w | c w < b} * (x - b) := by
  have hm : MeasurableSet {w | c w < b} := measurableSet_lt hc measurable_const
  have h : (fun w => bidGain x b (c w)) = {w | c w < b}.indicator fun _ => x - b := by
    funext w
    by_cases h : c w < b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w < b} from h), bidGain, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w < b} from h), bidGain, ite_eq_right h]
  rw [h, integral_indicator_const _ hm, smul_eq_mul]
  exact ⟨(integrable_const _).indicator hm, rfl⟩

theorem integral_unitTie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → ℝ} (hc : Measurable c) (x b : ℝ) : Integrable (fun w => unitTie x b (c w)) P ∧
      ∫ w, unitTie x b (c w) ∂P = P.real {w | c w = b} * max (x - b) 0 := by
  have hm : MeasurableSet {w | c w = b} := hc (measurableSet_singleton b)
  have h : (fun w => unitTie x b (c w)) = {w | c w = b}.indicator fun _ => max (x - b) 0 := by
    funext w
    by_cases h : c w = b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w = b} from h), unitTie, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w = b} from h), unitTie, ite_eq_right h]
  rw [h, integral_indicator_const _ hm, smul_eq_mul]
  exact ⟨(integrable_const _).indicator hm, rfl⟩

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K}
  {β : ∀ i, X i → BidVec K}

omit [∀ (i : ι), MeasurableSingletonClass (X i)] in
/-- A bidder's payoff in a discriminatory auction is bounded in terms of his values and bids. -/
theorem integrable_discriminatory_payoff (hβ : ∀ i, Measurable (β i)) (i : ι) (v a : BidVec K) :
    Integrable (fun x => (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue v.1)) (Measure.pi μ) := by
  have h1 : ∀ n, Measurable fun _ : ∀ j, X j => totalValue v.1 n := fun n => measurable_const
  have h2 := discriminatory_isMeasurable.payoff i (measurable_bidsWith hβ i a) h1
  refine Integrable.of_bound h2.aestronglyMeasurable (∑ k, (v.1 k + a.1 k))
      (Filter.Eventually.of_forall fun x => ?_)
  rw [discriminatory_payoff_eq, bidsWith_self, Real.norm_eq_abs]
  refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)
  have h1 := v.2.2 k
  have h2 := a.2.2 k
  split_ifs
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [abs_zero]; linarith

/-- **p. 197** (Krishna), for any numbers of units and bidders: suppose that a bidder of type `t`
submits the bids `a`, and that almost surely there are no ties. Then his expected payoff in the
discriminatory auction is `∑_k P(c_{K-k+1} < a_k) (x_k - a_k)`. (Units are numbered from `0` in the
formal statement.) -/
theorem claim_13_discriminatory_units (hval : ∀ i, Measurable (val i))
    (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i) (a : BidVec K)
    (hties : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∑ l : Fin K, (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} *
        ((val i t).1 l - a.1 l) := by
  rw [interim_eq_integral discriminatory_isMeasurable μ hval hβ]
  have h1 := fun l : Fin K => integral_bidGain (P := Measure.pi μ)
    (measurable_rivalBid hβ i (Fin.rev l)) ((val i t).1 l) (a.1 l)
  have h2 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue (val i t).1) = ∑ l : Fin K, bidGain ((val i t).1 l) (a.1 l)
        (rivalBid β i (Fin.rev l) x) := by
    filter_upwards [hties] with x hx
    rw [discriminatory_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
      rw [competing_bidsWith, bidsWith_self]; exact hx l]
    exact Finset.sum_congr rfl fun l _ => by rw [competing_bidsWith, bidsWith_self]
  rw [integral_congr_ae h2, integral_finsetSum _ fun l _ => (h1 l).1]
  exact Finset.sum_congr rfl fun l _ => (h1 l).2

variable {val₂ : ∀ i, X i → BidVec 2} {β₂ : ∀ i, X i → BidVec 2}

/-- **(13.7)** (Krishna, p. 197): with two units and without ties, a bidder with the values
`(x_1, x_2)` and the bids `(b_1, b_2)` expects
`H_1(b_2) (x_1 + x_2 - b_1 - b_2) + (H_2(b_1) - H_1(b_2)) (x_1 - b_1)`, which is equal to
`H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)`. Here `H_1` and `H_2` are the distribution functions
of the higher and of the lower competing bid. There may be any number of rivals. -/
theorem equation_13_7 (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    let H := fun (k : Fin 2) (z : ℝ) => (Measure.pi μ).real {x | rivalBid β₂ i k x ≤ z}
    ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
        H 0 (a.1 1) * ((val₂ i t).1 0 + (val₂ i t).1 1 - a.1 0 - a.1 1) +
          (H 1 (a.1 0) - H 0 (a.1 1)) * ((val₂ i t).1 0 - a.1 0) ∧
      H 0 (a.1 1) * ((val₂ i t).1 0 + (val₂ i t).1 1 - a.1 0 - a.1 1) +
          (H 1 (a.1 0) - H 0 (a.1 1)) * ((val₂ i t).1 0 - a.1 0) =
        H 1 (a.1 0) * ((val₂ i t).1 0 - a.1 0) + H 0 (a.1 1) * ((val₂ i t).1 1 - a.1 1) := by
  intro H
  have h1 : (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} = H 1 (a.1 0) :=
    measureReal_congr (by
      filter_upwards [hties] with x hx
      exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.2⟩)
  have h2 : (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} = H 0 (a.1 1) :=
    measureReal_congr (by
      filter_upwards [hties] with x hx
      exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.1⟩)
  refine ⟨?_, by ring⟩
  rw [claim_13_discriminatory_units μ hval hβ i t a (by
    filter_upwards [hties] with x hx
    exact Fin.forall_fin_two.2 ⟨hx.2, hx.1⟩), Fin.sum_univ_two]
  change (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} * _ +
    (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} * _ = _
  rw [h1, h2]
  ring

/-- **p. 197** (Krishna): the region where bidder `i` wins both units, and the region where he wins
exactly one. -/
theorem claim_13_discriminatory_regions (b : ι → Fin 2 → ℝ) (hb : ∀ j, Antitone (b j)) (i : ι)
    (h1 : competing b i 0 ≠ b i 1) (h2 : competing b i 1 ≠ b i 0) {S : Finset (ι × Fin 2)}
    (hS : IsWinning b S) : (units S i = 2 ↔ competing b i 0 < b i 1) ∧
      (units S i = 1 ↔ competing b i 1 < b i 0 ∧ b i 1 < competing b i 0) := by
  have hu := units_le S i
  have e0 := fun h => hS.competing_le hb (i := i) (k := 0) h
  have e1 := fun h => hS.competing_le hb (i := i) (k := 1) h
  have l0 := fun h => hS.le_competing hb (i := i) (k := 0) h
  have l1 := fun h => hS.le_competing hb (i := i) (k := 1) h
  change 0 < units S i → competing b i 1 ≤ b i 0 at e0
  change 1 < units S i → competing b i 0 ≤ b i 1 at e1
  change units S i ≤ 0 → b i 0 ≤ competing b i 1 at l0
  change units S i ≤ 1 → b i 1 ≤ competing b i 0 at l1
  refine ⟨⟨fun h => (e1 (by omega)).lt_of_ne h1, fun h => ?_⟩,
    ⟨fun h => ⟨(e0 (by omega)).lt_of_ne h2, (l1 (by omega)).lt_of_ne h1.symm⟩, fun h => ?_⟩⟩
  · by_contra h'
    exact absurd h (not_lt.2 (l1 (by omega)))
  · by_contra h'
    rcases Nat.lt_or_ge (units S i) 1 with h3 | h3
    · exact absurd h.1 (not_lt.2 (l0 (by omega)))
    · exact absurd h.2 (not_lt.2 (e1 (by omega)))

/-! ### Convexity -/

omit [Fintype ι] [Nontrivial ι] in
theorem totalValue_combination (x z : Fin K → ℝ) (r s : ℝ) (n : ℕ) :
    totalValue (fun k => r * x k + s * z k) n = r * totalValue x n + s * totalValue z n := by
  unfold totalValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **p. 197** (Krishna): "if it is optimal to submit the flat demand bid `b` for the value vector
`x` and also for the value vector `z`, then it is optimal to submit the same flat demand bid `b` for
any convex combination of the values". This holds for every bid vector `a`, not only for flat ones,
for any numbers of units and bidders and any strategies of the others. -/
theorem claim_13_optimal_convex (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (i : ι) (a : BidVec K) {x z w : X i} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ k, (val i w).1 k = r * (val i x).1 k + (1 - r) * (val i z).1 k)
    (hx : ∀ a', ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i x a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i x a)
    (hz : ∀ a', ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i z a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i z a)
    (a' : BidVec K) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i w a' ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i w a := by
  set I := ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i with hI
  have key : ∀ a, I w a = r * I x a + (1 - r) * I z a := fun a => by
      simp only [hI, interim_eq_integral discriminatory_isMeasurable μ hval hβ]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_discriminatory_payoff μ hβ i (val i x) a).const_mul r)
          ((integrable_discriminatory_payoff μ hβ i (val i z) a).const_mul (1 - r))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [discriminatory_payoff_eq]
      have h1 : ∀ S : Finset (ι × Fin K), totalValue (fun k => (val i w).1 k -
          bidsWith (playAt β y) i a i k) (units S i) =
          totalValue (fun k => (val i x).1 k - bidsWith (playAt β y) i a i k) (units S i) * r +
          totalValue (fun k => (val i z).1 k - bidsWith (playAt β y) i a i k) (units S i) *
            (1 - r) :=
        fun S => by
          rw [mul_comm _ r, mul_comm _ (1 - r), ← totalValue_combination]
          congr 1
          funext k
          rw [hw k]
          ring
      simp only [h1]
      rw [tieAverage_add, tieAverage_mul_const, tieAverage_mul_const]
      ring
  rw [key, key]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx a') hr.1)
    (mul_le_mul_of_nonneg_left (hz a') (sub_nonneg.2 hr.2))

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One bid function against two distributions of competing bids

The analytic part of the proof of Krishna, *Auction Theory*, Proposition 13.7 (p. 200).

Suppose an increasing function `φ` on `(0, ω)` is a best reply in a first-price auction both when
the value to be defeated has the distribution function `G₀` and when it has the distribution
function `G₁`: bidding `φ(s)` is at least as good for the value `s` as bidding `φ(z)`. Then `G₀` and
`G₁` are proportional: `common_bid_proportional`. It is enough that the values for which this is
true are dense, and that the inequality holds for `z` away from the ends of the interval.

`continuous_cdf`: the distribution function of a random variable without mass points is continuous.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory

/-- The distribution function of a random variable without mass points is continuous. -/
theorem continuous_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h : ∀ z, P {w | Y w = z} = 0) :
    Continuous fun z => P.real {w | Y w ≤ z} := by
  have hprob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have h1 : (fun z => P.real {w | Y w ≤ z}) = ProbabilityTheory.cdf (P.map Y) := by
    funext z
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hY measurableSet_Iic]
    rfl
  rw [h1, continuous_iff_continuousAt]
  intro z
  have h2 := (ProbabilityTheory.cdf (P.map Y)).measure_singleton z
  rw [ProbabilityTheory.measure_cdf, Measure.map_apply hY (measurableSet_singleton z)] at h2
  have h3 : Y ⁻¹' {z} = {w | Y w = z} := rfl
  rw [h3, h, eq_comm, ENNReal.ofReal_eq_zero] at h2
  rw [(ProbabilityTheory.cdf (P.map Y)).mono.continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  exact le_antisymm ((ProbabilityTheory.cdf (P.map Y)).mono.leftLim_le le_rfl) (by linarith)

/-- The values `s` for which the bid `φ(s)` is at least as good as the bids `φ(z)`, for all `z` that
are not too close to the ends of the interval `(0, ω)`, are dense. -/
def DenselyOptimal (ω : ℝ) (φ G : ℝ → ℝ) : Prop :=
  ∀ η, 0 < η → ∀ a b, 0 < a → a < b → b < ω → ∃ s ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo η (ω - η),
    G z * (s - φ z) ≤ G s * (s - φ s)

variable {ω : ℝ} {φ G G₀ G₁ : ℝ → ℝ}

/-- An increasing function that is densely optimal has no jumps. -/
theorem DenselyOptimal.continuousAt (h : DenselyOptimal ω φ G) (hφ : MonotoneOn φ (Set.Ioo 0 ω))
    (hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z) (hG : Continuous G) (hGm : Monotone G)
    (hpos : ∀ z ∈ Set.Ioo 0 ω, 0 < G z)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) : ContinuousAt φ s := by
  have hω : 0 < ω := hs.1.trans hs.2
  -- there are arguments on both sides of `s` with almost the same bids
  have key : ∀ ε > 0, ∃ z ∈ Set.Ioo 0 s, ∃ y ∈ Set.Ioo s ω, φ y - φ z < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hGs := hpos s hs
    set δ := min (G s / 2) (ε * G s / (8 * ω)) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := s)) δ hδ0
    have hG1 : ∀ z, |z - s| < r → |G z - G s| < δ := fun z hz => by
      have := hball (x := z) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this
    set z := max (s / 2) (s - r / 2) with hz
    have hz1 : z < s := max_lt (by linarith [hs.1]) (by linarith)
    have hz0 : 0 < z := lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _)
    set b := min ((s + ω) / 2) (s + r / 2) with hb
    have hb1 : s < b := lt_min (by linarith [hs.2]) (by linarith)
    have hb2 : b < ω := (min_le_left _ _).trans_lt (by linarith [hs.2])
    obtain ⟨y, hy, hopt⟩ := h (min (z / 2) ((ω - z) / 2)) (lt_min (by linarith)
      (by linarith [hs.2])) s b hs.1 hb1 hb2
    have h1 := hopt z ⟨(min_le_left _ _).trans_lt (by linarith), by
      have := min_le_right (z / 2) ((ω - z) / 2)
      linarith [hs.2]⟩
    have h2 := hcon z ⟨hz0, hz1⟩ y ⟨hy.1, hy.2.trans hb2⟩
    have h3 := abs_lt.1 (hG1 z (abs_lt.2 ⟨by linarith [le_max_right (s / 2) (s - r / 2)],
      by linarith⟩))
    have h4 := abs_lt.1 (hG1 y (abs_lt.2 ⟨by linarith [hy.1],
      by linarith [hy.2, min_le_right ((s + ω) / 2) (s + r / 2)]⟩))
    have h5 := hφ0 y ⟨hs.1.trans hy.1, hy.2.trans hb2⟩
    have h6 : δ ≤ G s / 2 := min_le_left _ _
    have h7 : 8 * ω * δ ≤ ε * G s := by
      have := min_le_right (G s / 2) (ε * G s / (8 * ω))
      rw [← hδ, le_div_iff₀ (by positivity)] at this
      linarith
    have hGz : G s / 2 < G z := by linarith
    -- `ε G(z) ≤ (G(y) - G(z)) (y - φ(y))`
    have h8 : ε * G z ≤ (G y - G z) * (y - φ y) := by nlinarith
    have h9 : y - φ y ≤ ω := by linarith [hy.2]
    have h10 : ε * (G s / 2) < ε * G z := mul_lt_mul_of_pos_left hGz hε
    rcases le_or_gt (y - φ y) 0 with h11 | h11
    · have h12 : (G y - G z) * (y - φ y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hGm (hz1.trans hy.1).le)) h11
      have h13 : 0 < ε * (G s / 2) := by positivity
      linarith
    · have h12 : (G y - G z) * (y - φ y) ≤ 2 * δ * (y - φ y) :=
        mul_le_mul_of_nonneg_right (by linarith) h11.le
      have h13 : 2 * δ * (y - φ y) ≤ 2 * δ * ω := mul_le_mul_of_nonneg_left h9 (by linarith)
      nlinarith
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨z, hz, y, hy, hlt⟩ := key ε hε
  refine ⟨min (s - z) (y - s), lt_min (sub_pos.2 hz.2) (sub_pos.2 hy.1), fun {w} hw => ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have h1 := abs_lt.1 (hw.trans_le (min_le_left _ _))
  have h2 := abs_lt.1 (hw.trans_le (min_le_right _ _))
  have hzω : z ∈ Set.Ioo 0 ω := ⟨hz.1, hz.2.trans hs.2⟩
  have hyω : y ∈ Set.Ioo 0 ω := ⟨hs.1.trans hy.1, hy.2⟩
  have hwω : w ∈ Set.Ioo 0 ω := ⟨by linarith [hz.1], by linarith [hy.2]⟩
  have h3 := hφ hzω hwω (by linarith)
  have h4 := hφ hwω hyω (by linarith)
  have h5 := hφ hzω hs hz.2.le
  have h6 := hφ hs hyω hy.1.le
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- With a continuous bid function the inequality holds for all values. -/
theorem DenselyOptimal.optimal (h : DenselyOptimal ω φ G) (hφ : ContinuousOn φ (Set.Ioo 0 ω))
    (hG : Continuous G) {s z : ℝ} (hs : s ∈ Set.Ioo 0 ω) (hz : z ∈ Set.Ioo 0 ω) :
    G z * (s - φ z) ≤ G s * (s - φ s) := by
  by_contra hlt
  rw [not_le] at hlt
  have hφs := hφ.continuousAt (isOpen_Ioo.mem_nhds hs)
  have h1 : ContinuousAt (fun s => G z * (s - φ z) - G s * (s - φ s)) s :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
      (hG.continuousAt.mul (continuousAt_id.sub hφs))
  have h2 := h1.eventually (lt_mem_nhds (sub_pos.2 hlt))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
  set b := min ((s + ω) / 2) (s + r / 2) with hb
  have hb1 : s < b := lt_min (by linarith [hs.2]) (by linarith)
  have hb2 : b < ω := (min_le_left _ _).trans_lt (by linarith [hs.2])
  obtain ⟨y, hy, hopt⟩ := h (min (z / 2) ((ω - z) / 2))
    (lt_min (by linarith [hz.1]) (by linarith [hz.2])) s b hs.1 hb1 hb2
  have h3 := hopt z ⟨(min_le_left _ _).trans_lt (by linarith [hz.1]), by
    have := min_le_right (z / 2) ((ω - z) / 2)
    linarith [hz.2]⟩
  have h4 := hball (y := y) (by
    rw [Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [hy.1], by
      linarith [hy.2, min_le_right ((s + ω) / 2) (s + r / 2)]⟩)
  linarith

/-- The envelope theorem: the maximal payoff `G(s) (s - φ(s))` has the derivative `G(s)`. -/
theorem hasDerivAt_of_optimal (hG : Continuous G) (h : ∀ s ∈ Set.Ioo 0 ω, ∀ z ∈ Set.Ioo 0 ω,
    G z * (s - φ z) ≤ G s * (s - φ s)) {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) :
    HasDerivAt (fun s => G s * (s - φ s)) (G s) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ z in nhds s, |G z - G s| < c := by
    have := Metric.continuousAt_iff'.1 (hG.continuousAt (x := s)) c hc
    simpa only [Real.dist_eq] using this
  filter_upwards [h1, isOpen_Ioo.mem_nhds hs] with z hz hzω
  have h2 := h s hs z hzω
  have h3 := h z hzω s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h4 : 0 ≤ G z * (z - φ z) - G s * (s - φ s) - (z - s) * G s := by linarith
  have h5 : G z * (z - φ z) - G s * (s - φ s) - (z - s) * G s ≤ (G z - G s) * (z - s) := by
    linarith
  rw [abs_of_nonneg h4]
  refine h5.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hz.le (abs_nonneg _)

/-- If one increasing bid function is optimal against `G₀` and against `G₁`, these distribution
functions are proportional on `(0, ω)`. -/
theorem common_bid_proportional (hφ : MonotoneOn φ (Set.Ioo 0 ω))
    (hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z) (hlow : ∀ s ∈ Set.Ioo 0 ω, ∃ z ∈ Set.Ioo 0 ω, φ z < s)
    (hG₀ : Continuous G₀) (hG₁ : Continuous G₁) (hm₀ : Monotone G₀)
    (hpos₀ : ∀ z ∈ Set.Ioo 0 ω, 0 < G₀ z) (hpos₁ : ∀ z ∈ Set.Ioo 0 ω, 0 < G₁ z)
    (h₀ : DenselyOptimal ω φ G₀) (h₁ : DenselyOptimal ω φ G₁) :
    ∃ c, ∀ s ∈ Set.Ioo 0 ω, G₀ s = c * G₁ s := by
  have hcont : ContinuousOn φ (Set.Ioo 0 ω) := fun s hs =>
    (h₀.continuousAt hφ hφ0 hG₀ hm₀ hpos₀ hs).continuousWithinAt
  have hd₀ := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) =>
    hasDerivAt_of_optimal hG₀ (fun s hs z hz => h₀.optimal hcont hG₀ hs hz) hs
  have hd₁ := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) =>
    hasDerivAt_of_optimal hG₁ (fun s hs z hz => h₁.optimal hcont hG₁ hs hz) hs
  have hlt : ∀ s ∈ Set.Ioo 0 ω, φ s < s := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hlow s hs
    have h1 := (mul_pos (hpos₁ z hz) (sub_pos.2 hzs)).trans_le (h₁.optimal hcont hG₁ hs hz)
    exact sub_pos.1 ((pos_iff_pos_of_mul_pos h1).1 (hpos₁ s hs))
  have hne : ∀ s ∈ Set.Ioo 0 ω, G₁ s * (s - φ s) ≠ 0 := fun s hs =>
    (mul_pos (hpos₁ s hs) (sub_pos.2 (hlt s hs))).ne'
  have hd := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) => (hd₀ hs).div (hd₁ hs) (hne s hs)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd hs).differentiableAt.differentiableWithinAt) fun s hs => by
      rw [(hd hs).deriv, Pi.zero_apply, div_eq_zero_iff]
      left
      ring
  refine ⟨c, fun s hs => ?_⟩
  have h1 := hc s hs
  change G₀ s * (s - φ s) / (G₁ s * (s - φ s)) = c at h1
  rw [mul_div_mul_right _ _ (sub_pos.2 (hlt s hs)).ne', div_eq_iff (hpos₁ s hs).ne'] at h1
  exact h1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The discriminatory auction is inefficient

Krishna, *Auction Theory*, Proposition 13.7 (p. 200).

`proposition_13_7`: with at least two units and two bidders and independent private values with full
support, every equilibrium of the discriminatory auction leads to an inefficient allocation with
positive probability. Bidders may be asymmetric, and the equilibrium need not be symmetric.

The proof: if the allocation is efficient, Proposition 13.3 gives one increasing bid function `φ`
for all units (`efficient_bids`). The bid for the first unit is a best reply to the `K`-th highest
value of the others, and the bid for the last unit to their highest value. By
`common_bid_proportional` the two values to be defeated would have the same distribution.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ} {ω : ℝ}

/-! ### Competing values -/

/-- The `(k + 1)`-th highest value of the rivals of bidder `i`. -/
noncomputable def rivalValue (i : ι) (k : Fin K) (x : ι → valueSet ω K) : ℝ :=
  rivalBid (fun _ => valueBid) i k x

omit [Nontrivial ι] in
theorem measurable_rivalValue (i : ι) (k : Fin K) :
    Measurable (rivalValue i k : (ι → valueSet ω K) → ℝ) :=
  measurable_rivalBid (fun _ => measurable_valueBid) i k

/-- If all bids are given by one increasing function `φ` of the values, the competing bids compare
with `φ(z)` as the competing values compare with `z`. -/
theorem rivalBid_compare {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ioo 0 ω))
    {β : ι → valueSet ω K → BidVec K} {i : ι} {x : ι → valueSet ω K}
    (hx : ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧ (β j (x j)).1 k = φ ((x j).1 k)) (k : Fin K) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) :
    (φ z ≤ rivalBid β i k x ↔ z ≤ rivalValue i k x) ∧
      (rivalBid β i k x ≤ φ z ↔ rivalValue i k x ≤ z) := by
  have hcard : (k : ℕ) + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) :=
    (Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i)
  constructor
  · refine (le_orderStat_iff (by omega) hcard _ _).trans
      (Iff.trans ?_ (le_orderStat_iff (by omega) hcard _ _).symm)
    have : (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => φ z ≤ (β c.1 (x c.1)).1 c.2) =
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => z ≤ (valueBid (x c.1)).1 c.2 := by
      refine Finset.filter_congr fun c _ => ?_
      rw [(hx _ _).2]
      exact hφ.le_iff_le hz (hx _ _).1
    rw [this]
  · refine (orderStat_le_iff (by omega) hcard _ _).trans
      (Iff.trans ?_ (orderStat_le_iff (by omega) hcard _ _).symm)
    have : (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => φ z < (β c.1 (x c.1)).1 c.2) =
        Finset.univ.filter fun c : {j // j ≠ i} × Fin K => z < (valueBid (x c.1)).1 c.2 := by
      refine Finset.filter_congr fun c _ => ?_
      rw [(hx _ _).2]
      exact hφ.lt_iff_lt hz (hx _ _).1
    rw [this]

variable {μ : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (μ i)]

omit [DecidableEq ι] [Nontrivial ι] in
/-- Almost surely all values are in `(0, ω)` and different from `z`. -/
theorem ae_values (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (z : ℝ) :
    ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧ (x j).1 k ≠ z := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ t ∂(μ j), ∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ t.1 k ≠ z := by
    filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ j).ae_mem_Ioo,
      ae_of_ae_map measurable_subtype_coe.aemeasurable
        ((hμ j).ae_notMem (Set.countable_singleton z))] with t h1 h2 k
    exact ⟨h1.2 k, h2 k⟩
  exact (measurePreserving_eval μ j).quasiMeasurePreserving.ae h

/-- A competing value has no mass points. -/
theorem rivalValue_atom (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) (k : Fin K) (z : ℝ) :
    Measure.pi μ {x | rivalValue i k x = z} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_values hμ z] with x hx h
  obtain ⟨c, hc⟩ := exists_orderStat_eq (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (valueBid (x c.1)).1 c.2
  exact (hx c.1 c.2).2 (hc.symm.trans h)

/-- The distribution function of a competing value. -/
noncomputable def rivalCDF (μ : ι → Measure (valueSet ω K)) (i : ι) (k : Fin K) (z : ℝ) : ℝ :=
  (Measure.pi μ).real {x | rivalValue i k x ≤ z}

omit [Nontrivial ι] in
theorem rivalCDF_monotone (i : ι) (k : Fin K) : Monotone (rivalCDF μ i k) := fun _ _ h =>
  measureReal_mono fun _ hx => le_trans hx h

theorem rivalCDF_pos (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) (k : Fin K) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) : 0 < rivalCDF μ i k z := by
  have h1 := pos_one_high (Fin.pos k) hμ hz.1 hz.2 ∅
  refine ENNReal.toReal_pos (h1.trans_le (measure_mono fun x hx => ?_)).ne' (measure_ne_top _ _)
  refine (orderStat_le_iff (by omega) ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    _ _).2 (Nat.lt_succ_of_le ?_)
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => not_lt.2 ?_)]
  · exact Nat.zero_le _
  · have h2 := (hx c.1).1
    simp only [Finset.notMem_empty, ↓reduceIte] at h2
    exact ((x c.1).2.1 (Fin.mk_le_of_le_val (Nat.zero_le _))).trans h2.le

/-- If bidder `j` has one value above `z`, and all other values are below `z`, then bidder `i ≠ j`
faces exactly one value above `z`. -/
theorem rivalValue_one_high (hK : 2 ≤ K) {i j : ι} (hj : j ≠ i) {z : ℝ} {x : ι → valueSet ω K}
    (hx : ∀ l, (if l ∈ ({j} : Finset ι) then z < (x l).1 ⟨0, by omega⟩ else
      (x l).1 ⟨0, by omega⟩ < z) ∧ ∀ k : Fin K, (k : ℕ) ≠ 0 → (x l).1 k < z) :
    rivalValue i ⟨K - 1, by omega⟩ x ≤ z ∧ z < rivalValue i ⟨0, by omega⟩ x := by
  have hK0 : 0 < K := by omega
  have hcard := le_card_rivalBids (K := K) i
  have hK1 : K - 1 + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) := by omega
  constructor
  · refine (orderStat_le_iff (Nat.succ_pos _) hK1 _ _).2 ?_
    refine lt_of_le_of_lt (b := 1) ?_ (by omega)
    refine Finset.card_le_one.2 fun c hc d hd => ?_
    have key : ∀ c : {j // j ≠ i} × Fin K, z < (x c.1).1 c.2 → c = (⟨j, hj⟩, ⟨0, hK0⟩) :=
      fun c hc => by
        have h3 : (c.2 : ℕ) = 0 := by
          by_contra h
          exact absurd ((hx c.1).2 c.2 h) (not_lt.2 (le_of_lt hc))
        have h4 : c.2 = ⟨0, hK0⟩ := Fin.ext h3
        refine Prod.ext (Subtype.ext ?_) h4
        by_contra h
        have h5 := (hx c.1).1
        have h6 : (c.1 : ι) ∉ ({j} : Finset ι) := by simpa using h
        simp only [h6, ↓reduceIte] at h5
        rw [h4] at hc
        exact lt_asymm hc h5
    rw [key c (Finset.mem_filter.1 hc).2, key d (Finset.mem_filter.1 hd).2]
  · refine (lt_orderStat_iff (Nat.succ_pos _) (by change 0 + 1 ≤ _; omega) _ _).2 ?_
    refine Finset.card_pos.2 ⟨(⟨j, hj⟩, ⟨0, hK0⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h5 := (hx j).1
    simp only [Finset.mem_singleton, ↓reduceIte] at h5
    exact h5

/-- The highest competing value is at least the `K`-th highest one. -/
theorem rivalValue_le (i : ι) {k l : Fin K} (x : ι → valueSet ω K) (h : k ≤ l) :
    rivalValue i l x ≤ rivalValue i k x :=
  competing_antitone (fun j => (valueBid (x j)).1) i h

/-- An event is less likely than a larger one if the difference has positive probability. -/
theorem measure_real_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B D : Set Ω} (hA : MeasurableSet A) (hAB : A ⊆ B) (hD : 0 < P D) (hDs : D ⊆ B \ A) :
    P.real A < P.real B := by
  have h1 : 0 < P.real (B \ A) :=
    ENNReal.toReal_pos (hD.trans_le (measure_mono hDs)).ne' (measure_ne_top _ _)
  rw [measureReal_sdiff hAB hA] at h1
  exact sub_pos.1 h1

/-- With at least two units, the highest competing value exceeds `z` and the `K`-th highest does
not, with positive probability. -/
theorem rivalCDF_lt (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 ω) :
    rivalCDF μ i ⟨0, by omega⟩ z < rivalCDF μ i ⟨K - 1, by omega⟩ z := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := pos_one_high (by omega : 0 < K) hμ hz.1 hz.2 {j}
  exact measure_real_lt (measurableSet_le (measurable_rivalValue _ _) measurable_const)
    (fun x hx => (rivalValue_le i x (Fin.mk_le_mk.2 (Nat.zero_le _))).trans hx) h1 fun x hx =>
      ⟨(rivalValue_one_high hK hj hx).1, not_le.2 (rivalValue_one_high hK hj hx).2⟩

/-! ### Proposition 13.7 -/

/-- The payoff in a discriminatory auction in which all bids of the rivals are given by an
increasing function `φ` of their values, from bids `φ(z_1) ≥ ⋯ ≥ φ(z_K)`. -/
theorem common_bid_interim (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i)) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ioo 0 ω)) (hβφ : ∀ i, ∀ᵐ t ∂(μ i), ∀ k, (β i t).1 k = φ (t.1 k))
    (i : ι) (t : valueSet ω K) (a : BidVec K) {z : Fin K → ℝ} (hz : ∀ k, z k ∈ Set.Ioo 0 ω)
    (ha : ∀ k, a.1 k = φ (z k)) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) fun _ => valueBid).interim β i t a =
      ∑ l : Fin K, rivalCDF μ i (Fin.rev l) (z l) * (t.1 l - φ (z l)) := by
  have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (x j).1 k ∈ Set.Ioo 0 ω ∧
      (β j (x j)).1 k = φ ((x j).1 k) := by
    have h2 : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (β j (x j)).1 k = φ ((x j).1 k) := ae_all_iff.2 fun j =>
      (measurePreserving_eval μ j).quasiMeasurePreserving.ae (hβφ j)
    filter_upwards [ae_values hμ 0, h2] with x hx hx' j k
    exact ⟨(hx j k).1, hx' j k⟩
  have h3 : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalValue i (Fin.rev l) x ≠ z l := ae_all_iff.2 fun l =>
    measure_eq_zero_iff_ae_notMem.1 (rivalValue_atom hμ i (Fin.rev l) (z l))
  have h4 : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l := by
    filter_upwards [h1, h3] with x hx hx' l h
    have h5 := rivalBid_compare hφ (i := i) hx (Fin.rev l) (hz l)
    rw [ha] at h
    exact hx' l (le_antisymm (h5.2.1 h.le) (h5.1.1 h.ge))
  rw [claim_13_discriminatory_units μ (fun _ => measurable_valueBid) hβ i t a h4]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ha]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [h1, h4] with x hx hx'
  have h5 := rivalBid_compare hφ (i := i) hx (Fin.rev l) (hz l)
  refine propext ⟨fun h => h5.2.1 (le_of_lt h), fun h => lt_of_le_of_ne (h5.2.2 h) ?_⟩
  rw [← ha]
  exact hx' l

/-- Changing one member of a decreasing vector. -/
theorem antitone_update {t : Fin K → ℝ} (ht : Antitone t) {l : Fin K} {z : ℝ}
    (h1 : ∀ k, k < l → z ≤ t k) (h2 : ∀ k, l < k → t k ≤ z) : Antitone (Function.update t l z) := by
  intro k m hkm
  by_cases hk : k = l
  · subst hk
    rw [Function.update_self]
    by_cases hm : m = k
    · subst hm; rw [Function.update_self]
    · rw [Function.update_of_ne hm]
      exact h2 m (lt_of_le_of_ne hkm (Ne.symm hm))
  · rw [Function.update_of_ne hk]
    by_cases hm : m = l
    · subst hm
      rw [Function.update_self]
      exact h1 k (lt_of_le_of_ne hkm hk)
    · rw [Function.update_of_ne hm]
      exact ht hkm

/-- A vector whose member `l` is `s` and whose other members are `r`. -/
theorem update_mem_valueSet {l : Fin K} {r s : ℝ} (hr : 0 ≤ r ∧ r ≤ ω) (hs : 0 ≤ s ∧ s ≤ ω)
    (h1 : ∀ k, k < l → s ≤ r) (h2 : ∀ k, l < k → r ≤ s) :
    Function.update (fun _ => r) l s ∈ valueSet ω K :=
  ⟨antitone_update (fun _ _ _ => le_rfl) h1 h2, fun k => by
    by_cases hk : k = l
    · subst hk; rwa [Function.update_self]
    · rwa [Function.update_of_ne hk]⟩

/-- **Proposition 13.7** (Krishna, p. 200): every equilibrium of the discriminatory auction is
inefficient: with positive probability there is a way of breaking the ties that leads to an
inefficient allocation. There are at least two units and two bidders, values are independent across
bidders and have full support; bidders may be asymmetric, and equilibria need not be symmetric or
undominated. -/
theorem proposition_13_7 (hK : 2 ≤ K) (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑)))
    {β : ι → valueSet ω K → BidVec K} (hβ : ∀ i, Measurable (β i))
    (heq : ((discriminatory ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsBNE β) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∀ S, IsWinning (fun j => (β j (x j)).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S) := by
  intro heff
  obtain ⟨φ, hφ, hβφ⟩ := efficient_bids hμ heff
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hK0 : 0 < K := by omega
  set f : Fin K := ⟨0, hK0⟩ with hf
  set e : Fin K := ⟨K - 1, by omega⟩ with he
  have hfe : f ≠ e := fun h => by
    have := congrArg Fin.val h
    change 0 = K - 1 at this
    omega
  have hle : ∀ l : Fin K, f ≤ l ∧ l ≤ e := fun l =>
    ⟨Fin.mk_le_of_le_val (Nat.zero_le _), Fin.le_def.2 (by
      have := l.2
      change (l : ℕ) ≤ K - 1
      omega)⟩
  -- types whose bids are given by `φ` exist in every open set
  have hgood : ∀ U : Set (Fin K → ℝ), IsOpen U → (U ∩ valueSet ω K).Nonempty →
      ∃ t : valueSet ω K, t.1 ∈ U ∧ ∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ (β i t).1 k = φ (t.1 k) := by
    intro U hU hne
    by_contra h
    push Not at h
    refine (pos_of_isOpen (hμ i) hU hne).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hβφ i, ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ i).ae_mem_Ioo]
      with t ht1 ht2 htU
    obtain ⟨k, hk⟩ := h t htU
    exact hk (ht2.2 k) (ht1 k)
  have hω : 0 < ω := by
    obtain ⟨t, -, ht⟩ := hgood Set.univ isOpen_univ (by
      obtain ⟨t⟩ : Nonempty (valueSet ω K) := nonempty_of_isProbabilityMeasure (μ i)
      exact ⟨t.1, Set.mem_univ _, t.2⟩)
    exact (ht f).1.1.trans (ht f).1.2
  have hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z := fun z hz => by
    obtain ⟨t, ht1, ht2⟩ := hgood _ (isOpen_between 0 z) ⟨fun _ => z / 2, fun _ =>
      ⟨by linarith [hz.1], by linarith [hz.1]⟩, const_mem_valueSet (by linarith [hz.1])
        (by linarith [hz.1, hz.2])⟩
    have h1 := (β i t).2.2 f
    rw [(ht2 f).2] at h1
    exact h1.trans (hφ (ht2 f).1 hz (ht1 f).2).le
  -- a deviation for one unit
  have hdev : ∀ t : valueSet ω K, (∀ k, t.1 k ∈ Set.Ioo 0 ω ∧ (β i t).1 k = φ (t.1 k)) →
      ∀ (l : Fin K) (z : ℝ), z ∈ Set.Ioo 0 ω → Antitone (Function.update t.1 l z) →
        rivalCDF μ i (Fin.rev l) z * (t.1 l - φ z) ≤
          rivalCDF μ i (Fin.rev l) (t.1 l) * (t.1 l - φ (t.1 l)) := by
    intro t ht l z hz hanti
    have hz' : ∀ k, Function.update t.1 l z k ∈ Set.Ioo 0 ω := fun k => by
      by_cases hk : k = l
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact (ht k).1
    have h1 := heq i t ⟨fun k => φ (Function.update t.1 l z k), fun k m hkm =>
      hφ.monotoneOn (hz' m) (hz' k) (hanti hkm), fun k => hφ0 _ (hz' k)⟩
    rw [common_bid_interim hμ hβ hφ hβφ i t _ hz' fun _ => rfl,
      common_bid_interim hμ hβ hφ hβφ i t _ (fun k => (ht k).1) fun k => (ht k).2,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ (fun k => rivalCDF μ i (Fin.rev k) (t.1 k) * (t.1 k - φ (t.1 k)))
        (Finset.mem_univ l), Function.update_self] at h1
    have h2 : ∑ k ∈ Finset.univ.erase l, rivalCDF μ i (Fin.rev k) (Function.update t.1 l z k) *
        (t.1 k - φ (Function.update t.1 l z k)) = ∑ k ∈ Finset.univ.erase l,
          rivalCDF μ i (Fin.rev k) (t.1 k) * (t.1 k - φ (t.1 k)) :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    linarith
  have hopen : ∀ (l : Fin K) (a b c d : ℝ), IsOpen {x : Fin K → ℝ | x l ∈ Set.Ioo a b ∧
      ∀ k, k ≠ l → x k ∈ Set.Ioo c d} := fun l a b c d => by
    have : {x : Fin K → ℝ | x l ∈ Set.Ioo a b ∧ ∀ k, k ≠ l → x k ∈ Set.Ioo c d} =
        Set.univ.pi fun k => if k = l then Set.Ioo a b else Set.Ioo c d := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩ k
        split_ifs with hk
        · rw [hk]; exact h1
        · exact h2 k hk
      · intro h
        refine ⟨by simpa using h l, fun k hk => by simpa [hk] using h k⟩
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun k _ => by split_ifs <;> exact isOpen_Ioo
  have hd₀ : DenselyOptimal ω φ (rivalCDF μ i (Fin.rev f)) := by
    intro η hη a b ha hab hb
    have hm := lt_min hη ha
    have hm1 := min_le_left η a
    have hm2 := min_le_right η a
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hgood _ (hopen f a b 0 (min η a))
      ⟨Function.update (fun _ => min η a / 2) f ((a + b) / 2), ⟨by
        rw [Function.update_self]; constructor <;> linarith, fun k hk => by
          rw [Function.update_of_ne hk]; constructor <;> linarith⟩, update_mem_valueSet
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (fun k hk => absurd hk (not_lt.2 (hle k).1)) fun _ _ => by linarith⟩
    refine ⟨t.1 f, ht1, fun z hz => hdev t ht f z ⟨hη.trans hz.1, by linarith [hz.2]⟩ ?_⟩
    exact antitone_update t.2.1 (fun k hk => absurd hk (not_lt.2 (hle k).1)) fun k hk => by
      linarith [(ht2 k hk.ne').2, hz.1]
  have hd₁ : DenselyOptimal ω φ (rivalCDF μ i (Fin.rev e)) := by
    intro η hη a b ha hab hb
    have hm : max (ω - η) b < ω := max_lt (by linarith) hb
    have hm1 := le_max_left (ω - η) b
    have hm2 := le_max_right (ω - η) b
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hgood _ (hopen e a b (max (ω - η) b) ω)
      ⟨Function.update (fun _ => (max (ω - η) b + ω) / 2) e ((a + b) / 2), ⟨by
        rw [Function.update_self]; constructor <;> linarith, fun k hk => by
          rw [Function.update_of_ne hk]; constructor <;> linarith⟩, update_mem_valueSet
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (fun _ _ => by linarith) fun k hk => absurd hk (not_lt.2 (hle k).2)⟩
    refine ⟨t.1 e, ht1, fun z hz => hdev t ht e z ⟨hη.trans hz.1, by linarith [hz.2]⟩ ?_⟩
    exact antitone_update t.2.1 (fun k hk => by linarith [(ht2 k hk.ne).1, hz.2])
      fun k hk => absurd hk (not_lt.2 (hle k).2)
  have hlow : ∀ s ∈ Set.Ioo 0 ω, ∃ z ∈ Set.Ioo 0 ω, φ z < s := fun s hs => by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht1, ht2⟩ := hgood _ (isOpen_between 0 s) ⟨fun _ => s / 2, fun _ =>
      ⟨by linarith [hs.1], by linarith [hs.1]⟩, const_mem_valueSet (by linarith [hs.1])
        (by linarith [hs.1, hs.2])⟩
    have h1 := heq i t (flatBid K 0 le_rfl)
    rw [common_bid_interim hμ hβ hφ hβφ i t _ (fun k => (ht2 k).1) fun k => (ht2 k).2] at h1
    have h2 : 0 ≤ ((discriminatory ι K).privateGame (SignalStructure.indep μ)
        fun _ => valueBid).interim β i t (flatBid K 0 le_rfl) := by
      rw [interim_eq_integral discriminatory_isMeasurable μ (fun _ => measurable_valueBid) hβ]
      refine integral_nonneg fun x => ?_
      rw [Pi.zero_apply, discriminatory_payoff_eq]
      refine le_tieAverage fun S _ => totalValue_nonneg (fun k => ?_) _
      rw [bidsWith_self]
      exact sub_nonneg.2 (t.2.2 k).1
    have h3 : ∑ l : Fin K, rivalCDF μ i (Fin.rev l) (t.1 l) * (t.1 l - φ (t.1 l)) < 0 :=
      Finset.sum_neg (fun l _ => mul_neg_of_pos_of_neg (rivalCDF_pos hμ i _ (ht2 l).1)
        (sub_neg.2 ((ht1 l).2.trans_le (hcon _ (ht2 l).1)))) ⟨f, Finset.mem_univ _⟩
    linarith
  have hcont := fun k => continuous_cdf (measurable_rivalValue (K := K) (ω := ω) i k)
    (rivalValue_atom hμ i k)
  obtain ⟨c, hc⟩ := common_bid_proportional hφ.monotoneOn hφ0 hlow (hcont _) (hcont _)
    (rivalCDF_monotone _ _) (fun z hz => rivalCDF_pos hμ i _ hz)
      (fun z hz => rivalCDF_pos hμ i _ hz) hd₀ hd₁
  -- the constant is one
  have hone : ∀ k, rivalCDF μ i k ω = 1 := fun k => by
    have h1 : {x : ι → valueSet ω K | rivalValue i k x ≤ ω} = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        obtain ⟨c, hc⟩ := exists_orderStat_eq (by omega)
          ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
            fun c : {j // j ≠ i} × Fin K => (valueBid (x c.1)).1 c.2
        exact hc.trans_le ((x c.1).2.2 c.2).2
    rw [rivalCDF, h1, probReal_univ]
  have hc1 : c = 1 := by
    have h1 : Set.EqOn (rivalCDF μ i (Fin.rev f)) (fun s => c * rivalCDF μ i (Fin.rev e) s)
        (closure (Set.Ioo 0 ω)) :=
      Set.EqOn.closure hc (hcont _) (continuous_const.mul (hcont _))
    rw [closure_Ioo hω.ne] at h1
    have h2 := h1 (Set.right_mem_Icc.2 hω.le)
    change rivalCDF μ i (Fin.rev f) ω = c * rivalCDF μ i (Fin.rev e) ω at h2
    rw [hone, hone, mul_one] at h2
    exact h2.symm
  have hmid : ω / 2 ∈ Set.Ioo 0 ω := ⟨by linarith, by linarith⟩
  have h1 := hc _ hmid
  have h2 := rivalCDF_lt hK hμ i hmid
  have h3 : Fin.rev f = ⟨K - 1, by omega⟩ := Fin.ext ((Fin.val_rev f).trans (by
    change K - (0 + 1) = K - 1; rfl))
  have h4 : Fin.rev e = ⟨0, by omega⟩ := Fin.ext ((Fin.val_rev e).trans (by
    change K - (K - 1 + 1) = 0; omega))
  rw [h3, h4, hc1, one_mul] at h1
  exact h2.ne' h1

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# First-order conditions in the discriminatory auction

Krishna, *Auction Theory*, §13.5 (pp. 197-200), for two units, any number of bidders, and any
equilibrium. `C_1 ≥ C_2` are the two highest competing bids, and `H_1`, `H_2` their distribution
functions, which are assumed to have no mass points.

* `equation_13_8`, `equation_13_9`: the first-order conditions if `b_1 > b_2`;
  `equation_13_10`: the first-order condition if `b_1 = b_2`. `claim_13_flat_direction`: in this
  case the bidder would like to lower the first bid and to raise the second one.
* `claim_13_separable`: if `b_1 > b_2` the bids are separable in the values, provided that the
  first-order conditions determine the bids.
* `claim_13_isobid`: value pairs with the same flat bid `b` are on a line with the slope
  `- h_2(b) / h_1(b)`; `claim_13_isobid_printed_false`: the slope is not `- h_1(b) / h_2(b)`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec 2}
  {β : ∀ i, X i → BidVec 2}

/-- The distribution function of the higher (`k = 0`) and of the lower (`k = 1`) of the two
competing bids that bidder `i` faces: `H_1` and `H_2` in the book. -/
noncomputable def competingCDF (β : ∀ i, X i → BidVec 2) (i : ι) (k : Fin 2) (z : ℝ) : ℝ :=
  (Measure.pi μ).real {x | rivalBid β i k x ≤ z}

omit [Nontrivial ι] [∀ i, MeasurableSingletonClass (X i)] in
/-- **p. 197** (Krishna): "since `β_1(x) ≥ β_2(x)` for all `x`, the distribution `H_1`
stochastically dominates the distribution `H_2`." -/
theorem claim_13_stochastic_dominance [Nontrivial ι] (i : ι) (z : ℝ) :
    competingCDF μ β i 0 z ≤ competingCDF μ β i 1 z :=
  measureReal_mono fun _ hx => (competing_antitone _ i (Fin.zero_le 1)).trans hx

variable {μ}

/-- The expected payoff in the form (13.7), if the competing bids have no mass points. -/
theorem interim_of_noAtoms (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i)) {i : ι}
    (hatom : ∀ k z, Measure.pi μ {x | rivalBid β i k x = z} = 0) (t : X i) (a : BidVec 2) :
    ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val).interim β i t a =
      competingCDF μ β i 1 (a.1 0) * ((val i t).1 0 - a.1 0) +
        competingCDF μ β i 0 (a.1 1) * ((val i t).1 1 - a.1 1) := by
  have h := equation_13_7 μ hval hβ i t a (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hatom 0 (a.1 1)),
      measure_eq_zero_iff_ae_notMem.1 (hatom 1 (a.1 0))] with x h1 h2
    exact ⟨h1, h2⟩)
  exact h.1.trans h.2

variable (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
  (heq : ((discriminatory ι 2).privateGame (SignalStructure.indep μ) val).IsBNE β) {i : ι}
  (hatom : ∀ k z, Measure.pi μ {x | rivalBid β i k x = z} = 0) (t : X i)

include hval hβ heq hatom

/-- No pair of bids `b₁ ≥ b₂ ≥ 0` is better than the equilibrium bids. -/
theorem interim_optimal {b₁ b₂ : ℝ} (h12 : b₂ ≤ b₁) (h2 : 0 ≤ b₂) :
    competingCDF μ β i 1 b₁ * ((val i t).1 0 - b₁) +
        competingCDF μ β i 0 b₂ * ((val i t).1 1 - b₂) ≤
      competingCDF μ β i 1 ((β i t).1 0) * ((val i t).1 0 - (β i t).1 0) +
        competingCDF μ β i 0 ((β i t).1 1) * ((val i t).1 1 - (β i t).1 1) := by
  have h := heq i t (pairBid b₁ b₂ h12 h2)
  rw [interim_of_noAtoms hval hβ hatom, interim_of_noAtoms hval hβ hatom] at h
  exact h

omit hval hβ heq hatom [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [∀ i, MeasurableSingletonClass (X i)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The derivative of `H(z) (x - z)`. -/
theorem hasDerivAt_bidValue {H : ℝ → ℝ} {h b : ℝ} (hH : HasDerivAt H h b) (x : ℝ) :
    HasDerivAt (fun z => H z * (x - z)) (h * (x - b) - H b) b := by
  refine (hH.mul ((hasDerivAt_const b x).sub (hasDerivAt_id b))).congr_deriv ?_
  simp only [Pi.sub_apply, id]
  ring

/-- **(13.8)** (Krishna, p. 197): in an equilibrium of the discriminatory auction with two units, if
`b_1 > b_2` and `H_2` has the derivative `h₂` at `b_1`, then `h_2(b_1) (x_1 - b_1) = H_2(b_1)`. -/
theorem equation_13_8 (hslope : (β i t).1 1 < (β i t).1 0) {h₂ : ℝ}
    (hd : HasDerivAt (competingCDF μ β i 1) h₂ ((β i t).1 0)) :
    h₂ * ((val i t).1 0 - (β i t).1 0) = competingCDF μ β i 1 ((β i t).1 0) := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 1 z * ((val i t).1 0 - z)) ((β i t).1 0) := by
    filter_upwards [lt_mem_nhds hslope] with z hz
    have := interim_optimal hval hβ heq hatom t hz.le ((β i t).2.2 1)
    linarith
  linarith [h1.hasDerivAt_eq_zero (hasDerivAt_bidValue hd _)]

/-- **(13.9)** (Krishna, p. 197): in an equilibrium of the discriminatory auction with two units, if
`b_1 > b_2 > 0` and `H_1` has the derivative `h₁` at `b_2`, then
`h_1(b_2) (x_2 - b_2) = H_1(b_2)`. -/
theorem equation_13_9 (hslope : (β i t).1 1 < (β i t).1 0) (hpos : 0 < (β i t).1 1) {h₁ : ℝ}
    (hd : HasDerivAt (competingCDF μ β i 0) h₁ ((β i t).1 1)) :
    h₁ * ((val i t).1 1 - (β i t).1 1) = competingCDF μ β i 0 ((β i t).1 1) := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 0 z * ((val i t).1 1 - z)) ((β i t).1 1) := by
    filter_upwards [gt_mem_nhds hslope, lt_mem_nhds hpos] with z hz hz0
    have := interim_optimal hval hβ heq hatom t (le_of_lt hz) hz0.le
    linarith
  linarith [h1.hasDerivAt_eq_zero (hasDerivAt_bidValue hd _)]

/-- **(13.10)** (Krishna, p. 197): if the bidder submits a flat demand `b_1 = b_2 = b > 0`, then
`h_2(b) (x_1 - b) + h_1(b) (x_2 - b) = H_2(b) + H_1(b)`. -/
theorem equation_13_10 {b : ℝ} (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b) (hpos : 0 < b)
    {h₁ h₂ : ℝ} (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    h₂ * ((val i t).1 0 - b) + h₁ * ((val i t).1 1 - b) =
      competingCDF μ β i 1 b + competingCDF μ β i 0 b := by
  have h1 : IsLocalMax (fun z => competingCDF μ β i 1 z * ((val i t).1 0 - z) +
      competingCDF μ β i 0 z * ((val i t).1 1 - z)) b := by
    filter_upwards [lt_mem_nhds hpos] with z hz0
    have := interim_optimal hval hβ heq hatom t (le_refl z) (le_of_lt hz0)
    rwa [hflat.1, hflat.2] at this
  linarith [h1.hasDerivAt_eq_zero
    ((hasDerivAt_bidValue hd₂ ((val i t).1 0)).add (hasDerivAt_bidValue hd₁ ((val i t).1 1)))]

/-- When the constraint `b_1 ≥ b_2` binds (Krishna, p. 197), the bidder would gain by lowering only
the first bid or by raising only the second one:
`h_2(b) (x_1 - b) ≤ H_2(b)` and `h_1(b) (x_2 - b) ≥ H_1(b)`. -/
theorem claim_13_flat_direction {b : ℝ} (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b) (hpos : 0 < b)
    {h₁ h₂ : ℝ} (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    h₂ * ((val i t).1 0 - b) ≤ competingCDF μ β i 1 b ∧
      competingCDF μ β i 0 b ≤ h₁ * ((val i t).1 1 - b) := by
  have h10 := equation_13_10 hval hβ heq hatom t hflat hpos hd₁ hd₂
  have h1 : h₂ * ((val i t).1 0 - b) ≤ competingCDF μ β i 1 b := by
    have h2 := (hasDerivAt_bidValue hd₂ ((val i t).1 0)).hasDerivWithinAt (s := Set.Ioi b)
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1 h2
    have h4 := le_of_tendsto h3 (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h5 := interim_optimal hval hβ heq hatom t (le_of_lt hz) hpos.le
      rw [hflat.1, hflat.2] at h5
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (le_of_lt hz)))
    linarith
  exact ⟨h1, by linarith⟩

/-- **p. 197** (Krishna): "whenever `b_1 > b_2`, the bids are completely separable in the values:
`β_1` does not depend on `x_2` and `β_2` does not depend on `x_1`". This is deduced from the
first-order conditions, and so it needs the assumption that for a given value each of these
conditions has at most one solution. -/
theorem claim_13_separable {h : Fin 2 → ℝ → ℝ}
    (hd : ∀ k, ∀ z > 0, HasDerivAt (competingCDF μ β i k) (h k z) z)
    (huniq : ∀ k x, ∀ z > 0, ∀ z' > 0, h k z * (x - z) = competingCDF μ β i k z →
      h k z' * (x - z') = competingCDF μ β i k z' → z = z')
    (t' : X i) (hs : (β i t).1 1 < (β i t).1 0) (hs' : (β i t').1 1 < (β i t').1 0) :
    ((val i t).1 0 = (val i t').1 0 → (β i t).1 0 = (β i t').1 0) ∧
      (0 < (β i t).1 1 → 0 < (β i t').1 1 → (val i t).1 1 = (val i t').1 1 →
        (β i t).1 1 = (β i t').1 1) := by
  have hp := ((β i t).2.2 1).trans_lt hs
  have hp' := ((β i t').2.2 1).trans_lt hs'
  refine ⟨fun hx => ?_, fun h0 h0' hx => ?_⟩
  · have h1 := equation_13_8 hval hβ heq hatom t hs (hd 1 _ hp)
    have h2 := equation_13_8 hval hβ heq hatom t' hs' (hd 1 _ hp')
    rw [← hx] at h2
    exact huniq 1 _ _ hp _ hp' h1 h2
  · have h1 := equation_13_9 hval hβ heq hatom t hs h0 (hd 0 _ h0)
    have h2 := equation_13_9 hval hβ heq hatom t' hs' h0' (hd 0 _ h0')
    rw [← hx] at h2
    exact huniq 0 _ _ h0 _ h0' h1 h2

/-- **p. 200** (Krishna), corrected: the value pairs `(x_1, x_2)` for which the same flat demand
`b > 0` is submitted lie on a line with the slope `- h_2(b) / h_1(b)`, if `x_1` is measured on the
horizontal axis as in Figure 13.5. -/
theorem claim_13_isobid {b : ℝ} (hpos : 0 < b) (hflat : (β i t).1 0 = b ∧ (β i t).1 1 = b)
    (t' : X i) (hflat' : (β i t').1 0 = b ∧ (β i t').1 1 = b) {h₁ h₂ : ℝ} (hh : h₁ ≠ 0)
    (hd₁ : HasDerivAt (competingCDF μ β i 0) h₁ b)
    (hd₂ : HasDerivAt (competingCDF μ β i 1) h₂ b) :
    (val i t').1 1 - (val i t).1 1 = -(h₂ / h₁) * ((val i t').1 0 - (val i t).1 0) := by
  have h1 := equation_13_10 hval hβ heq hatom t hflat hpos hd₁ hd₂
  have h2 := equation_13_10 hval hβ heq hatom t' hflat' hpos hd₁ hd₂
  field_simp
  linarith

omit hval hβ heq hatom [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] in
/-- **p. 200** (Krishna), as printed: "as indicated by (13.10), the iso-bid lines have slope
`- h_1(b) / h_2(b)`". This does not follow from (13.10): for `h_1(b) = 2`, `h_2(b) = 1` the
solutions of (13.10) do not lie on lines with this slope. (With `x_2` on the horizontal axis the
slope would be as printed.) -/
theorem claim_13_isobid_printed_false : ∃ h₁ h₂ H₁ H₂ b x₁ x₂ z₁ z₂ : ℝ,
    0 < h₁ ∧ 0 < h₂ ∧ 0 < H₁ ∧ H₁ < H₂ ∧ H₂ < 1 ∧ 0 < b ∧ b < x₂ ∧ x₂ < x₁ ∧ b < z₂ ∧ z₂ < z₁ ∧
      h₂ * (x₁ - b) + h₁ * (x₂ - b) = H₂ + H₁ ∧ h₂ * (z₁ - b) + h₁ * (z₂ - b) = H₂ + H₁ ∧
        z₂ - x₂ ≠ -(h₁ / h₂) * (z₁ - x₁) :=
  ⟨2, 1, 1 / 4, 1 / 2, 1 / 8, 1 / 8 + 7 / 20, 1 / 8 + 1 / 5, 1 / 8 + 9 / 20, 1 / 8 + 3 / 20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Best bids against a distribution of competing bids

Analytic tools for Krishna, *Auction Theory*, §13.5.1 (pp. 197-199).

`G` is the distribution function of the bid to be defeated for a unit. It is continuous, `G(0) = 0`,
and `G(z) > 0` for `z > 0`. The bid `b` is a best bid for a unit with the value `x` if it maximizes
`G(b) (x - b)`, without regard to the bids for other units. Such a bid need not be unique, and `G`
need not have a density. `topBid G x` and `lowBid G x` are the highest and the lowest best bid, and
`bestValue G x` is the maximum.

* `IsBestBid.lt_of_lt`, `IsBestBid.lt_of_gt`: single crossing. `IsBestBid.mono`: higher values have
  higher best bids.
* `tendsto_right`, `tendsto_left`: one-sided limits of best bids.
* `bestValue_hasDerivWithinAt`: the right derivative of `bestValue G` at `x` is `G (topBid G x)`.
-/

namespace Krishna.MultiunitPrivate

/-- `b` maximizes `G(b) (x - b)` over all bids `b ≥ 0`. -/
def IsBestBid (G : ℝ → ℝ) (x b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ b', 0 ≤ b' → G b' * (x - b') ≤ G b * (x - b)

/-- The properties of the distribution function of a nonnegative random variable without mass points
and with positive probability near zero. -/
structure IsBidCDF (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  mono : Monotone G
  zero : G 0 = 0
  pos : ∀ z, 0 < z → 0 < G z
  le_one : ∀ z, G z ≤ 1

/-- An instance: the uniform distribution on `[0, 1]`. -/
theorem isBidCDF_uniform : IsBidCDF fun z => max 0 (min z 1) where
  cont := by fun_prop
  mono := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  zero := by norm_num
  pos := fun _ hz => lt_max_of_lt_right (lt_min hz one_pos)
  le_one := fun _ => max_le zero_le_one (min_le_right _ _)

variable {G : ℝ → ℝ} (hG : IsBidCDF G) {x y b c : ℝ}

/-- The greatest best bid. -/
noncomputable def topBid (G : ℝ → ℝ) (x : ℝ) : ℝ := sSup {b | IsBestBid G x b}

/-- The least best bid. -/
noncomputable def lowBid (G : ℝ → ℝ) (x : ℝ) : ℝ := sInf {b | IsBestBid G x b}

/-- The maximum of `G(b) (x - b)`. -/
noncomputable def bestValue (G : ℝ → ℝ) (x : ℝ) : ℝ := G (topBid G x) * (x - topBid G x)

include hG

theorem IsBidCDF.nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ G z := hG.zero.symm.trans_le (hG.mono hz)

/-- A best bid for a positive value `x` is between `0` and `x` and gives a positive payoff. -/
theorem IsBestBid.pos (h : IsBestBid G x b) (hx : 0 < x) :
    0 < b ∧ b < x ∧ 0 < G b ∧ 0 < G b * (x - b) := by
  have h1 : 0 < G b * (x - b) := lt_of_lt_of_le (mul_pos (hG.pos (x / 2) (by linarith))
    (by linarith : 0 < x - x / 2)) (h.2 _ (by linarith))
  have hb : 0 < b := by
    rcases h.1.eq_or_lt with h2 | h2
    · rw [← h2, hG.zero, zero_mul] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h2
  have h3 := hG.pos b hb
  exact ⟨hb, sub_pos.1 ((pos_iff_pos_of_mul_pos h1).1 h3), h3, h1⟩

/-- For a value below `x`, a best bid for `x` is better than all higher bids. -/
theorem IsBestBid.lt_of_lt (h : IsBestBid G x b) (hx : 0 < x) (hy : y < x) (hc : b < c) :
    G c * (y - c) < G b * (y - b) := by
  have h1 := h.2 c (h.1.trans hc.le)
  have h2 := hG.mono hc.le
  have h3 := (h.pos hG hx).2.2.1
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_lt_mul_of_pos_left (by linarith) h3
  · nlinarith

/-- For a value above `x`, a best bid for `x` is better than all lower bids. -/
theorem IsBestBid.lt_of_gt (h : IsBestBid G x b) (hx : 0 < x) (hy : x < y) (hc0 : 0 ≤ c)
    (hc : c < b) : G c * (y - c) < G b * (y - b) := by
  have h1 := h.2 c hc0
  have h2 := hG.mono hc.le
  have h3 := (h.pos hG hx).2.2.1
  rcases h2.eq_or_lt with h4 | h4
  · rw [h4] at h1
    have := mul_lt_mul_of_pos_left (by linarith : x - b < x - c) h3
    linarith
  · nlinarith

/-- Best bids increase with the value. -/
theorem IsBestBid.mono (h : IsBestBid G x b) (h' : IsBestBid G y c) (hx : 0 < x) (hxy : x < y) :
    b ≤ c := not_lt.1 fun hlt => absurd (h'.2 b h.1) (not_le.2 (h.lt_of_gt hG hx hxy h'.1 hlt))

theorem isBestBid_isCompact (hx : 0 < x) : IsCompact {b | IsBestBid G x b} := by
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc 0 x) ?_ fun b hb =>
    ⟨hb.1, (hb.pos hG hx).2.1.le⟩
  have : {b | IsBestBid G x b} =
      Set.Ici 0 ∩ ⋂ b', {b | 0 ≤ b' → G b' * (x - b') ≤ G b * (x - b)} := by
    ext b; simp [IsBestBid]
  rw [this]
  refine isClosed_Ici.inter (isClosed_iInter fun b' => ?_)
  by_cases hb' : 0 ≤ b'
  · simp only [hb', true_imp_iff]
    exact isClosed_le continuous_const (hG.cont.mul (continuous_const.sub continuous_id))
  · simp [hb']

theorem exists_bestBid (hx : 0 < x) : ∃ b, IsBestBid G x b := by
  have h1 : ContinuousOn (fun b => G b * (x - b)) (Set.Icc 0 x) :=
    (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hx.le) h1
  refine ⟨b, hb.1, fun b' hb' => ?_⟩
  rcases le_or_gt b' x with h | h
  · exact hmax ⟨hb', h⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ hb') (by linarith)).trans
      (mul_nonneg (hG.nonneg _ hb.1) (sub_nonneg.2 hb.2))

theorem topBid_spec (hx : 0 < x) : IsBestBid G x (topBid G x) ∧
    ∀ b, IsBestBid G x b → b ≤ topBid G x := by
  have h := (isBestBid_isCompact hG hx).isGreatest_sSup (exists_bestBid hG hx)
  exact ⟨h.1, fun b hb => h.2 hb⟩

theorem lowBid_spec (hx : 0 < x) : IsBestBid G x (lowBid G x) ∧
    ∀ b, IsBestBid G x b → lowBid G x ≤ b := by
  have h := (isBestBid_isCompact hG hx).isLeast_sInf (exists_bestBid hG hx)
  exact ⟨h.1, fun b hb => h.2 hb⟩

theorem lowBid_le_topBid (hx : 0 < x) : lowBid G x ≤ topBid G x :=
  (lowBid_spec hG hx).2 _ (topBid_spec hG hx).1

theorem IsBestBid.value (h : IsBestBid G x b) (hx : 0 < x) : G b * (x - b) = bestValue G x :=
  le_antisymm ((topBid_spec hG hx).1.2 b h.1) (h.2 _ (topBid_spec hG hx).1.1)

theorem bestValue_pos (hx : 0 < x) : 0 < bestValue G x :=
  ((topBid_spec hG hx).1.pos hG hx).2.2.2

/-- `bestValue G` is convex: a best bid for `x` gives a lower bound for the other values. -/
theorem IsBestBid.value_le (h : IsBestBid G x b) (hx : 0 < x) (hy : 0 < y) :
    bestValue G x + G b * (y - x) ≤ bestValue G y := by
  have h1 := (topBid_spec hG hy).1.2 b h.1
  rw [← h.value hG hx]
  change _ ≤ G (topBid G y) * (y - topBid G y)
  linarith

/-! ### One-sided limits -/

/-- From the right, best bids converge to the greatest best bid. -/
theorem tendsto_right (hx : 0 < x) {q : ℝ → ℝ} (hq : ∀ y, x < y → IsBestBid G y (q y)) :
    Filter.Tendsto q (nhdsWithin x (Set.Ioi x)) (nhds (topBid G x)) := by
  have ht := topBid_spec hG hx
  set u := topBid G x with hu
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlow : ∀ y, x < y → u ≤ q y := fun y hy => ht.1.mono hG (hq y hy) hx hy
  have hub : ∀ y, x < y → q y < y := fun y hy => ((hq y hy).pos hG (hx.trans hy)).2.1
  -- there is a gap between the maximum and the payoffs from bids above `u + ε`
  obtain ⟨m, hm, hgap⟩ : ∃ m < bestValue G x, ∀ b ∈ Set.Icc (u + ε) (x + 1),
      G b * (x - b) ≤ m := by
    rcases Set.eq_empty_or_nonempty (Set.Icc (u + ε) (x + 1)) with h | h
    · exact ⟨bestValue G x - 1, by linarith, fun b hb => by rw [h] at hb; exact absurd hb id⟩
    · obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn h
        (f := fun b => G b * (x - b))
        (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
      refine ⟨G b * (x - b), ?_, fun b' hb' => hmax hb'⟩
      have hb0 : 0 ≤ b := ht.1.1.trans (by linarith [hb.1])
      refine lt_of_le_of_ne (ht.1.2 b hb0) fun heq => ?_
      have : IsBestBid G x b := ⟨hb0, fun b' hb' => (ht.1.2 b' hb').trans heq.ge⟩
      linarith [ht.2 b this, hb.1]
  have hδ : 0 < min 1 (bestValue G x - m) := lt_min one_pos (sub_pos.2 hm)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ)] with y hy
  have h1 := min_le_left 1 (bestValue G x - m)
  have h2 := min_le_right 1 (bestValue G x - m)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hlow y hy.1))]
  by_contra hcon
  have h3 := hgap (q y) ⟨by linarith, by linarith [hub y hy.1, hy.2]⟩
  have h4 := (hq y hy.1).value hG (hx.trans hy.1)
  have h5 := ht.1.value_le hG hx (hx.trans hy.1)
  have h6 : 0 ≤ G u * (y - x) := mul_nonneg (hG.nonneg _ ht.1.1) (by linarith [hy.1])
  have h7 : G (q y) * (y - x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_right (hG.le_one (q y)) (by linarith [hy.1] : 0 ≤ y - x)
    linarith
  linarith [hy.2]

/-- From the left, best bids converge to the least best bid. -/
theorem tendsto_left (hx : 0 < x) {q : ℝ → ℝ} (hq : ∀ y, 0 < y → y < x → IsBestBid G y (q y)) :
    Filter.Tendsto q (nhdsWithin x (Set.Iio x)) (nhds (lowBid G x)) := by
  have ht := lowBid_spec hG hx
  set u := lowBid G x with hu
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hup : ∀ y, 0 < y → y < x → q y ≤ u := fun y hy0 hy => (hq y hy0 hy).mono hG ht.1 hy0 hy
  obtain ⟨m, hm, hgap⟩ : ∃ m < bestValue G x, ∀ b ∈ Set.Icc 0 (u - ε), G b * (x - b) ≤ m := by
    rcases Set.eq_empty_or_nonempty (Set.Icc 0 (u - ε)) with h | h
    · exact ⟨bestValue G x - 1, by linarith, fun b hb => by rw [h] at hb; exact absurd hb id⟩
    · obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn h
        (f := fun b => G b * (x - b))
        (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
      refine ⟨G b * (x - b), ?_, fun b' hb' => hmax hb'⟩
      rw [← ht.1.value hG hx]
      refine lt_of_le_of_ne (ht.1.2 b hb.1) fun heq => ?_
      have : IsBestBid G x b := ⟨hb.1, fun b' hb' => (ht.1.2 b' hb').trans heq.ge⟩
      linarith [ht.2 b this, hb.2]
  have hδ : 0 < min x (bestValue G x - m) := lt_min hx (sub_pos.2 hm)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x hδ)] with y hy
  have h1 := min_le_left x (bestValue G x - m)
  have h2 := min_le_right x (bestValue G x - m)
  have hy0 : 0 < y := by linarith [hy.1]
  have hb := hq y hy0 hy.2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hup y hy0 hy.2))]
  by_contra hcon
  have h3 := hgap (q y) ⟨hb.1, by linarith⟩
  have h4 := hb.value hG hy0
  have h5 := ht.1.value_le hG hx hy0
  have h6 : G u * (x - y) ≤ x - y := by
    have := mul_le_mul_of_nonneg_right (hG.le_one u) (by linarith [hy.2] : 0 ≤ x - y)
    linarith
  have h7 : G (q y) * (y - q y) ≤ G (q y) * (x - q y) :=
    mul_le_mul_of_nonneg_left (by linarith [hy.2]) (hG.nonneg _ hb.1)
  linarith [hy.1]

/-! ### The maximal payoff -/

theorem bestValue_lipschitz (hx : 0 < x) (hy : 0 < y) :
    |bestValue G y - bestValue G x| ≤ |y - x| := by
  have h1 := (topBid_spec hG hx).1.value_le hG hx hy
  have h2 := (topBid_spec hG hy).1.value_le hG hy hx
  have g1 := hG.nonneg _ (topBid_spec hG hx).1.1
  have g2 := hG.nonneg _ (topBid_spec hG hy).1.1
  have l1 := hG.le_one (topBid G x)
  have l2 := hG.le_one (topBid G y)
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem bestValue_continuousOn : ContinuousOn (bestValue G) (Set.Ioi 0) := by
  intro x hx
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε, hε, fun {y} hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (bestValue_lipschitz hG hx hy).trans_lt hxy

/-- The envelope theorem: the right derivative of the maximal payoff at `x` is the probability of
winning with the greatest best bid. -/
theorem bestValue_hasDerivWithinAt (hx : 0 < x) :
    HasDerivWithinAt (bestValue G) (G (topBid G x)) (Set.Ici x) x := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope'
    (Set.notMem_Ioi.2 le_rfl)]
  have h1 := tendsto_right hG hx (q := topBid G) fun y hy => (topBid_spec hG (hx.trans hy)).1
  have h2 := (hG.cont.tendsto (topBid G x)).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.2 hy
    rw [slope_def_field, le_div_iff₀ hy']
    linarith [(topBid_spec hG hx).1.value_le hG hx (hx.trans hy)]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.2 hy
    rw [slope_def_field, div_le_iff₀ hy']
    have := (topBid_spec hG (hx.trans hy)).1.value_le hG (hx.trans hy) hx
    change _ ≤ G (topBid G y) * _
    linarith

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bids on the second unit are more aggressive

Krishna, *Auction Theory*, §13.5.1 (p. 198). `F₁` and `F₂` are the distribution functions of the
values of the two units, `H₁` and `H₂` those of the bids. The bid for the first unit has to defeat
the lower competing bid (`H₂`), the bid for the second unit the higher one (`H₁`).

* `reverseHazard_strictMonoOn`: dominance in terms of the reverse hazard rate makes `F₁/F₂` strictly
  increasing.
* `aggression_weak`, `aggression_core`: under inequalities which hold in an equilibrium, every best
  bid for a first unit of value `x` is lower than every best bid for a second unit of value `x`.
* `claim_13_second_unit_aggressive`: the case in which the constraint `b_1 ≥ b_2` is neglected. The
  book refers to Proposition 4.4; the proof here needs neither differentiable nor monotone
  strategies.
* `claim_13_multiuse_reverse_hazard`: the condition holds in the multiuse model.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Filter Topology

variable {ω : ℝ} {F₁ F₂ f₁ f₂ H₁ H₂ : ℝ → ℝ}

/-- The dominance of `F₁` over `F₂` in terms of the reverse hazard rate (Krishna, p. 198):
`f_1(x)/F_1(x) > f_2(x)/F_2(x)` for `0 < x < ω`, for distribution functions on `[0, ω]` with the
densities `f₁` and `f₂`. -/
structure ReverseHazardDominates (ω : ℝ) (F₁ F₂ f₁ f₂ : ℝ → ℝ) : Prop where
  deriv₁ : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F₁ (f₁ x) x
  deriv₂ : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F₂ (f₂ x) x
  cont₁ : ContinuousWithinAt F₁ (Set.Iic ω) ω
  cont₂ : ContinuousWithinAt F₂ (Set.Iic ω) ω
  pos₁ : ∀ x ∈ Set.Ioc 0 ω, 0 < F₁ x
  pos₂ : ∀ x ∈ Set.Ioc 0 ω, 0 < F₂ x
  top₁ : F₁ ω = 1
  top₂ : F₂ ω = 1
  dom : ∀ x ∈ Set.Ioo 0 ω, f₂ x / F₂ x < f₁ x / F₁ x

/-- `F₁/F₂` is strictly increasing. -/
theorem reverseHazard_strictMonoOn (h : ReverseHazardDominates ω F₁ F₂ f₁ f₂) :
    StrictMonoOn (fun x => F₁ x / F₂ x) (Set.Ioc 0 ω) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ω) ?_ ?_
  · intro x hx
    rcases hx.2.eq_or_lt with h1 | h1
    · subst h1
      exact (h.cont₁.div h.cont₂ (h.pos₂ _ hx).ne').mono fun y hy => hy.2
    · exact ((h.deriv₁ x ⟨hx.1, h1⟩).continuousAt.div (h.deriv₂ x ⟨hx.1, h1⟩).continuousAt
        (h.pos₂ _ hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have p1 := h.pos₁ x ⟨hx.1, hx.2.le⟩
    have p2 := h.pos₂ x ⟨hx.1, hx.2.le⟩
    have hd := (h.deriv₁ x hx).div (h.deriv₂ x hx) p2.ne'
    have h3 := h.dom x hx
    rw [div_lt_div_iff₀ p2 p1] at h3
    change 0 < deriv (F₁ / F₂) x
    rw [hd.deriv]
    exact div_pos (by linarith) (by positivity)

/-! ### The comparison -/

variable (h₁ : IsBidCDF H₁) (h₂ : IsBidCDF H₂)

include h₁ h₂

/-- If the greatest best bid for the second unit is at most the one for the first unit at all values
in `[x, y)`, then the ratio of the maximal payoffs from the two units does not increase. -/
theorem bestValue_ratio_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ z ∈ Set.Ico x y, topBid H₁ z ≤ topBid H₂ z) :
    bestValue H₁ y / bestValue H₂ y ≤ bestValue H₁ x / bestValue H₂ x := by
  have hsub : Set.Icc x y ⊆ Set.Ioi 0 := fun z hz => hx.trans_le hz.1
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun z => bestValue H₁ z / bestValue H₂ z)
    (f' := fun z => (H₁ (topBid H₁ z) * bestValue H₂ z - bestValue H₁ z * H₂ (topBid H₂ z)) /
      bestValue H₂ z ^ 2)
    (B := fun _ => bestValue H₁ x / bestValue H₂ x) (B' := fun _ => 0)
    (((bestValue_continuousOn h₁).mono hsub).div ((bestValue_continuousOn h₂).mono hsub)
      fun z hz => (bestValue_pos h₂ (hsub hz)).ne')
    (fun z hz => ?_) le_rfl continuousOn_const (fun z _ => hasDerivWithinAt_const _ _ _)
    (fun z hz => ?_) ⟨hxy, le_rfl⟩
  · have hz0 : 0 < z := hx.trans_le hz.1
    exact (bestValue_hasDerivWithinAt h₁ hz0).div (bestValue_hasDerivWithinAt h₂ hz0)
      (bestValue_pos h₂ hz0).ne'
  · have hz0 : 0 < z := hx.trans_le hz.1
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h3 := h z hz
    have h4 := (((topBid_spec h₁ hz0).1.pos h₁ hz0).2.2.1)
    have h5 := (((topBid_spec h₂ hz0).1.pos h₂ hz0).2.2.1)
    change H₁ (topBid H₁ z) * (H₂ (topBid H₂ z) * (z - topBid H₂ z)) -
      H₁ (topBid H₁ z) * (z - topBid H₁ z) * H₂ (topBid H₂ z) ≤ 0
    have h6 := mul_nonneg (mul_pos h4 h5).le (sub_nonneg.2 h3)
    linarith

/-- The weak form of the comparison: the greatest best bid for the first unit is at most the least
best bid for the second unit. If they are equal at `x`, then the distribution functions of the bids
and of the values agree there. -/
theorem aggression_weak (hR : StrictMonoOn (fun x => F₁ x / F₂ x) (Set.Ioc 0 ω))
    (hF₁ : F₁ ω = 1) (hF₂ : F₂ ω = 1) (hpos : ∀ x ∈ Set.Ioc 0 ω, 0 < F₂ x)
    (ha : ∀ x ∈ Set.Ioo 0 ω, H₁ (topBid H₂ x) ≤ F₁ x)
    (hb : ∀ x ∈ Set.Ioo 0 ω, F₂ x ≤ H₂ (lowBid H₁ x))
    (hc : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x → topBid H₂ x ≤ topBid H₁ x →
      F₁ x ≤ H₁ (topBid H₂ x) ∧ H₂ (topBid H₂ x) ≤ F₂ x)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → 1 ≤ H₁ (lowBid H₂ ω)) {x : ℝ} (hx : x ∈ Set.Ioo 0 ω)
    (hz : lowBid H₁ x ≤ topBid H₂ x) :
    topBid H₂ x = lowBid H₁ x ∧ H₁ (topBid H₂ x) = F₁ x ∧ H₂ (topBid H₂ x) = F₂ x := by
  have hω : 0 < ω := hx.1.trans hx.2
  have hF2 := hpos x ⟨hx.1, hx.2.le⟩
  -- the ratio of the payoffs at `x`
  have hbase : bestValue H₁ x / bestValue H₂ x ≤ F₁ x / F₂ x := by
    rw [div_le_div_iff₀ (bestValue_pos h₂ hx.1) hF2]
    have hl := (lowBid_spec h₁ hx.1).1
    have e1 := hl.value h₁ hx.1
    have e2 := (topBid_spec h₂ hx.1).1.2 _ hl.1
    have hg : 0 < x - lowBid H₁ x := sub_pos.2 (hl.pos h₁ hx.1).2.1
    have e3 : H₁ (lowBid H₁ x) ≤ F₁ x := (h₁.mono hz).trans (ha x hx)
    have e4 := mul_le_mul_of_nonneg_right (hb x hx) hg.le
    have e5 : F₂ x * (x - lowBid H₁ x) ≤ bestValue H₂ x := e4.trans e2
    have e6 : bestValue H₁ x ≤ F₁ x * (x - lowBid H₁ x) := by
      rw [← e1]; exact mul_le_mul_of_nonneg_right e3 hg.le
    have e7 : 0 ≤ F₁ x := (h₁.nonneg _ hl.1).trans e3
    calc bestValue H₁ x * F₂ x ≤ F₁ x * (x - lowBid H₁ x) * F₂ x :=
          mul_le_mul_of_nonneg_right e6 hF2.le
      _ = F₁ x * (F₂ x * (x - lowBid H₁ x)) := by ring
      _ ≤ F₁ x * bestValue H₂ x := mul_le_mul_of_nonneg_left e5 e7
  -- limits from the right and from the left
  have hright : ∀ z, 0 < z → (∀ᶠ y in 𝓝[>] z, lowBid H₁ y ≤ topBid H₂ y) →
      topBid H₁ z ≤ topBid H₂ z := fun z hz0 hev =>
    le_of_tendsto_of_tendsto
      (tendsto_right h₁ hz0 fun y hy => (lowBid_spec h₁ (hz0.trans hy)).1)
      (tendsto_right h₂ hz0 fun y hy => (topBid_spec h₂ (hz0.trans hy)).1) hev
  have hleft : ∀ z, x < z → (∀ y ∈ Set.Ico x z, lowBid H₁ y ≤ topBid H₂ y) →
      lowBid H₁ z ≤ lowBid H₂ z := fun z hz0 hev =>
    le_of_tendsto_of_tendsto
      (tendsto_left h₁ (hx.1.trans hz0) fun y hy _ => (lowBid_spec h₁ hy).1)
      (tendsto_left h₂ (hx.1.trans hz0) fun y hy _ => (topBid_spec h₂ hy).1)
      (by filter_upwards [Ioo_mem_nhdsLT hz0] with y hy using hev y ⟨hy.1.le, hy.2⟩)
  have hratio : ∀ z, x ≤ z → (∀ y ∈ Set.Ico x z, lowBid H₁ y ≤ topBid H₂ y) →
      bestValue H₁ z / bestValue H₂ z ≤ F₁ x / F₂ x := fun z hxz hev => by
    refine (bestValue_ratio_anti h₁ h₂ hx.1 hxz fun y hy => ?_).trans hbase
    exact hright y (hx.1.trans_le hy.1) (by
      filter_upwards [Ioo_mem_nhdsGT hy.2] with u hu using hev u ⟨hy.1.trans hu.1.le, hu.2⟩)
  by_cases hall : ∀ y ∈ Set.Ico x ω, lowBid H₁ y ≤ topBid H₂ y
  · -- up to the highest value the bids would be ordered in the wrong way
    exfalso
    have e1 := hratio ω hx.2.le hall
    have e2 := hd (hleft ω hx.2 hall)
    have e3 := hR ⟨hx.1, hx.2.le⟩ ⟨hω, le_rfl⟩ hx.2
    simp only [hF₁, hF₂, div_one] at e3
    have hl := (lowBid_spec h₂ hω).1
    have e4 := hl.value h₂ hω
    have e5 := (topBid_spec h₁ hω).1.2 _ hl.1
    have hg : 0 < ω - lowBid H₂ ω := sub_pos.2 (hl.pos h₂ hω).2.1
    have e6 : 1 ≤ bestValue H₁ ω / bestValue H₂ ω := by
      rw [one_le_div (bestValue_pos h₂ hω), ← e4]
      exact (mul_le_mul_of_nonneg_right ((h₂.le_one _).trans e2) hg.le).trans e5
    linarith
  · push Not at hall
    obtain ⟨y₀, hy₀, hy₀'⟩ := hall
    set A : Set ℝ := {y | y ∈ Set.Ico x ω ∧ topBid H₂ y < lowBid H₁ y} with hA
    have hne : A.Nonempty := ⟨y₀, hy₀, hy₀'⟩
    have hbdd : BddBelow A := ⟨x, fun y hy => hy.1.1⟩
    set s := sInf A with hs
    have hxs : x ≤ s := le_csInf hne fun y hy => hy.1.1
    have hsω : s < ω := (csInf_le hbdd ⟨hy₀, hy₀'⟩).trans_lt hy₀.2
    have hs0 : 0 < s := hx.1.trans_le hxs
    have hbelow : ∀ y ∈ Set.Ico x s, lowBid H₁ y ≤ topBid H₂ y := fun y hy =>
      not_lt.1 fun h => absurd (csInf_le hbdd ⟨⟨hy.1, hy.2.trans hsω⟩, h⟩) (not_le.2 hy.2)
    have hzs : lowBid H₁ s ≤ topBid H₂ s := by
      rcases hxs.eq_or_lt with h | h
      · rw [← h]; exact hz
      · exact (hleft s h hbelow).trans (lowBid_le_topBid h₂ hs0)
    have htop : topBid H₂ s ≤ topBid H₁ s := by
      refine le_of_tendsto_of_tendsto_of_frequently
        (tendsto_right h₂ hs0 fun y hy => (topBid_spec h₂ (hs0.trans hy)).1)
        (tendsto_right h₁ hs0 fun y hy => (lowBid_spec h₁ (hs0.trans hy)).1) ?_
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
      obtain ⟨y, hyA, hyu⟩ := exists_lt_of_csInf_lt hne (show sInf A < u from hu)
      have hsy : s < y := lt_of_le_of_ne (csInf_le hbdd hyA) fun h => by
        rw [← h] at hyA
        exact absurd hyA.2 (not_lt.2 hzs)
      exact ⟨y, hsub ⟨hsy, hyu⟩, hyA.2.le⟩
    have hsm : s ∈ Set.Ioo 0 ω := ⟨hs0, hsω⟩
    obtain ⟨c1, c2⟩ := hc s hsm hzs htop
    have hFs := hpos s ⟨hs0, hsω.le⟩
    -- so `s = x`
    have hsx : s = x := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hxs
      have e1 := hratio s hxs hbelow
      have e2 := hR ⟨hx.1, hx.2.le⟩ ⟨hs0, hsω.le⟩ hlt
      have hl := (topBid_spec h₂ hs0).1
      have e3 := (topBid_spec h₁ hs0).1.2 _ hl.1
      have hg : 0 < s - topBid H₂ s := sub_pos.2 (hl.pos h₂ hs0).2.1
      have e4 : F₁ s / F₂ s ≤ bestValue H₁ s / bestValue H₂ s := by
        rw [div_le_div_iff₀ hFs (bestValue_pos h₂ hs0)]
        have e5 := (mul_le_mul_of_nonneg_right c1 hg.le).trans e3
        have e6 := mul_le_mul_of_nonneg_right c2 hg.le
        have e7 : 0 ≤ F₁ s := (h₁.nonneg _ hl.1).trans (ha s hsm)
        calc F₁ s * bestValue H₂ s ≤ F₁ s * (F₂ s * (s - topBid H₂ s)) :=
              mul_le_mul_of_nonneg_left e6 e7
          _ = F₁ s * (s - topBid H₂ s) * F₂ s := by ring
          _ ≤ bestValue H₁ s * F₂ s := mul_le_mul_of_nonneg_right e5 hFs.le
      change F₁ x / F₂ x < F₁ s / F₂ s at e2
      linarith
    rw [hsx] at c1 c2
    have e1 : H₂ (topBid H₂ x) = F₂ x := le_antisymm c2 ((hb x hx).trans (h₂.mono hz))
    have e2 : H₂ (lowBid H₁ x) = F₂ x := le_antisymm ((h₂.mono hz).trans c2) (hb x hx)
    refine ⟨le_antisymm ?_ hz, le_antisymm (ha x hx) c1, e1⟩
    have e3 := (topBid_spec h₂ hx.1).1.2 _ (lowBid_spec h₁ hx.1).1.1
    rw [e1, e2] at e3
    linarith [le_of_mul_le_mul_left e3 hF2]

/-- The comparison: every best bid for a first unit of value `x` is lower than every best bid for a
second unit of value `x`. -/
theorem aggression_core (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂) {q : ℝ → ℝ → ℝ}
    (ha : ∀ x ∈ Set.Ioo 0 ω, H₁ (topBid H₂ x) ≤ F₁ x)
    (hb : ∀ x ∈ Set.Ioo 0 ω, F₂ x ≤ H₂ (lowBid H₁ x))
    (hc : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x → topBid H₂ x ≤ topBid H₁ x →
      F₁ x ≤ H₁ (topBid H₂ x) ∧ H₂ (topBid H₂ x) ≤ F₂ x)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → 1 ≤ H₁ (lowBid H₂ ω))
    (he : ∀ x ∈ Set.Ioo 0 ω, ∀ y ∈ Set.Ioo x ω, lowBid H₁ x ≤ topBid H₂ x →
      topBid H₂ y ≤ lowBid H₁ y → F₁ y - q x y ≤ H₁ (topBid H₂ y) ∧ H₂ (topBid H₂ y) ≤ F₂ y)
    (hq : ∀ x ∈ Set.Ioo 0 ω, Tendsto (fun y => q x y / (y - x)) (𝓝[>] x) (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) : topBid H₂ x < lowBid H₁ x := by
  by_contra hz
  rw [not_lt] at hz
  have hw := fun {y : ℝ} (hy : y ∈ Set.Ioo 0 ω) (h : lowBid H₁ y ≤ topBid H₂ y) =>
    aggression_weak h₁ h₂ (reverseHazard_strictMonoOn hR) hR.top₁ hR.top₂ hR.pos₂ ha hb hc hd hy h
  obtain ⟨-, w1, w2⟩ := hw hx hz
  set p := topBid H₂ x with hp
  have hps := (topBid_spec h₂ hx.1).1
  have hpx : p < x := (hps.pos h₂ hx.1).2.1
  have hF1 := hR.pos₁ x ⟨hx.1, hx.2.le⟩
  have hF2 := hR.pos₂ x ⟨hx.1, hx.2.le⟩
  have hlim : Tendsto (topBid H₂) (𝓝[>] x) (𝓝 p) :=
    tendsto_right h₂ hx.1 fun y hy => (topBid_spec h₂ (hx.1.trans hy)).1
  -- `x` maximizes the payoff from the second unit at `p`
  have hpopt : ∀ b, 0 ≤ b → H₁ b * (x - b) ≤ H₁ p * (x - p) := by
    have h3 : p = lowBid H₁ x := (hw hx hz).1
    rw [h3]
    exact (lowBid_spec h₁ hx.1).1.2
  have hev : ∀ᶠ y in 𝓝[>] x, F₂ x * (((F₁ y - F₁ x) / (y - x) - q x y / (y - x)) *
      (x - topBid H₂ y)) ≤ F₁ x * ((F₂ y - F₂ x) / (y - x) * (y - topBid H₂ y)) := by
    filter_upwards [Ioo_mem_nhdsGT hx.2, hlim.eventually_lt_const hpx] with y hy hby
    have hy0 : 0 < y := hx.1.trans hy.1
    have hyx : 0 < y - x := sub_pos.2 hy.1
    have hyl : topBid H₂ y ≤ lowBid H₁ y := by
      rcases le_total (topBid H₂ y) (lowBid H₁ y) with h | h
      · exact h
      · exact (hw ⟨hy0, hy.2⟩ h).1.le
    obtain ⟨c1, c2⟩ := he x hx y hy hz hyl
    have hby0 := (topBid_spec h₂ hy0).1
    have e1 := hby0.2 p hps.1
    have e2 := hpopt _ hby0.1
    rw [w2] at e1
    rw [w1] at e2
    set b := topBid H₂ y with hb'
    have e3 : F₂ x * (b - p) ≤ (F₂ y - F₂ x) * (y - b) := by
      have := mul_le_mul_of_nonneg_right c2 (by linarith : 0 ≤ y - b)
      linarith
    have e4 : (F₁ y - F₁ x - q x y) * (x - b) ≤ F₁ x * (b - p) := by
      have := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ x - b)
      linarith
    have e5 := mul_le_mul_of_nonneg_left e3 hF1.le
    have e6 := mul_le_mul_of_nonneg_left e4 hF2.le
    rw [← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hyx]
    linarith
  have hs₁ : Tendsto (fun y => (F₁ y - F₁ x) / (y - x)) (𝓝[>] x) (𝓝 (f₁ x)) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1
      ((hR.deriv₁ x hx).hasDerivWithinAt (s := Set.Ioi x))
    exact this.congr fun y => slope_def_field _ _ _
  have hs₂ : Tendsto (fun y => (F₂ y - F₂ x) / (y - x)) (𝓝[>] x) (𝓝 (f₂ x)) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)).1
      ((hR.deriv₂ x hx).hasDerivWithinAt (s := Set.Ioi x))
    exact this.congr fun y => slope_def_field _ _ _
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto
    (((hs₁.sub (hq x hx)).mul (tendsto_const_nhds.sub hlim)).const_mul (F₂ x))
    ((hs₂.mul (hid.sub hlim)).const_mul (F₁ x)) hev
  have h4 := hR.dom x hx
  rw [div_lt_div_iff₀ hF2 hF1] at h4
  have h5 := mul_lt_mul_of_pos_right h4 (sub_pos.2 hpx)
  rw [sub_zero] at h3
  linarith

/-! ### Random values and bids -/

omit h₁ h₂

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The distribution function of nonnegative bids without mass points, if low bids have positive
probability. -/
theorem isBidCDF_of_noAtoms {b : Ω → ℝ} (hb : Measurable b) (h0 : ∀ w, 0 ≤ b w)
    (hatom : ∀ z, P {w | b w = z} = 0) (hpos : ∀ z > 0, 0 < P.real {w | b w ≤ z}) :
    IsBidCDF fun z => P.real {w | b w ≤ z} where
  cont := continuous_cdf hb hatom
  mono := fun _ _ h => measureReal_mono fun _ hx => le_trans hx h
  zero := (measureReal_eq_zero_iff).2
    (measure_mono_null (fun w (hw : b w ≤ 0) => le_antisymm hw (h0 w)) (hatom 0))
  pos := hpos
  le_one := fun _ => measureReal_le_one

/-- The comparison for random values `X₁`, `X₂` and random bids `b₁`, `b₂` with the distribution
functions `F₁`, `F₂`, `H₁`, `H₂`, in terms of inequalities between the bids. -/
theorem aggression_of_bids {X₁ X₂ b₁ b₂ : Ω → ℝ} (h₁ : IsBidCDF H₁) (h₂ : IsBidCDF H₂)
    (hF₁ : ∀ x, F₁ x = P.real {w | X₁ w ≤ x}) (hF₂ : ∀ x, F₂ x = P.real {w | X₂ w ≤ x})
    (hH₁ : ∀ x, H₁ x = P.real {w | b₁ w ≤ x}) (hH₂ : ∀ x, H₂ x = P.real {w | b₂ w ≤ x})
    (hX₁ : ∀ z, ∀ᵐ w ∂P, X₁ w ≠ z) (hX₂ : ∀ z, ∀ᵐ w ∂P, X₂ w ≠ z)
    (hb₁ : ∀ z, ∀ᵐ w ∂P, b₁ w ≠ z) (hb₂ : ∀ z, ∀ᵐ w ∂P, b₂ w ≠ z)
    (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂) {q : ℝ → ℝ → ℝ}
    (ha : ∀ x ∈ Set.Ioo 0 ω, ∀ᵐ w ∂P, x < X₁ w → topBid H₂ x ≤ b₁ w)
    (hb : ∀ x ∈ Set.Ioo 0 ω, ∀ᵐ w ∂P, X₂ w < x → b₂ w ≤ lowBid H₁ x)
    (hc₁ : ∀ x ∈ Set.Ioo 0 ω, lowBid H₁ x ≤ topBid H₂ x →
      ∀ᵐ w ∂P, X₁ w < x → b₁ w ≤ topBid H₂ x)
    (hc₂ : ∀ x ∈ Set.Ioo 0 ω, topBid H₂ x ≤ topBid H₁ x →
      ∀ᵐ w ∂P, x < X₂ w → topBid H₂ x ≤ b₂ w)
    (hd : lowBid H₁ ω ≤ lowBid H₂ ω → ∀ᵐ w ∂P, b₁ w ≤ lowBid H₂ ω)
    (he : ∀ x ∈ Set.Ioo 0 ω, ∀ y ∈ Set.Ioo x ω, lowBid H₁ x ≤ topBid H₂ x →
      topBid H₂ y ≤ lowBid H₁ y → F₁ y - q x y ≤ H₁ (topBid H₂ y))
    (hq : ∀ x ∈ Set.Ioo 0 ω, Tendsto (fun y => q x y / (y - x)) (𝓝[>] x) (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) : topBid H₂ x < lowBid H₁ x := by
  have hmono : ∀ A B : Ω → Prop, (∀ᵐ w ∂P, A w → B w) → P.real {w | A w} ≤ P.real {w | B w} :=
    fun A B h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  have k2 : ∀ x ∈ Set.Ioo 0 ω, topBid H₂ x ≤ topBid H₁ x → H₂ (topBid H₂ x) ≤ F₂ x :=
    fun x hx hz => by
      rw [hH₂, hF₂]
      refine hmono _ _ ?_
      filter_upwards [hc₂ x hx hz, hb₂ (topBid H₂ x)] with w h3 h4 h5
      exact not_lt.1 fun h6 => h4 (le_antisymm h5 (h3 h6))
  refine aggression_core h₁ h₂ hR (fun x hx => ?_) (fun x hx => ?_) (fun x hx hz hz' => ⟨?_, ?_⟩)
    (fun hz => ?_) (fun x hx y hy hz hz' => ⟨he x hx y hy hz hz', ?_⟩) hq hx
  · rw [hH₁, hF₁]
    refine hmono _ _ ?_
    filter_upwards [ha x hx, hb₁ (topBid H₂ x)] with w h3 h4 h5
    exact not_lt.1 fun h6 => h4 (le_antisymm h5 (h3 h6))
  · rw [hH₂, hF₂]
    refine hmono _ _ ?_
    filter_upwards [hb x hx, hX₂ x] with w h3 h4 h5
    exact h3 (lt_of_le_of_ne h5 h4)
  · rw [hH₁, hF₁]
    refine hmono _ _ ?_
    filter_upwards [hc₁ x hx hz, hX₁ x] with w h3 h4 h5
    exact h3 (lt_of_le_of_ne h5 h4)
  · exact k2 x hx hz'
  · rw [hH₁, ← probReal_univ (μ := P)]
    refine hmono (fun _ => True) _ ?_
    filter_upwards [hd hz] with w h3 _ using h3
  · have hy' : y ∈ Set.Ioo 0 ω := ⟨hx.1.trans hy.1, hy.2⟩
    exact k2 y hy' (hz'.trans (lowBid_le_topBid h₁ hy'.1))

/-- **p. 198** (Krishna): suppose that `F_1` dominates `F_2` in terms of the reverse hazard rate and
that the bids for the two units are optimal if the constraint `b_1 ≥ b_2` is neglected. Then for
every `x ∈ (0, ω)` the bid for a second unit of value `x` is higher than the bid for a first unit of
value `x`: `β_2(x) > β_1(x)`. Here `b₁ w`, `b₂ w` are the bids of a type `w` with the values `X₁ w`,
`X₂ w`, and `H₁`, `H₂` are the distribution functions of these bids, without mass points. The book
applies Proposition 4.4 to the differential equations (13.8), (13.9). -/
theorem claim_13_second_unit_aggressive {X₁ X₂ b₁ b₂ : Ω → ℝ} (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (hF₁ : ∀ x, F₁ x = P.real {w | X₁ w ≤ x})
    (hF₂ : ∀ x, F₂ x = P.real {w | X₂ w ≤ x})
    (hX₁ : ∀ z, P {w | X₁ w = z} = 0) (hX₂ : ∀ z, P {w | X₂ w = z} = 0)
    (hX : ∀ w, X₁ w ∈ Set.Icc 0 ω ∧ X₂ w ∈ Set.Icc 0 ω)
    (ha₁ : ∀ z, P {w | b₁ w = z} = 0) (ha₂ : ∀ z, P {w | b₂ w = z} = 0)
    (hp₁ : ∀ z > 0, 0 < P.real {w | b₁ w ≤ z}) (hp₂ : ∀ z > 0, 0 < P.real {w | b₂ w ≤ z})
    (hR : ReverseHazardDominates ω F₁ F₂ f₁ f₂)
    (hopt₁ : ∀ w, IsBestBid (fun z => P.real {w | b₂ w ≤ z}) (X₁ w) (b₁ w))
    (hopt₂ : ∀ w, IsBestBid (fun z => P.real {w | b₁ w ≤ z}) (X₂ w) (b₂ w))
    {x β₁ β₂ : ℝ} (hx : x ∈ Set.Ioo 0 ω)
    (hβ₁ : IsBestBid (fun z => P.real {w | b₂ w ≤ z}) x β₁)
    (hβ₂ : IsBestBid (fun z => P.real {w | b₁ w ≤ z}) x β₂) : β₁ < β₂ := by
  have h₁ := isBidCDF_of_noAtoms (P := P) hb₁ (fun w => (hopt₁ w).1) ha₁ hp₁
  have h₂ := isBidCDF_of_noAtoms (P := P) hb₂ (fun w => (hopt₂ w).1) ha₂ hp₂
  have hω : 0 < ω := hx.1.trans hx.2
  have hae : ∀ {f : Ω → ℝ}, (∀ z, P {w | f w = z} = 0) → ∀ z, ∀ᵐ w ∂P, f w ≠ z := fun h z =>
    measure_eq_zero_iff_ae_notMem.1 (h z)
  have p₁ : ∀ᵐ w ∂P, 0 < X₁ w := (hae hX₁ 0).mono fun w h => lt_of_le_of_ne (hX w).1.1 h.symm
  have p₂ : ∀ᵐ w ∂P, 0 < X₂ w := (hae hX₂ 0).mono fun w h => lt_of_le_of_ne (hX w).2.1 h.symm
  have h3 : topBid (fun z => P.real {w | b₂ w ≤ z}) x <
      lowBid (fun z => P.real {w | b₁ w ≤ z}) x := by
    refine aggression_of_bids (q := fun _ _ => 0) h₁ h₂ hF₁ hF₂ (fun _ => rfl) (fun _ => rfl)
      (hae hX₁) (hae hX₂) (hae ha₁) (hae ha₂) hR (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx _ => ?_) (fun x hx hz => ?_) (fun _ => ?_) (fun x hx y hy _ _ => ?_)
      (fun x _ => by simp) hx
    · exact ae_of_all _ fun w hw => (topBid_spec h₂ hx.1).1.mono h₂ (hopt₁ w) hx.1 hw
    · filter_upwards [p₂] with w hw0 hw
      exact (hopt₂ w).mono h₁ (lowBid_spec h₁ hx.1).1 hw0 hw
    · filter_upwards [p₁] with w hw0 hw
      exact (hopt₁ w).mono h₂ (topBid_spec h₂ hx.1).1 hw0 hw
    · exact ae_of_all _ fun w hw =>
        hz.trans ((topBid_spec h₁ hx.1).1.mono h₁ (hopt₂ w) hx.1 hw)
    · filter_upwards [p₁, hae hX₁ ω] with w hw0 hw
      exact (hopt₁ w).mono h₂ (lowBid_spec h₂ hω).1 hw0 (lt_of_le_of_ne (hX w).1.2 hw)
    · rw [sub_zero, hF₁]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [p₁, hae hX₁ y] with w hw0 hw (hw' : X₁ w ≤ y)
      exact (hopt₁ w).mono h₂ (topBid_spec h₂ (hx.1.trans hy.1)).1 hw0 (lt_of_le_of_ne hw' hw)
  exact ((topBid_spec h₂ hx.1).2 _ hβ₁).trans_lt (h3.trans_le ((lowBid_spec h₁ hx.1).2 _ hβ₂))

/-! ### The multiuse model -/

/-- **p. 199** (Krishna): "it is routine to verify that `F_1` dominates `F_2` in terms of the
reverse hazard rate" in the multiuse model, where `F_1 = F²` and `F_2 = 1 - (1 - F)²` are the
distribution functions of the higher and of the lower of two independent draws from a distribution
`F` on `[0, ω]` with a positive density `f`. -/
theorem claim_13_multiuse_reverse_hazard {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Ioo 0 ω, HasDerivAt F (f x) x) (hf : ∀ x ∈ Set.Ioo 0 ω, 0 < f x)
    (hcont : ContinuousWithinAt F (Set.Iic ω) ω) (hpos : ∀ x ∈ Set.Ioc 0 ω, 0 < F x)
    (hle : ∀ x, F x ≤ 1) (htop : F ω = 1) :
    ReverseHazardDominates ω (fun x => F x ^ 2) (fun x => 1 - (1 - F x) ^ 2)
      (fun x => 2 * F x * f x) (fun x => 2 * (1 - F x) * f x) where
  deriv₁ := fun x hx => ((hF x hx).pow 2).congr_deriv (by push_cast; ring)
  deriv₂ := fun x hx => ((((hF x hx).const_sub 1).pow 2).const_sub 1).congr_deriv
    (by push_cast; ring)
  cont₁ := hcont.pow 2
  cont₂ := continuousWithinAt_const.sub ((continuousWithinAt_const.sub hcont).pow 2)
  pos₁ := fun x hx => pow_pos (hpos x hx) 2
  pos₂ := fun x hx => by nlinarith [hpos x hx, hle x]
  top₁ := by simp [htop]
  top₂ := by simp [htop]
  dom := fun x hx => by
    have h1 := hpos x ⟨hx.1, hx.2.le⟩
    have h2 := hle x
    have h3 := hf x hx
    have h4 : 0 < 1 - (1 - F x) ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ h4 (pow_pos h1 2)]
    have h5 : 0 < f x * F x ^ 2 := mul_pos h3 (pow_pos h1 2)
    nlinarith

/-- An instance: two independent draws from the uniform distribution on `[0, 1]`. -/
theorem multiuse_reverse_hazard_uniform :
    ReverseHazardDominates 1 (fun x => min x 1 ^ 2) (fun x => 1 - (1 - min x 1) ^ 2)
      (fun x => 2 * min x 1 * 1) (fun x => 2 * (1 - min x 1) * 1) :=
  claim_13_multiuse_reverse_hazard (F := fun x => min x 1) (f := fun _ => 1)
    (fun x hx => (hasDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hx.2] with y hy using min_eq_left (le_of_lt hy)))
    (fun _ _ => one_pos) (by fun_prop) (fun x hx => lt_min hx.1 one_pos)
    (fun x => min_le_right _ _) (min_self _)

/-- **p. 199** (Krishna): in the multiuse model with `X_1 = max {Z_1, Z_2}` and
`X_2 = min {Z_1, Z_2}`, for independent draws `Z_1`, `Z_2` from the distribution function `F`, the
distribution functions are `F_1 = F²` and `F_2 = 1 - (1 - F)²`. -/
theorem claim_13_multiuse_marginals (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : ℝ) :
    (Measure.pi fun _ : Fin 2 => Q).real {z | max (z 0) (z 1) ≤ x} = Q.real (Set.Iic x) ^ 2 ∧
      (Measure.pi fun _ : Fin 2 => Q).real {z | min (z 0) (z 1) ≤ x} =
        1 - (1 - Q.real (Set.Iic x)) ^ 2 := by
  have h1 : {z : Fin 2 → ℝ | max (z 0) (z 1) ≤ x} = Set.univ.pi fun _ => Set.Iic x := by
    ext z
    simp only [Set.mem_univ_pi, Fin.forall_fin_two]
    exact max_le_iff (a := z 0) (b := z 1) (c := x)
  have h2 : {z : Fin 2 → ℝ | min (z 0) (z 1) ≤ x} = (Set.univ.pi fun _ => Set.Ioi x)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, Fin.forall_fin_two]
    refine (min_le_iff (a := z 0) (b := z 1) (c := x)).trans ?_
    change _ ↔ ¬ (x < z 0 ∧ x < z 1)
    rw [not_and_or, not_lt, not_lt]
  have h3 : Q.real (Set.Ioi x) = 1 - Q.real (Set.Iic x) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  constructor
  · rw [h1, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, sq]
    rfl
  · rw [h2, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Ioi),
      measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, ← h3, sq]
    rfl

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Flat demands in the discriminatory auction: Proposition 13.6

Krishna, *Auction Theory*, §13.5.1 (pp. 197-199): two bidders, two units, any symmetric equilibrium
in which the bids have no mass points.

* `symmetric_noAtoms`: the bids do not exceed the values, and low bids have positive probability.
* `claim_13_sloping`: if the value of the second unit is small, then `b_1 > b_2`.
* `SeparableBids`: whenever `b_1 > b_2` both bids are best bids if the constraint `b_1 ≥ b_2` is
  neglected. The book takes this for granted when it uses the first-order conditions (13.8), (13.9).
  `separableBids_of_logConcave`: it follows if the distributions of the bids are log-concave.
* `proposition_13_6`: flat demands if the values are close to each other, downward sloping demands
  if they are far apart, both with positive probability.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Filter Topology Krishna.Foundations

/-- The value of a random variable without mass points is almost surely in the region where its
distribution function is positive. -/
theorem cdf_zero_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h : ∀ z, P {w | Y w = z} = 0) :
    P {w | P.real {u | Y u ≤ Y w} = 0} = 0 := by
  set D : Set ℝ := {z | P.real {u | Y u ≤ z} = 0} with hD
  have hcl : IsClosed D := isClosed_eq (continuous_cdf hY h) continuous_const
  rcases D.eq_empty_or_nonempty with he | hne
  · have : {w | P.real {u | Y u ≤ Y w} = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => by
        have : Y w ∈ D := hw
        rw [he] at this
        exact this
    rw [this, measure_empty]
  · have hbdd : BddAbove D := by
      by_contra hb
      rw [not_bddAbove_iff] at hb
      have h1 : P (⋃ n : ℕ, {u | Y u ≤ n}) = 0 := measure_iUnion_null fun n => by
        obtain ⟨z, hz, hnz⟩ := hb n
        exact measure_mono_null (fun u (hu : Y u ≤ n) => hu.trans hnz.le)
          ((measureReal_eq_zero_iff).1 hz)
      have h2 : (⋃ n : ℕ, {u | Y u ≤ n}) = Set.univ :=
        Set.iUnion_eq_univ_iff.2 fun u => exists_nat_ge (Y u)
      rw [h2, measure_univ] at h1
      exact one_ne_zero h1
    have hm := hcl.csSup_mem hne hbdd
    exact measure_mono_null (fun w (hw : Y w ∈ D) => le_csSup hbdd hw)
      ((measureReal_eq_zero_iff).1 hm)

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
  {β : valueSet ω 2 → BidVec 2}

/-- In a symmetric equilibrium without mass points the bids do not exceed the values, and the
distribution functions of the bids are positive on `(0, ∞)`. -/
theorem symmetric_noAtoms (hω : 0 < ω) (hμ : IsValueLaw ω 2 (μ.map (↑))) (hβ : Measurable β)
    (heq : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => valueBid).IsBNE fun _ => β) (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0) :
    (∀ k, IsBidCDF (bidCDF μ β k)) ∧ ∀ t k, (β t).1 k ≤ t.1 k := by
  have hbl := symmetric_bid_le (μ := μ) measurable_valueBid hβ heq
  have hlt : ∀ k z, μ.real {t | (β t).1 k < z} = 0 → bidCDF μ β k z = 0 := fun k z h => by
    rw [measureReal_eq_zero_iff] at h
    refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun t (ht : (β t).1 k ≤ z) => ?_)
      (measure_union_null h (hatom k z)))
    exact ht.lt_or_eq
  have hpos0 : ∀ z > 0, 0 < bidCDF μ β 0 z := fun z hz => by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
    have h1 : ∀ᵐ t ∂μ, z < (β t).1 0 := by
      have := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0.symm)
      exact this.mono fun t ht => not_le.1 ht
    have h2 : ∀ᵐ t ∂μ, ¬ bidCDF μ β 1 ((β t).1 1) = 0 :=
      measure_eq_zero_iff_ae_notMem.1 (cdf_zero_null (measurable_bid_unit hβ 1) (hatom 1))
    have h3 : 0 < μ {t | t.1 ∈ {v : Fin 2 → ℝ | v 0 < z}} :=
      pos_of_isOpen hμ (isOpen_lt (continuous_apply 0) continuous_const)
        ⟨fun _ => 0, hz, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hω.le⟩⟩
    refine h3.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h1, h2] with t ht1 ht2 (ht3 : t.1 0 < z)
    have h4 := hlt 1 _ ((hbl t).1 (ht3.trans ht1))
    exact ht2 (le_antisymm ((bidCDF_mono 1 ((β t).2.1 (Fin.zero_le 1))).trans h4.le)
      (bidCDF_mem 1 _).1)
  have hpos : ∀ k, ∀ z > 0, 0 < bidCDF μ β k z := fun k z hz =>
    (hpos0 z hz).trans_le (measureReal_mono fun t (ht : (β t).1 0 ≤ z) =>
      ((β t).2.1 (Fin.zero_le k)).trans ht)
  refine ⟨fun k => isBidCDF_of_noAtoms (measurable_bid_unit hβ k) (fun t => (β t).2.2 k)
    (hatom k) (hpos k), fun t => Fin.forall_fin_two.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩⟩
  · exact (hpos 1 _ ((t.2.2 0).1.trans_lt h)).ne' (hlt 1 _ ((hbl t).1 h))
  · exact (hpos 0 _ ((t.2.2 1).1.trans_lt h)).ne' (hlt 0 _ ((hbl t).2 h))

/-- The optimality of the bids, as in (13.7): `H_2(b_1) (x_1 - b_1) + H_1(b_2) (x_2 - b_2)` is
maximal subject to `b_1 ≥ b_2`. -/
def OptimalBids (μ : Measure (valueSet ω 2)) (β : valueSet ω 2 → BidVec 2) : Prop :=
  ∀ t : valueSet ω 2, ∀ b₁ b₂ : ℝ, b₂ ≤ b₁ → 0 ≤ b₂ →
    bidCDF μ β 1 b₁ * (t.1 0 - b₁) + bidCDF μ β 0 b₂ * (t.1 1 - b₂) ≤
      bidCDF μ β 1 ((β t).1 0) * (t.1 0 - (β t).1 0) +
        bidCDF μ β 0 ((β t).1 1) * (t.1 1 - (β t).1 1)

/-- Whenever `b_1 > b_2`, the two bids are best bids if the constraint `b_1 ≥ b_2` is neglected.
This is how the first-order conditions (13.8) and (13.9) are used on pp. 197-199. -/
def SeparableBids (μ : Measure (valueSet ω 2)) (β : valueSet ω 2 → BidVec 2) : Prop :=
  ∀ t : valueSet ω 2, (β t).1 1 < (β t).1 0 →
    IsBestBid (bidCDF μ β 1) (t.1 0) ((β t).1 0) ∧ IsBestBid (bidCDF μ β 0) (t.1 1) ((β t).1 1)

omit [IsProbabilityMeasure μ] in
theorem le_first (t : valueSet ω 2) : t.1 1 ≤ t.1 0 ∧ (β t).1 1 ≤ (β t).1 0 :=
  ⟨t.2.1 (Fin.zero_le 1), (β t).2.1 (Fin.zero_le 1)⟩

/-! ### Downward sloping demands -/

omit [IsProbabilityMeasure μ] in
/-- **p. 199** (Krishna): "it cannot be optimal for bidders to always submit flat demands". If the
value of the first unit is at least `x > 0` and that of the second unit is close to zero, then
`b_1 > b_2`. This does not need any condition on the distribution of the values. -/
theorem claim_13_sloping (hH : ∀ k, IsBidCDF (bidCDF μ β k)) (hle : ∀ t k, (β t).1 k ≤ t.1 k)
    (hopt : OptimalBids μ β) {x : ℝ} (hx : 0 < x) :
    ∃ δ > 0, ∀ t : valueSet ω 2, x ≤ t.1 0 → t.1 1 < δ → (β t).1 1 < (β t).1 0 := by
  have hc : 0 < bidCDF μ β 1 (x / 2) * (x / 2) :=
    mul_pos ((hH 1).pos _ (by linarith)) (by linarith)
  have h1 : Tendsto (fun d => bidCDF μ β 1 d * ω + d) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun d => bidCDF μ β 1 d * ω + d :=
      ((hH 1).cont.mul continuous_const).add continuous_id
    have h3 := h2.tendsto 0
    rw [(hH 1).zero, zero_mul, zero_add] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ1, hδ2⟩ := ((h1.eventually_lt_const hc).and
    ((Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x / 2)))).exists
  refine ⟨δ, hδ2.1, fun t ht0 ht1 => lt_of_le_of_ne (le_first t).2 fun hflat => ?_⟩
  have h4 := hopt t (x / 2) 0 (by linarith) le_rfl
  rw [(hH 0).zero, zero_mul, add_zero, ← hflat] at h4
  set b := (β t).1 1 with hb
  have hb0 : 0 ≤ b := (β t).2.2 1
  have hbδ : b < δ := (hle t 1).trans_lt ht1
  have h5 : bidCDF μ β 1 b * (t.1 0 - b) ≤ bidCDF μ β 1 δ * ω :=
    mul_le_mul ((hH 1).mono hbδ.le) (by linarith [(t.2.2 0).2]) (sub_nonneg.2
      ((le_of_eq hflat).trans (hle t 0))) ((hH 1).nonneg _ hδ2.1.le)
  have h6 : bidCDF μ β 0 b * (t.1 1 - b) ≤ 1 * (t.1 1 - b) :=
    mul_le_mul_of_nonneg_right ((hH 0).le_one _) (sub_nonneg.2 (hle t 1))
  have h7 : bidCDF μ β 1 (x / 2) * (x / 2) ≤ bidCDF μ β 1 (x / 2) * (t.1 0 - x / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) ((hH 1).nonneg _ (by linarith))
  linarith

/-! ### Neglecting the constraint -/

omit [IsProbabilityMeasure μ] in
/-- For a log-concave distribution function the payoff `G(b) (x - b)` is quasi-concave: if `b` is
better than `a`, so is every bid between them. -/
theorem logConcave_between {G : ℝ → ℝ} (hG : IsBidCDF G)
    (hlog : ConcaveOn ℝ (Set.Ioi 0) fun z => Real.log (G z)) {x a b c : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hb : 0 ≤ b) (hab : G a * (x - a) < G b * (x - b))
    (hc : (a < c ∧ c < b) ∨ (b < c ∧ c < a)) : G a * (x - a) < G c * (x - c) := by
  have hva : 0 ≤ G a * (x - a) := mul_nonneg (hG.nonneg _ ha) (sub_nonneg.2 hax)
  have hvb := hva.trans_lt hab
  have hbx : b < x := by
    by_contra h
    exact absurd hvb (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ hb) (by linarith)))
  have hb0 : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · rw [← h, hG.zero, zero_mul] at hvb; exact absurd hvb (lt_irrefl _)
    · exact h
  have hc0 : 0 < c := by rcases hc with h | h <;> linarith [h.1, h.2]
  have hcx : c < x := by rcases hc with h | h <;> linarith [h.1, h.2]
  have hgc := hG.pos c hc0
  rcases hva.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_pos hgc (sub_pos.2 hcx)
  have ha0 : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, hG.zero, zero_mul] at h0; exact absurd h0 (lt_irrefl _)
    · exact h
  have hga := hG.pos a ha0
  have hax' : 0 < x - a := (pos_iff_pos_of_mul_pos h0).1 hga
  have hgb := hG.pos b hb0
  have hbx' : 0 < x - b := sub_pos.2 hbx
  obtain ⟨s, r, hs, hr, hsr, hcab⟩ : ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s + r = 1 ∧ s * a + r * b = c := by
    have hne : b - a ≠ 0 := by rcases hc with h | h <;> intro h' <;> linarith [h.1, h.2]
    refine ⟨(b - c) / (b - a), (c - a) / (b - a), ?_, ?_, ?_, ?_⟩
    · rcases hc with h | h
      · exact div_pos (by linarith [h.2]) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (by linarith [h.1]) (by linarith [h.1, h.2])
    · rcases hc with h | h
      · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
      · exact div_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1, h.2])
    · field_simp; ring
    · field_simp; ring
  have h1 := hlog.2 (Set.mem_Ioi.2 ha0) (Set.mem_Ioi.2 hb0) hs.le hr.le hsr
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hax') (Set.mem_Ioi.2 hbx')
    hs.le hr.le hsr
  simp only [smul_eq_mul] at h1 h2
  rw [hcab] at h1
  rw [show s * (x - a) + r * (x - b) = x - c by
    rw [← hcab]; linear_combination x * hsr] at h2
  have h3 := Real.log_lt_log h0 hab
  rw [Real.log_mul hga.ne' hax'.ne', Real.log_mul hgb.ne' hbx'.ne'] at h3
  refine (Real.log_lt_log_iff h0 (mul_pos hgc (sub_pos.2 hcx))).1 ?_
  rw [Real.log_mul hga.ne' hax'.ne', Real.log_mul hgc.ne' (sub_pos.2 hcx).ne']
  have h4 := mul_lt_mul_of_pos_left h3 hr
  have h5 : Real.log (G a) + Real.log (x - a) =
      s * (Real.log (G a) + Real.log (x - a)) + r * (Real.log (G a) + Real.log (x - a)) := by
    rw [← add_mul, hsr, one_mul]
  linarith

omit [IsProbabilityMeasure μ] in
/-- If the distribution functions of the bids are log-concave (decreasing reverse hazard rates),
then the constraint `b_1 ≥ b_2` can be neglected whenever `b_1 > b_2`. -/
theorem separableBids_of_logConcave (hH : ∀ k, IsBidCDF (bidCDF μ β k))
    (hle : ∀ t k, (β t).1 k ≤ t.1 k) (hopt : OptimalBids μ β)
    (hlog : ∀ k, ConcaveOn ℝ (Set.Ioi 0) fun z => Real.log (bidCDF μ β k z)) :
    SeparableBids μ β := by
  intro t ht
  have h1 := (β t).2.2 1
  have h0 := (β t).2.2 0
  constructor
  · refine ⟨h0, fun b hb => not_lt.1 fun hlt => ?_⟩
    rcases le_or_gt ((β t).1 1) b with h | h
    · linarith [hopt t b _ h h1]
    · obtain ⟨c, hc1, hc2⟩ := exists_between ht
      have h2 := logConcave_between (hH 1) (hlog 1) h0 (hle t 0) hb hlt
        (Or.inr ⟨h.trans hc1, hc2⟩)
      linarith [hopt t c _ hc1.le h1]
  · refine ⟨h1, fun b hb => not_lt.1 fun hlt => ?_⟩
    rcases le_or_gt b ((β t).1 0) with h | h
    · linarith [hopt t _ b h hb]
    · obtain ⟨c, hc1, hc2⟩ := exists_between ht
      have h2 := logConcave_between (hH 0) (hlog 0) h1 (hle t 1) hb hlt
        (Or.inl ⟨hc1, hc2.trans h⟩)
      linarith [hopt t _ c hc2.le (h1.trans hc1.le)]

/-! ### Flat demands -/

omit [IsProbabilityMeasure μ] in
/-- If `p` is a best bid for a first unit and `l ≤ p` one for a second unit of value `x`, then types
with lower values do not bid more than `p`. -/
theorem bid_le_of_common (hH : ∀ k, IsBidCDF (bidCDF μ β k)) (hopt : OptimalBids μ β)
    {x y p l : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : IsBestBid (bidCDF μ β 1) y p)
    (hl : IsBestBid (bidCDF μ β 0) x l) (hlp : l ≤ p) {t : valueSet ω 2} (h0 : t.1 0 < y)
    (h1 : t.1 1 < x) : (β t).1 0 ≤ p := by
  refine not_lt.1 fun hlt => ?_
  have e1 := hp.lt_of_lt (hH 1) hy h0 hlt
  rcases le_or_gt ((β t).1 1) p with h | h
  · linarith [hopt t p _ h ((β t).2.2 1)]
  · have e2 := hl.lt_of_lt (hH 0) hx h1 (hlp.trans_lt h)
    linarith [hopt t p l hlp hl.1]

omit [IsProbabilityMeasure μ] in
/-- For a bounded density, the probability that both values are in `[x, y]` is of a smaller order
than `y - x`. -/
theorem box_small {C : ENNReal} (hC : C ≠ ⊤) (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ)))
    (x : ℝ) : Tendsto (fun y => μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} / (y - x))
      (𝓝[>] x) (𝓝 0) := by
  have h1 : ∀ y, x < y → μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} / (y - x) ≤
      C.toReal * (y - x) := fun y hy => by
    have hyx : 0 < y - x := sub_pos.2 hy
    rw [div_le_iff₀ hyx]
    have h2 : μ {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y} ≤
        μ.map (↑) (Set.Icc (fun _ : Fin 2 => x) fun _ => y) := by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
      refine measure_mono fun t ht => ?_
      have h3 := (le_first (β := fun _ => valueBid t) t).1
      exact ⟨Fin.forall_fin_two.2 ⟨ht.1.trans h3, ht.1⟩,
        Fin.forall_fin_two.2 ⟨ht.2, h3.trans ht.2⟩⟩
    have h4 := h2.trans (hbd _)
    rw [Measure.smul_apply, Real.volume_Icc_pi, Fin.prod_univ_two, smul_eq_mul] at h4
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hyx.le] at h5
    exact h5.trans_eq (by ring)
  have h6 : Tendsto (fun y => C.toReal * (y - x)) (𝓝[>] x) (𝓝 0) := by
    have h7 : Continuous fun y => C.toReal * (y - x) := by fun_prop
    have h8 := h7.tendsto x
    simp only [sub_self, mul_zero] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_nonneg measureReal_nonneg (sub_nonneg.2 (le_of_lt hy))
  · filter_upwards [self_mem_nhdsWithin] with y hy using h1 y hy

/-- In the equilibrium with the constraint `b_1 ≥ b_2`, too, the best bids for a second unit are
higher than those for a first unit of the same value. -/
theorem equilibrium_aggression (hμ : IsValueLaw ω 2 (μ.map (↑)))
    (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0) (hH : ∀ k, IsBidCDF (bidCDF μ β k))
    (hopt : OptimalBids μ β) (hsep : SeparableBids μ β) {C : ENNReal} (hC : C ≠ ⊤)
    (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ))) {f₁ f₂ : ℝ → ℝ}
    (hR : ReverseHazardDominates ω (fun x => μ.real {t | t.1 0 ≤ x})
      (fun x => μ.real {t | t.1 1 ≤ x}) f₁ f₂) {x : ℝ} (hx : x ∈ Set.Ioo 0 ω) :
    topBid (bidCDF μ β 1) x < lowBid (bidCDF μ β 0) x := by
  have hω : 0 < ω := hx.1.trans hx.2
  have hX : ∀ k : Fin 2, ∀ z, ∀ᵐ t ∂μ, t.1 k ≠ z := fun k z =>
    (ae_of_ae_map measurable_subtype_coe.aemeasurable
      (hμ.ae_notMem (Set.countable_singleton z))).mono fun t h => h k
  have hB : ∀ k z, ∀ᵐ t ∂μ, (β t).1 k ≠ z := fun k z =>
    measure_eq_zero_iff_ae_notMem.1 (hatom k z)
  have hfirst : ∀ x ∈ Set.Ioo 0 ω, ∀ t : valueSet ω 2, x < t.1 0 →
      topBid (bidCDF μ β 1) x ≤ (β t).1 0 := fun x hx t ht => by
    refine not_lt.1 fun hlt => ?_
    have e1 := (topBid_spec (hH 1) hx.1).1.lt_of_gt (hH 1) hx.1 ht ((β t).2.2 0) hlt
    linarith [hopt t _ _ ((le_first t).2.trans hlt.le) ((β t).2.2 1)]
  refine aggression_of_bids (P := μ) (X₁ := fun t => t.1 0) (X₂ := fun t => t.1 1)
    (b₁ := fun t => (β t).1 0) (b₂ := fun t => (β t).1 1)
    (q := fun x y => μ.real {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y}) (hH 0) (hH 1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hX 0) (hX 1) (hB 0) (hB 1) hR
    (fun x hx => ae_of_all _ (hfirst x hx)) (fun x hx => ae_of_all _ fun t ht => ?_)
    (fun x hx hz => ae_of_all _ fun t ht => ?_) (fun x hx hz => ae_of_all _ fun t ht => ?_)
    (fun hz => ?_) (fun x hx y hy hz hz' => ?_) (fun x _ => box_small hC hbd x) hx
  · refine not_lt.1 fun hlt => ?_
    have hl := (lowBid_spec (hH 0) hx.1).1
    have e1 := hl.lt_of_lt (hH 0) hx.1 ht hlt
    linarith [hopt t _ _ (hlt.le.trans (le_first t).2) hl.1]
  · exact bid_le_of_common hH hopt hx.1 hx.1 (topBid_spec (hH 1) hx.1).1
      (lowBid_spec (hH 0) hx.1).1 hz ht ((le_first (β := β) t).1.trans_lt ht)
  · rcases (le_first (β := β) t).2.lt_or_eq with h | h
    · exact hz.trans ((topBid_spec (hH 0) hx.1).1.mono (hH 0) (hsep t h).2 hx.1 ht)
    · rw [h]
      exact hfirst x hx t (ht.trans_le (le_first (β := β) t).1)
  · filter_upwards [hX 0 ω] with t ht
    have h0 : t.1 0 < ω := lt_of_le_of_ne (t.2.2 0).2 ht
    exact bid_le_of_common hH hopt hω hω (lowBid_spec (hH 1) hω).1 (lowBid_spec (hH 0) hω).1 hz h0
      ((le_first (β := β) t).1.trans_lt h0)
  · have hy0 : 0 < y := hx.1.trans hy.1
    rw [sub_le_iff_le_add]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (measureReal_union_le {t | (β t).1 0 ≤ topBid (bidCDF μ β 1) y}
        {t : valueSet ω 2 | x ≤ t.1 1 ∧ t.1 0 ≤ y})
    filter_upwards [hX 0 y] with t ht (ht0 : t.1 0 ≤ y)
    rcases le_or_gt x (t.1 1) with h | h
    · exact Or.inr ⟨h, ht0⟩
    · exact Or.inl (bid_le_of_common hH hopt hx.1 hy0 (topBid_spec (hH 1) hy0).1
        (lowBid_spec (hH 0) hx.1).1 (hz.trans ((topBid_spec (hH 1) hx.1).1.mono (hH 1)
          (topBid_spec (hH 1) hy0).1 hx.1 hy.1)) (lt_of_le_of_ne ht0 ht) h)

/-- **Proposition 13.6** (Krishna, p. 199): suppose that `F_1` dominates `F_2` in terms of the
reverse hazard rate. In every symmetric equilibrium of the discriminatory auction with two bidders
and two units
* `b_1 = b_2` for all types near a point `(x, x)` with `0 < x < ω`;
* `b_1 > b_2` if the value of the first unit is at least `x > 0` and that of the second unit is
  small;
* if `b_1 > b_2` for some type, then also for all types with a higher first and a lower second
  value, so that the two regions are separated by a curve as in Figure 13.5;
* flat demands and downward sloping demands both have positive probability.

Assumptions that the book does not mention: the bids have no mass points (the book assumes
densities), the density of the values is bounded, and the bids are separable if `b_1 > b_2` in the
sense of `SeparableBids`. -/
theorem proposition_13_6 (hω : 0 < ω) (hμ : IsValueLaw ω 2 (μ.map (↑))) (hβ : Measurable β)
    (heq : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => valueBid).IsBNE fun _ => β) (hatom : ∀ k z, μ {t | (β t).1 k = z} = 0)
    (hsep : SeparableBids μ β) {C : ENNReal} (hC : C ≠ ⊤)
    (hbd : μ.map (↑) ≤ C • (volume : Measure (Fin 2 → ℝ))) {f₁ f₂ : ℝ → ℝ}
    (hR : ReverseHazardDominates ω (fun x => μ.real {t | t.1 0 ≤ x})
      (fun x => μ.real {t | t.1 1 ≤ x}) f₁ f₂) :
    (∀ x ∈ Set.Ioo 0 ω, ∃ δ > 0, ∀ t : valueSet ω 2, |t.1 0 - x| < δ → |t.1 1 - x| < δ →
      (β t).1 0 = (β t).1 1) ∧
    (∀ x > 0, ∃ δ > 0, ∀ t : valueSet ω 2, x ≤ t.1 0 → t.1 1 < δ → (β t).1 1 < (β t).1 0) ∧
    (∀ t t' : valueSet ω 2, (β t).1 1 < (β t).1 0 → t.1 0 < t'.1 0 → t'.1 1 < t.1 1 →
      (β t').1 1 < (β t').1 0) ∧
    0 < μ {t | (β t).1 0 = (β t).1 1} ∧ 0 < μ {t | (β t).1 1 < (β t).1 0} := by
  obtain ⟨hH, hle⟩ := symmetric_noAtoms hω hμ hβ heq hatom
  have hopt : OptimalBids μ β := fun t _ _ h12 h2 =>
    symmetric_optimal measurable_valueBid hβ heq (hle t) h12 h2
  have h1 : ∀ x ∈ Set.Ioo 0 ω, ∃ δ > 0, ∀ t : valueSet ω 2, |t.1 0 - x| < δ → |t.1 1 - x| < δ →
      (β t).1 0 = (β t).1 1 := fun x hx => by
    have h2 := equilibrium_aggression hμ hatom hH hopt hsep hC hbd hR hx
    obtain ⟨c, hc1, hc2⟩ := exists_between h2
    have e1 := (tendsto_right (hH 1) hx.1 fun y hy =>
      (topBid_spec (hH 1) (hx.1.trans hy)).1).eventually_lt_const hc1
    have e2 := (tendsto_left (hH 0) hx.1 fun y hy _ =>
      (lowBid_spec (hH 0) hy).1).eventually_const_lt hc2
    obtain ⟨y, hy1, hy2⟩ := (e1.and self_mem_nhdsWithin).exists
    obtain ⟨z, hz1, hz2⟩ := (e2.and (Ioo_mem_nhdsLT hx.1)).exists
    have hy2' : x < y := hy2
    refine ⟨min (y - x) (x - z), lt_min (sub_pos.2 hy2) (sub_pos.2 hz2.2), fun t h0 h3 => ?_⟩
    have h4 : t.1 0 < y := by linarith [(abs_lt.1 h0).2, min_le_left (y - x) (x - z)]
    have h5 : z < t.1 1 := by linarith [(abs_lt.1 h3).1, min_le_right (y - x) (x - z)]
    refine le_antisymm (not_lt.1 fun hlt => ?_) (le_first t).2
    obtain ⟨s0, s1⟩ := hsep t hlt
    have h6 := s0.mono (hH 1) (topBid_spec (hH 1) (hx.1.trans hy2')).1
      ((hz2.1.trans h5).trans_le (le_first (β := β) t).1) h4
    have h7 := (lowBid_spec (hH 0) hz2.1).1.mono (hH 0) s1 hz2.1 h5
    linarith
  have h2 := fun x (hx : x > 0) => claim_13_sloping hH hle hopt hx
  refine ⟨h1, h2, fun t t' ht h0 h3 => ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (le_first t').2 fun hflat => ?_
    obtain ⟨s0, s1⟩ := hsep t ht
    have p0 : 0 < t.1 0 := lt_of_le_of_ne (t.2.2 0).1 fun h => by
      have := hle t 0
      have := (β t).2.2 1
      linarith
    have p1 : 0 < t.1 1 := (t'.2.2 1).1.trans_lt h3
    rcases lt_or_ge ((β t').1 0) ((β t).1 0) with h | h
    · have e1 := s0.lt_of_gt (hH 1) p0 h0 ((β t').2.2 0) h
      linarith [hopt t' _ _ ((le_first t').2.trans h.le) ((β t').2.2 1)]
    · have e1 := s1.lt_of_lt (hH 0) p1 h3 (ht.trans_le (h.trans_eq hflat.symm))
      linarith [hopt t' _ _ (ht.le.trans h) s1.1]
  · obtain ⟨δ, hδ, h4⟩ := h1 (ω / 2) ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le (pos_of_isOpen hμ (U := {v | |v 0 - ω / 2| < δ} ∩ {v | |v 1 - ω / 2| < δ})
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
      ⟨fun _ => ω / 2, ⟨by simpa using hδ, by simpa using hδ⟩, fun _ _ _ => le_rfl,
        fun _ => ⟨by linarith, by linarith⟩⟩) (measure_mono fun t ht => h4 t ht.1 ht.2)
  · obtain ⟨δ, hδ, h4⟩ := h2 (ω / 2) (by linarith)
    refine lt_of_lt_of_le (pos_of_isOpen hμ (U := {v | ω / 2 < v 0} ∩ {v | v 1 < δ})
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
      ⟨![ω, 0], ⟨by simpa using by linarith, by simpa using hδ⟩, ?_, ?_⟩)
      (measure_mono fun t ht => h4 t (le_of_lt ht.1) ht.2)
    · refine Fin.antitone_iff_succ_le.2 fun i => ?_
      fin_cases i
      simpa using hω.le
    · exact Fin.forall_fin_two.2 ⟨⟨hω.le, le_rfl⟩, ⟨le_rfl, hω.le⟩⟩

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bidding the conditional expectation

Analytic part of Krishna, *Auction Theory*, §13.5.2 (p. 200). `L` is the distribution of a
nonnegative random variable `Y` without mass points (the value to be defeated), and
`conditionalMean L x = E[Y | Y < x]`.

* `conditionalMean_mem`, `conditionalMean_mono`, `conditionalMean_lt`: the bid is between `0` and
  the value, and increasing.
* `conditionalMean_optimal`: if the bid to be defeated is `E[Y | Y < y]` at `Y = y`, then no bid
  gives more than `E[(x - Y)^+]` to a bidder with the value `x`, and `conditionalMean L x` gives
  this.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory

variable {L : Measure ℝ} [IsProbabilityMeasure L]

/-- `E[Y | Y < x]` for a random variable `Y` with the distribution `L` (and `0` if `P(Y < x) = 0`).
-/
noncomputable def conditionalMean (L : Measure ℝ) (x : ℝ) : ℝ :=
  (∫ y in Set.Iio x, y ∂L) / L.real (Set.Iio x)

omit [IsProbabilityMeasure L] in
/-- If every initial segment that ends in `A` has at most the probability `c`, so has `A`. -/
theorem measure_le_of_initial [NullSingletonClass L] {A : Set ℝ} {c : ENNReal}
    (hdown : ∀ s ∈ A, ∀ r ≤ s, r ∈ A) (h : ∀ s ∈ A, L (Set.Iio s) ≤ c) : L A ≤ c := by
  by_cases hm : ∃ m ∈ A, ∀ s ∈ A, s ≤ m
  · obtain ⟨m, hmA, hmax⟩ := hm
    calc L A ≤ L (Set.Iic m) := measure_mono hmax
      _ = L (Set.Iio m) := measure_congr Iio_ae_eq_Iic.symm
      _ ≤ c := h m hmA
  · push Not at hm
    have h1 : A ⊆ ⋃ q : {q : ℚ // (q : ℝ) ∈ A}, Set.Iio ((q : ℚ) : ℝ) := fun s hs => by
      obtain ⟨u, hu, hsu⟩ := hm s hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsu
      exact Set.mem_iUnion.2 ⟨⟨q, hdown u hu _ hq2.le⟩, hq1⟩
    refine (measure_mono h1).trans ?_
    rw [Directed.measure_iUnion (Monotone.directed_le fun q r hqr => Set.Iio_subset_Iio (by
      exact_mod_cast hqr))]
    exact iSup_le fun q => h _ q.2

omit [IsProbabilityMeasure L] in
/-- Almost surely `Y` is not in the interior or at the left end of an interval of probability zero.
-/
theorem ae_interval_pos [NullSingletonClass L] :
    ∀ᵐ y ∂L, ∀ x, y < x → 0 < L (Set.Ico y x) := by
  have h1 : ∀ q : ℚ, ∀ᵐ y : ℝ ∂L, y < (q : ℝ) → 0 < L (Set.Ico y (q : ℝ)) := fun q => by
    set E : Set ℝ := {y | y < q ∧ L (Set.Ico y q) = 0} with hE
    have h2 : E ⊆ {sInf E} ∪ ⋃ r : {r : ℚ // L (Set.Ico (r : ℝ) (q : ℝ)) = 0},
        Set.Ico ((r : ℚ) : ℝ) q := fun y hy => by
      by_cases h3 : ∃ e ∈ E, e < y
      · obtain ⟨e, he, hey⟩ := h3
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hey
        exact Or.inr (Set.mem_iUnion.2 ⟨⟨r, measure_mono_null
          (Set.Ico_subset_Ico_left hr1.le) he.2⟩, hr2.le, hy.1⟩)
      · push Not at h3
        exact Or.inl (IsLeast.csInf_eq ⟨hy, h3⟩).symm
    have h3 : L E = 0 := measure_mono_null h2
      (measure_union_null (measure_singleton _) (measure_iUnion_null fun r => r.2))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with y hy hyq
    exact pos_iff_ne_zero.2 fun h0 => hy ⟨hyq, h0⟩
  filter_upwards [ae_all_iff.2 h1] with y hy x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
  exact (hy q hq1).trans_le (measure_mono (Set.Ico_subset_Ico_right hq2.le))

variable (h0 : ∀ᵐ y ∂L, 0 ≤ y)

include h0

theorem integrableOn_below (x : ℝ) : IntegrableOn (fun y => y) (Set.Iio x) L := by
  refine Integrable.of_bound aestronglyMeasurable_id |x| ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae h0] with y hy hy0
  have hy' : y < x := hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy0]
  exact hy'.le.trans (le_abs_self x)

omit h0 in
/-- The product of `P(Y < x)` and the conditional expectation is `E[Y; Y < x]`. -/
theorem conditionalMean_mul (x : ℝ) :
    L.real (Set.Iio x) * conditionalMean L x = ∫ y in Set.Iio x, y ∂L := by
  rcases eq_or_ne (L.real (Set.Iio x)) 0 with h | h
  · rw [h, zero_mul]
    rw [measureReal_eq_zero_iff] at h
    rw [Measure.restrict_eq_zero.2 h, integral_zero_measure]
  · exact mul_div_cancel₀ _ h

theorem conditionalMean_mem {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ conditionalMean L x ∧ conditionalMean L x ≤ x := by
  have h1 : 0 ≤ ∫ y in Set.Iio x, y ∂L := integral_nonneg_of_ae (ae_restrict_of_ae h0)
  refine ⟨div_nonneg h1 measureReal_nonneg, div_le_of_le_mul₀ measureReal_nonneg hx ?_⟩
  have h2 := setIntegral_mono_on (integrableOn_below h0 x)
    (integrableOn_const (C := x) (s := Set.Iio x) (measure_ne_top L _)) measurableSet_Iio
    fun y (hy : y < x) => hy.le
  rw [setIntegral_const, smul_eq_mul] at h2
  linarith

/-- The contribution of the values between `y` and `x`. -/
theorem conditionalMean_split {x y : ℝ} (hyx : y ≤ x) :
    L.real (Set.Iio x) * conditionalMean L x = L.real (Set.Iio y) * conditionalMean L y +
      ∫ z in Set.Ico y x, z ∂L ∧
        L.real (Set.Iio x) = L.real (Set.Iio y) + L.real (Set.Ico y x) := by
  have hd : Disjoint (Set.Iio y) (Set.Ico y x) :=
    Set.disjoint_left.2 fun z (h1 : z < y) h2 => absurd h2.1 (not_le.2 h1)
  have hu : Set.Iio x = Set.Iio y ∪ Set.Ico y x := (Set.Iio_union_Ico_eq_Iio hyx).symm
  constructor
  · rw [conditionalMean_mul, conditionalMean_mul, ← setIntegral_union hd measurableSet_Ico
      (integrableOn_below h0 y) ((integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self), ← hu]
  · rw [← measureReal_union hd measurableSet_Ico, ← hu]

theorem conditionalMean_mono_aux {x y : ℝ} :
    y * L.real (Set.Ico y x) ≤ ∫ z in Set.Ico y x, z ∂L ∧
      ((L {y} = 0 ∧ 0 < L (Set.Ico y x)) →
        y * L.real (Set.Ico y x) < ∫ z in Set.Ico y x, z ∂L) := by
  have hi : IntegrableOn (fun z => z) (Set.Ico y x) L :=
    (integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self
  have hc : IntegrableOn (fun _ => y) (Set.Ico y x) L := integrableOn_const (measure_ne_top L _)
  have h1 : ∫ z in Set.Ico y x, (z - y) ∂L =
      (∫ z in Set.Ico y x, z ∂L) - y * L.real (Set.Ico y x) := by
    rw [integral_sub hi hc, setIntegral_const, smul_eq_mul, mul_comm y]
  have hnn : ∀ᵐ z ∂(L.restrict (Set.Ico y x)), 0 ≤ z - y := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz using sub_nonneg.2 hz.1
  have h2 : 0 ≤ ∫ z in Set.Ico y x, (z - y) ∂L := integral_nonneg_of_ae hnn
  refine ⟨by linarith, fun h => ?_⟩
  have h3 : 0 < ∫ z in Set.Ico y x, (z - y) ∂L := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hi.sub hc)]
    rw [Measure.restrict_apply' measurableSet_Ico]
    refine h.2.trans_le ?_
    rw [← measure_sdiff_null h.1]
    exact measure_mono fun z hz => ⟨fun h4 => hz.2 (sub_eq_zero.1 h4), hz.1⟩
  linarith

/-- The conditional expectation increases with `x`. -/
theorem conditionalMean_mono {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    conditionalMean L y ≤ conditionalMean L x := by
  obtain ⟨h1, h2⟩ := conditionalMean_split h0 hyx
  have h3 := (conditionalMean_mono_aux (x := x) (y := y) h0).1
  have h4 := (conditionalMean_mem h0 hy).2
  have h5 : (0 : ℝ) ≤ L.real (Set.Ico y x) := measureReal_nonneg
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rcases (measureReal_nonneg (μ := L) (s := Set.Iio x)).eq_or_lt with h7 | h7
  · have h8 : (0 : ℝ) ≤ L.real (Set.Iio y) := measureReal_nonneg
    have h9 : L.real (Set.Iio y) = 0 := by linarith
    rw [conditionalMean, conditionalMean, h9, ← h7, div_zero, div_zero]
  · refine le_of_mul_le_mul_left ?_ h7
    rw [h1, h2]
    linarith

/-- It is strictly larger if `Y` has positive probability between `y` and `x`. -/
theorem conditionalMean_lt [NullSingletonClass L] {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hpos : 0 < L (Set.Ico y x)) : conditionalMean L y < conditionalMean L x := by
  obtain ⟨h1, h2⟩ := conditionalMean_split h0 hyx
  have h3 := (conditionalMean_mono_aux (x := x) (y := y) h0).2 ⟨measure_singleton _, hpos⟩
  have h5 : (0 : ℝ) < L.real (Set.Ico y x) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have h6 := mul_le_mul_of_nonneg_right (conditionalMean_mem h0 hy).2 h5.le
  have h7 : 0 < L.real (Set.Iio x) := by
    linarith [measureReal_nonneg (μ := L) (s := Set.Iio y)]
  refine lt_of_mul_lt_mul_left ?_ h7.le
  rw [h1, h2]
  linarith

/-- A bidder with the value `x` who has to defeat the bid `conditionalMean L Y` cannot do better
than to bid `conditionalMean L x`: for every bid `b`, even if all ties are won,
`P(conditionalMean L Y ≤ b) (x - b) ≤ P(Y < x) (x - conditionalMean L x)`. -/
theorem conditionalMean_optimal [NullSingletonClass L] {x b : ℝ} (hx : 0 ≤ x) (hbx : b ≤ x) :
    L.real {y | 0 ≤ y ∧ conditionalMean L y ≤ b} * (x - b) ≤
      L.real (Set.Iio x) * (x - conditionalMean L x) := by
  have hR : 0 ≤ L.real (Set.Iio x) * (x - conditionalMean L x) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.2 (conditionalMean_mem h0 hx).2)
  rcases hbx.eq_or_lt with h | h
  · rw [h, sub_self, mul_zero]; exact hR
  have hd : 0 < x - b := sub_pos.2 h
  rw [← le_div_iff₀ hd]
  set c := L.real (Set.Iio x) * (x - conditionalMean L x) / (x - b) with hc
  have hc0 : 0 ≤ c := div_nonneg hR hd.le
  set A : Set ℝ := {y | conditionalMean L (max y 0) ≤ b} with hA
  have h1 : ∀ s ∈ A, L (Set.Iio s) ≤ ENNReal.ofReal c := fun s hs => by
    rw [← ofReal_measureReal (measure_ne_top L _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total s 0 with hs0 | hs0
    · have : L (Set.Iio s) = 0 := measure_mono_null (t := {y | ¬ 0 ≤ y})
        (fun y (hy : y < s) h' => absurd (hy.trans_le hs0) (not_lt.2 h')) (ae_iff.1 h0)
      rw [measureReal_def, this]
      exact hc0
    have hs' : conditionalMean L s ≤ b := by
      have h2 : conditionalMean L (max s 0) ≤ b := hs
      rwa [max_eq_left hs0] at h2
    rw [hc, le_div_iff₀ hd]
    have h3 := mul_le_mul_of_nonneg_left hs' (measureReal_nonneg (μ := L) (s := Set.Iio s))
    rcases le_total s x with hsx | hsx
    · obtain ⟨e1, e2⟩ := conditionalMean_split h0 hsx
      have e3 : ∫ z in Set.Ico s x, z ∂L ≤ L.real (Set.Ico s x) * x := by
        have := setIntegral_mono_on ((integrableOn_below h0 x).mono_set Set.Ico_subset_Iio_self)
          (integrableOn_const (C := x) (s := Set.Ico s x) (measure_ne_top L _)) measurableSet_Ico
          fun y hy => hy.2.le
        rwa [setIntegral_const, smul_eq_mul] at this
      have e4 := conditionalMean_mem h0 hs0
      have e5 : L.real (Set.Iio s) * (x - conditionalMean L s) ≤
          L.real (Set.Iio x) * (x - conditionalMean L x) := by
        rw [mul_sub, mul_sub, e1, e2]; linarith
      by_cases hb : conditionalMean L s ≤ b
      · exact (mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg).trans e5
      · exact absurd hs' hb
    · obtain ⟨e1, e2⟩ := conditionalMean_split h0 hsx
      have e3 := (conditionalMean_mono_aux (x := s) (y := x) h0).1
      rw [mul_sub, mul_sub]
      rw [e1] at h3
      have e4 : L.real (Set.Iio s) * x = L.real (Set.Iio x) * x + x * L.real (Set.Ico x s) := by
        rw [e2]; ring
      linarith
  have h2 := measure_le_of_initial (L := L) (A := A) (fun s hs r hr =>
    (conditionalMean_mono h0 (le_max_right _ _) (max_le_max hr le_rfl)).trans hs) h1
  have h3 : L.real {y | 0 ≤ y ∧ conditionalMean L y ≤ b} ≤ L.real A :=
    measureReal_mono fun y hy => by
      change conditionalMean L (max y 0) ≤ b
      rw [max_eq_left hy.1]; exact hy.2
  exact h3.trans (ENNReal.toReal_le_of_le_ofReal hc0 h2)

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The discriminatory auction with single-unit demand

Krishna, *Auction Theory*, §13.5.2 (p. 200): `N` symmetric bidders, each with use for one unit, and
`K < N` units.

* `competing_single`: the bid to be defeated for the first unit is the `K`-th highest bid of the
  rivals.
* `claim_13_single_discriminatory`: bidding `E[Y_K | Y_K < x]`, where `Y_K` is the `K`-th highest of
  `N - 1` values, is an equilibrium; all bid vectors with `K` bids are allowed as deviations.
* `claim_13_single_discriminatory_efficient`: this equilibrium is efficient.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- An increasing function of the `k`-th highest value is the `k`-th highest value of the
function. -/
theorem orderStat_comp_monotone {κ : Type*} [Fintype κ] {g : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card κ) {x : κ → ℝ} (h0 : ∀ j, 0 ≤ x j) (hg : MonotoneOn g (Set.Ici 0)) :
    orderStat k (fun j => g (x j)) = g (orderStat k x) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩]
  exact orderStat_eq_of_antitone (x := fun j => g (x j)) e
    (fun i j hij => hg (h0 _) (h0 _) (he hij)) ⟨m, by omega⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

omit [DecidableEq ι] in
theorem card_rivals [DecidableEq ι] (i : ι) : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  simp

/-- If every rival bids for one unit only and there are at least `K` rivals, the bid that has to be
defeated for the first unit is the `K`-th highest bid of the rivals. -/
theorem competing_single [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (b : ι → {b : ℝ // 0 ≤ b}) (i : ι) :
    competing (fun j => (oneUnitBid K (b j)).1) i (Fin.rev ⟨0, hK⟩) =
      orderStat K fun j : {j // j ≠ i} => (b j).1 := by
  have hc := card_rivals i
  have hK' : ((Fin.rev (⟨0, hK⟩ : Fin K) : Fin K) : ℕ) + 1 = K := by
    rw [Fin.val_rev]; change K - (0 + 1) + 1 = K; omega
  have hcard : ∀ y : ℝ, 0 ≤ y →
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y < (oneUnitBid K (b c.1)).1 c.2).card =
        (Finset.univ.filter fun j : {j // j ≠ i} => y < (b j).1).card := fun y hy => by
    refine (Finset.card_bij (fun j _ => (j, (⟨0, hK⟩ : Fin K))) (fun j hj => ?_)
      (fun j _ j' _ h => congrArg Prod.fst h) fun c hc => ?_).symm
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2.trans_eq (oneUnitBid_first (f := ⟨0, hK⟩) rfl (b j)).symm⟩
    · rw [Finset.mem_filter] at hc
      have h1 : (c.2 : ℕ) = 0 := by
        by_contra h
        have h2 := hc.2
        rw [oneUnitBid_zero _ _ h] at h2
        exact absurd h2 (not_lt.2 hy)
      refine ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl (Fin.ext h1.symm)⟩
      exact hc.2.trans_eq (oneUnitBid_first h1 _)
  have hiff : ∀ y : ℝ, 0 ≤ y →
      (competing (fun j => (oneUnitBid K (b j)).1) i (Fin.rev ⟨0, hK⟩) ≤ y ↔
      orderStat K (fun j : {j // j ≠ i} => (b j).1) ≤ y) := fun y hy => by
    unfold competing
    rw [hK', orderStat_le_iff (by omega) (le_card_rivalBids i), orderStat_le_iff (by omega)
      (by omega), hcard y hy]
  have h1 : 0 ≤ orderStat K fun j : {j // j ≠ i} => (b j).1 := by
    obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (b j).1
    rw [hj]; exact (b j).2
  exact le_antisymm ((hiff _ h1).2 le_rfl)
    ((hiff _ (competing_nonneg (fun j => (oneUnitBid K (b j)).2.2) i _)).1 le_rfl)

variable (ν : Measure {b : ℝ // 0 ≤ b}) [IsProbabilityMeasure ν]

/-- The distribution of `Y_K`, the `K`-th highest of `n` independent draws from `ν`. -/
noncomputable def kthLaw (n K : ℕ) : Measure ℝ := orderStatLaw (ν.map (↑)) n K

omit [DecidableEq ι] in
theorem kthLaw_eq [DecidableEq ι] (i : ι) (K : ℕ) : kthLaw ν (Fintype.card ι - 1) K =
    (Measure.pi fun _ : ι => ν).map fun x => orderStat K fun j : {j // j ≠ i} => (x j).1 := by
  have hp : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  rw [kthLaw, ← map_orderStat_pi _ (card_rivals i)]
  have h1 : MeasurePreserving (fun (x : ι → {b : ℝ // 0 ≤ b}) (j : {j // j ≠ i}) => (x j).1)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν.map (↑)) :=
    (measurePreserving_pi _ _ fun _ : {j // j ≠ i} =>
      measurable_subtype_coe.measurePreserving ν).comp
        (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν)
          fun j => j ≠ i))
  rw [← h1.map_eq, Measure.map_map (measurable_orderStat K) h1.measurable]
  rfl

theorem isProbabilityMeasure_kthLaw (n K : ℕ) : IsProbabilityMeasure (kthLaw ν n K) :=
  have : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  isProbabilityMeasure_orderStatLaw _ n K

omit [DecidableEq ι] in
/-- `Y_K` is nonnegative. -/
theorem kthLaw_nonneg [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) :
    ∀ᵐ y ∂(kthLaw ν (Fintype.card ι - 1) K), 0 ≤ y := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  rw [kthLaw_eq ν i, ae_map_iff hm.aemeasurable measurableSet_Ici]
  refine ae_of_all _ fun x => ?_
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
    fun j : {j // j ≠ i} => (x j).1
  rw [hj]; exact (x j).2

omit [DecidableEq ι] in
/-- `Y_K` has no mass points if the values have none. -/
theorem kthLaw_noAtoms [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) : NullSingletonClass (kthLaw ν (Fintype.card ι - 1) K) := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  refine ⟨fun z => ?_⟩
  rw [kthLaw_eq ν i, Measure.map_apply hm (measurableSet_singleton z)]
  refine measure_mono_null (t := ⋃ j : ι, {x | (x j).1 = z}) (fun x hx => ?_)
    (measure_iUnion_null fun j => ?_)
  · obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (x j).1
    exact Set.mem_iUnion.2 ⟨j, hj.symm.trans hx⟩
  · exact (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.preimage_null (hν z)

omit [DecidableEq ι] in
/-- If a value has positive probability of being in `[y, x)`, so has `Y_K`. -/
theorem kthLaw_pos [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) {x y : ℝ}
    (h : 0 < ν {t | t.1 ∈ Set.Ico y x}) :
    0 < kthLaw ν (Fintype.card ι - 1) K (Set.Ico y x) := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hc := card_rivals i
  have hm : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  rw [kthLaw_eq ν i, Measure.map_apply hm measurableSet_Ico]
  have h1 : 0 < Measure.pi (fun _ : ι => ν) (Set.univ.pi fun _ => {t | t.1 ∈ Set.Ico y x}) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => h.ne')
  refine h1.trans_le (measure_mono fun u hu => ?_)
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
    fun j : {j // j ≠ i} => (u j).1
  change (orderStat K fun j : {j // j ≠ i} => (u j).1) ∈ Set.Ico y x
  rw [hj]
  exact hu j (Set.mem_univ _)

/-! ### The equilibrium -/

/-- The bid `E[Y_K | Y_K < x]`, where `Y_K` is the `K`-th highest of the `N - 1` other values. -/
noncomputable def kthMeanBid (N K : ℕ) (x : {b : ℝ // 0 ≤ b}) : {b : ℝ // 0 ≤ b} :=
  ⟨max (conditionalMean (kthLaw ν (N - 1) K) x.1) 0, le_max_right _ _⟩

omit [DecidableEq ι] in
theorem kthMeanBid_eq [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (x : {b : ℝ // 0 ≤ b}) : (kthMeanBid ν (Fintype.card ι) K x).1 =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K) x.1 := by
  classical
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  exact max_eq_left (conditionalMean_mem (kthLaw_nonneg ν hK hN) x.2).1

theorem measurable_oneUnitBid : Measurable (oneUnitBid K) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun k => by
    by_cases hk : (k : ℕ) < 1
    · simpa only [hk, ↓reduceIte] using measurable_subtype_coe
    · simpa only [hk, ↓reduceIte] using measurable_const)

omit [DecidableEq ι] in
theorem measurable_kthMeanBid [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) :
    Measurable (kthMeanBid ν (Fintype.card ι) K) := by
  classical
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have h1 : Measurable fun y : ℝ => conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (max y 0) :=
    Monotone.measurable fun y z hyz => conditionalMean_mono (kthLaw_nonneg ν hK hN)
      (le_max_right _ _) (max_le_max hyz le_rfl)
  refine Measurable.subtype_mk ?_
  have h2 : (fun x : {b : ℝ // 0 ≤ b} =>
      max (conditionalMean (kthLaw ν (Fintype.card ι - 1) K) x.1) 0) = fun x =>
        max (conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (max x.1 0)) 0 :=
    funext fun x => by rw [max_eq_left x.2]
  rw [h2]
  exact (h1.comp measurable_subtype_coe).max measurable_const

/-- The first bid to be defeated has the distribution of `E[Y_K | Y_K < y]` at `y = Y_K`. -/
theorem kthMeanBid_rival [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι) (i : ι)
    (x : ι → {b : ℝ // 0 ≤ b}) :
    rivalBid (fun _ : ι => fun t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
        (Fin.rev ⟨0, hK⟩) x =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K)
        (orderStat K fun j : {j // j ≠ i} => (x j).1) := by
  have := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hc := card_rivals i
  unfold rivalBid
  rw [competing_single hK hN (fun j => kthMeanBid ν (Fintype.card ι) K (x j)) i]
  simp only [kthMeanBid_eq ν hK hN]
  exact orderStat_comp_monotone (by omega) (by omega) (fun j => (x j).2)
    fun a ha b _ hab => conditionalMean_mono (kthLaw_nonneg ν hK hN) ha hab

/-- **p. 200** (Krishna), §13.5.2: `N` bidders with use for one unit draw their values independently
from one distribution without mass points, and `K < N` units are sold. Then bidding
`β(x) = E[Y_K | Y_K < x]` for one unit is a symmetric equilibrium of the discriminatory auction. It
is optimal for every value among all bid vectors. -/
theorem claim_13_single_discriminatory [Nontrivial ι] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
      fun _ => oneUnitBid K).IsBNE
        fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) := by
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  set L := kthLaw ν (Fintype.card ι - 1) K with hL
  set β : ι → {b : ℝ // 0 ≤ b} → BidVec K :=
    fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) with hβdef
  have hβ : ∀ i, Measurable (β i) := fun _ =>
    measurable_oneUnitBid.comp (measurable_kthMeanBid ν hK hN)
  intro i t a
  set f : Fin K := ⟨0, hK⟩ with hf
  have hval : ∀ _ : ι, Measurable (oneUnitBid K) := fun _ => measurable_oneUnitBid
  have hm := measurable_rivalBid hβ i (Fin.rev f)
  have hY : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  -- events in terms of `Y_K`
  have hev : ∀ s : Set ℝ, MeasurableSet s → (Measure.pi fun _ : ι => ν).real
      {x | orderStat K (fun j : {j // j ≠ i} => (x j).1) ∈ s} = L.real s := fun s hs => by
    rw [hL, kthLaw_eq ν i, measureReal_def, measureReal_def,
      Measure.map_apply hY hs]
    rfl
  have g := integral_bidGain (P := Measure.pi fun _ : ι => ν) hm
  have u := integral_unitTie (P := Measure.pi fun _ : ι => ν) hm
  have hx0 : ∀ k : Fin K, (k : ℕ) ≠ 0 → (oneUnitBid K t).1 k = 0 := oneUnitBid_zero t
  have hxf : (oneUnitBid K t).1 f = t.1 := oneUnitBid_first rfl t
  have hbf : (β i t).1 f = conditionalMean L t.1 :=
    (oneUnitBid_first rfl _).trans (kthMeanBid_eq ν hK hN t)
  have hmem := conditionalMean_mem h0 t.2
  -- the equilibrium payoff
  have hlow : L.real (Set.Iio t.1) * (t.1 - conditionalMean L t.1) ≤
      ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).interim β i t (β i t) := by
    rw [interim_eq_integral discriminatory_isMeasurable _ hval hβ]
    refine le_trans ?_ (integral_mono (g ((oneUnitBid K t).1 f) ((β i t).1 f)).1
      (integrable_discriminatory_payoff _ hβ i _ (β i t)) fun x => ?_)
    · rw [(g _ _).2, hxf, hbf]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hmem.2)
      rw [← hev _ measurableSet_Iio]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      have h1 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ z,
          (orderStat K fun j : {j // j ≠ i} => (x j).1) < z →
          0 < L (Set.Ico (orderStat K fun j : {j // j ≠ i} => (x j).1) z) := by
        have h2 := ae_interval_pos (L := L)
        rw [hL, kthLaw_eq ν i] at h2
        rw [hL, kthLaw_eq ν i]
        exact ae_of_ae_map hY.aemeasurable h2
      filter_upwards [h1] with x hx (hlt : orderStat K _ < t.1)
      have h3 : 0 ≤ orderStat K fun j : {j // j ≠ i} => (x j).1 := by
        have hc := card_rivals i
        obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
          fun j : {j // j ≠ i} => (x j).1
        rw [hj]; exact (x j).2
      exact (kthMeanBid_rival ν hK hN i x).trans_lt
        (conditionalMean_lt h0 h3 hlt.le (hx _ hlt))
    · have h1 := le_discriminatory_payoff_units (bidsWith_antitone (playAt β x) i (β i t)) i
        (x := (oneUnitBid K t).1) fun l _ => by
          rw [bidsWith_self]
          by_cases hl : (l : ℕ) = 0
          · rw [show l = f from Fin.ext hl, hxf, hbf]; exact hmem.2
          · rw [hx0 l hl]; exact (oneUnitBid_zero _ l hl).le
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.sum_eq_single f]
      · rw [competing_bidsWith, bidsWith_self]
      · intro l _ hl
        have hl0 : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
        have h2 : (β i t).1 l = 0 := oneUnitBid_zero _ l hl0
        rw [bidsWith_self, hx0 l hl0, h2, bidGain, sub_self, ite_self]
      · exact fun h => absurd (Finset.mem_univ f) h
  refine le_trans ?_ hlow
  -- every other bid vector
  have hub : ((discriminatory ι K).privateGame (SignalStructure.indep fun _ : ι => ν)
      fun _ => oneUnitBid K).interim β i t a ≤
      (Measure.pi fun _ : ι => ν).real {x | rivalBid β i (Fin.rev f) x < a.1 f} * (t.1 - a.1 f) +
      (Measure.pi fun _ : ι => ν).real {x | rivalBid β i (Fin.rev f) x = a.1 f} *
        max (t.1 - a.1 f) 0 := by
    rw [interim_eq_integral discriminatory_isMeasurable _ hval hβ, ← hxf, ← (g _ _).2,
      ← (u _ _).2, ← integral_add (g _ _).1 (u _ _).1]
    refine integral_mono (integrable_discriminatory_payoff _ hβ i _ a)
      ((g _ _).1.add (u _ _).1) fun x => ?_
    refine (discriminatory_payoff_le_units (bidsWith_antitone (playAt β x) i a) i _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
    refine (add_le_add le_rfl (Finset.sum_nonpos fun l hl => ?_)).trans_eq (add_zero _) |>.trans ?_
    · have hl0 : (l : ℕ) ≠ 0 := fun h => (Finset.mem_erase.1 hl).1 (Fin.ext h)
      rw [bidsWith_self, hx0 l hl0, bidGain, unitTie, zero_sub, max_eq_right
        (neg_nonpos.2 (a.2.2 l)), ite_self, add_zero]
      split_ifs
      exacts [neg_nonpos.2 (a.2.2 l), le_rfl]
    · rw [competing_bidsWith, bidsWith_self]
  refine hub.trans ?_
  rcases le_or_gt (a.1 f) t.1 with h | h
  · rw [max_eq_left (sub_nonneg.2 h), ← add_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h))
      (conditionalMean_optimal h0 t.2 h)
    have hd : Disjoint {x | rivalBid β i (Fin.rev f) x < a.1 f}
        {x | rivalBid β i (Fin.rev f) x = a.1 f} :=
      Set.disjoint_left.2 fun x (h1 : rivalBid β i (Fin.rev f) x < a.1 f)
        (h2 : rivalBid β i (Fin.rev f) x = a.1 f) => h1.ne h2
    have he : MeasurableSet {x | rivalBid β i (Fin.rev f) x = a.1 f} :=
      hm (measurableSet_singleton _)
    rw [← measureReal_union hd he]
    have hAe : MeasurableSet {y : ℝ | 0 ≤ y ∧ conditionalMean L y ≤ a.1 f} := by
      have h5 : {y : ℝ | 0 ≤ y ∧ conditionalMean L y ≤ a.1 f} =
          Set.Ici 0 ∩ {y | conditionalMean L (max y 0) ≤ a.1 f} := by
        ext y
        refine and_congr_right fun (hy : 0 ≤ y) => ?_
        rw [Set.mem_ofPred_eq, max_eq_left hy]
      rw [h5]
      refine measurableSet_Ici.inter (measurableSet_le (Monotone.measurable fun y z hyz => ?_)
        measurable_const)
      exact conditionalMean_mono h0 (le_max_right _ _) (max_le_max hyz le_rfl)
    rw [← hev _ hAe]
    refine measureReal_mono fun x hx => ?_
    have h6 : rivalBid β i (Fin.rev f) x ≤ a.1 f := by
      rcases hx with hx | hx
      · exact le_of_lt hx
      · exact le_of_eq hx
    refine ⟨?_, (kthMeanBid_rival ν hK hN i x).symm.trans_le h6⟩
    have hc := card_rivals i
    obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K) (by omega) (by omega)
      fun j : {j // j ≠ i} => (x j).1
    rw [hj]; exact (x j).2
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (by linarith)).trans
      (mul_nonneg measureReal_nonneg (sub_nonneg.2 hmem.2))

/-- **p. 200** (Krishna), §13.5.2: "since all bidders follow the same strategy, the `K` highest bids
come from bidders with the `K` highest values; so with single-unit demand, the auction is
efficient", almost surely and for every way of breaking ties. -/
theorem claim_13_single_discriminatory_efficient [Nontrivial ι] (hK : 0 < K)
    (hN : K < Fintype.card ι) (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ S : Finset (ι × Fin K),
      IsWinning (fun j => (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K (x j))).1) S →
        IsEfficientAlloc (fun j => (oneUnitBid K (x j)).1) (units S) := by
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  have hp : IsProbabilityMeasure (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hna : NullSingletonClass (ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)) := ⟨fun z => by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton z)]
    exact hν z⟩
  -- almost surely higher values lead to higher bids
  have h1 : ∀ᵐ t ∂ν, 0 < t.1 ∧ ∀ z, t.1 < z → 0 < ν {s | s.1 ∈ Set.Ico t.1 z} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hν 0),
      ae_of_ae_map measurable_subtype_coe.aemeasurable
        (ae_interval_pos (L := ν.map ((↑) : {b : ℝ // 0 ≤ b} → ℝ)))] with t ht0 ht
    refine ⟨lt_of_le_of_ne t.2 (Ne.symm ht0), fun z hz => ?_⟩
    have h2 := ht z hz
    rwa [Measure.map_apply measurable_subtype_coe measurableSet_Ico] at h2
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ j, 0 < (x j).1 ∧
      ∀ z, (x j).1 < z → 0 < ν {s | s.1 ∈ Set.Ico (x j).1 z} := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ j,
      0 < ν {s | s.1 ∈ Set.Ico 0 (x j).1} := by
    have h4 : ν {t | ν {s | s.1 ∈ Set.Ico 0 t.1} = 0} = 0 := by
      have h5 := cdf_zero_null (P := ν) measurable_subtype_coe hν
      refine measure_mono_null (fun t ht => ?_) h5
      have ht' : ν {s | s.1 ∈ Set.Ico 0 t.1} = 0 := ht
      refine (measureReal_eq_zero_iff).2 (measure_mono_null (fun s (hs : s.1 ≤ t.1) => ?_)
        (measure_union_null ht' (hν t.1)))
      exact (lt_or_eq_of_le hs).imp (fun h => ⟨s.2, h⟩) id
    exact ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.ae
        ((measure_eq_zero_iff_ae_notMem.1 h4).mono fun t ht => pos_iff_ne_zero.2 ht)
  filter_upwards [h2, h3] with x hx hx' S hS
  have hbid : ∀ j, (kthMeanBid ν (Fintype.card ι) K (x j)).1 =
      conditionalMean (kthLaw ν (Fintype.card ι - 1) K) (x j).1 := fun j =>
    kthMeanBid_eq ν hK hN (x j)
  have hpos : ∀ j, 0 < (kthMeanBid ν (Fintype.card ι) K (x j)).1 := fun j => by
    rw [hbid]
    exact (conditionalMean_mem h0 le_rfl).1.trans_lt
      (conditionalMean_lt h0 le_rfl (x j).2 (kthLaw_pos ν hK hN (hx' j)))
  have hW : IsWinning (fun j => (oneUnitBid K (x j)).1) S := by
    refine ⟨hS.card, fun s hs t ht => ?_⟩
    have h4 := hS.le s hs t ht
    by_cases ht0 : (t.2 : ℕ) = 0
    · rw [oneUnitBid_first ht0] at h4
      by_cases hs0 : (s.2 : ℕ) = 0
      · rw [oneUnitBid_first hs0, hbid, hbid] at h4
        rw [oneUnitBid_first ht0, oneUnitBid_first hs0]
        refine not_lt.1 fun hlt => absurd h4 (not_le.2 ?_)
        exact conditionalMean_lt h0 (x s.1).2 hlt.le
          (kthLaw_pos ν hK hN ((hx s.1).2 _ hlt))
      · rw [oneUnitBid_zero _ _ hs0] at h4
        exact absurd h4 (not_le.2 (hpos t.1))
    · rw [oneUnitBid_zero _ _ ht0]
      exact (oneUnitBid K (x s.1)).2.2 _
  exact hW.isEfficientAlloc (fun j => (oneUnitBid K (x j)).2.1) fun j => (oneUnitBid K (x j)).2.2

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An equilibrium of the uniform-price auction with learning opportunities

An example for the discussion of Krishna, *Auction Theory*, pp. 180 and 186-187. Two units, two
bidders, independent private values from the same distribution: a type is a kind `k` and a number
`u`, where `k` has four equally likely values and `u` is uniform on `[0, 1]`. The values and the
bids are

* kind `0`: values `(u, 0)`, bids `(u, 0)`;
* kind `1`: values `(10, 0)`, bids `(10, 0)`;
* kind `2`: values `(2 + u, 2)`, bids `(2 + u, 1)`;
* kind `3`: values `(10, 8)`, bids `(10, 3)`.

`kindBid_isBNE`: this is an equilibrium of the uniform-price auction, optimal for every type.
`EnglishNonequivalence` shows that no equilibrium of the English auction is outcome equivalent to
it.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- The types: a kind and a number in `[0, 1]`. -/
abbrev KindType := Fin 4 × unitInterval

/-- The first value, which is also the first bid. -/
noncomputable def kindFirst (t : KindType) : ℝ := ![(t.2 : ℝ), 10, 2 + t.2, 10] t.1

/-- The second bid, a function of the kind. -/
noncomputable def kindSecond (k : Fin 4) : ℝ := ![0, 0, 1, 3] k

/-- The second value, a function of the kind. -/
noncomputable def kindMarginal (k : Fin 4) : ℝ := ![0, 0, 2, 8] k

theorem kind_bounds (t : KindType) : kindSecond t.1 ≤ kindFirst t ∧ 0 ≤ kindSecond t.1 ∧
    kindMarginal t.1 ≤ kindFirst t ∧ kindSecond t.1 ≤ kindMarginal t.1 ∧ kindFirst t ≤ 10 := by
  obtain ⟨k, u, hu0, hu1⟩ := t
  fin_cases k
  · change (0 : ℝ) ≤ u ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ u ∧ (0 : ℝ) ≤ 0 ∧ u ≤ 10
    exact ⟨hu0, le_rfl, hu0, le_rfl, by linarith⟩
  · change (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 0 ∧ (10 : ℝ) ≤ 10
    norm_num
  · change (1 : ℝ) ≤ 2 + u ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 + u ∧ (1 : ℝ) ≤ 2 ∧ 2 + u ≤ 10
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change (3 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 3 ∧ (8 : ℝ) ≤ 10 ∧ (3 : ℝ) ≤ 8 ∧ (10 : ℝ) ≤ 10
    norm_num

/-- The bids. -/
noncomputable def kindBid (t : KindType) : BidVec 2 :=
  pairBid (kindFirst t) (kindSecond t.1) (kind_bounds t).1 (kind_bounds t).2.1

/-- The values. -/
noncomputable def kindValue (t : KindType) : BidVec 2 :=
  pairBid (kindFirst t) (kindMarginal t.1) (kind_bounds t).2.2.1
    ((kind_bounds t).2.1.trans (kind_bounds t).2.2.2.1)

/-- The distribution of the types. -/
noncomputable def kindLaw : Measure KindType :=
  (4 : ENNReal)⁻¹ • Measure.sum fun k : Fin 4 => (volume : Measure unitInterval).map (Prod.mk k)

theorem measurable_kindFirst : Measurable kindFirst :=
  measurable_from_prod_countable_right fun k => by
    fin_cases k <;> simp only [kindFirst] <;> dsimp <;> fun_prop

theorem measurable_kindPair (g : Fin 4 → ℝ) (h : ∀ t : KindType, g t.1 ≤ kindFirst t)
    (h' : ∀ t : KindType, 0 ≤ g t.1) :
    Measurable fun t => pairBid (kindFirst t) (g t.1) (h t) (h' t) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact measurable_kindFirst
  · exact (measurable_of_finite g).comp measurable_fst

theorem measurable_kindBid : Measurable kindBid := measurable_kindPair _ _ _

theorem measurable_kindValue : Measurable kindValue := measurable_kindPair _ _ _

theorem ae_kindLaw {P : KindType → Prop} :
    (∀ᵐ t ∂kindLaw, P t) ↔ ∀ k, ∀ᵐ u ∂(volume : Measure unitInterval), P (k, u) := by
  rw [kindLaw, Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_sum_iff]
  exact forall_congr' fun k => (measurableEmbedding_prodMk_left k).ae_map_iff

theorem isProbabilityMeasure_kindLaw : IsProbabilityMeasure kindLaw := by
  constructor
  rw [kindLaw, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have h : ∀ k : Fin 4, (volume : Measure unitInterval).map (Prod.mk k) Set.univ = 1 := fun k => by
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Expectations over the types. -/
theorem integral_kindLaw {g : KindType → ℝ} (hg : Integrable g kindLaw) :
    ∫ t, g t ∂kindLaw = (∑ k : Fin 4, ∫ u : unitInterval, g (k, u)) / 4 := by
  have h1 : Integrable g (Measure.sum fun k : Fin 4 =>
      (volume : Measure unitInterval).map (Prod.mk k)) :=
    (integrable_smul_measure (c := (4 : ENNReal)⁻¹) (by simp) (by simp)).1 hg
  rw [kindLaw, integral_smul_measure, integral_sum_measure h1, tsum_fintype]
  simp only [(measurableEmbedding_prodMk_left _).integral_map]
  rw [smul_eq_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- The basic integral over `u`. -/
theorem integral_kind_step (A : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ u : unitInterval, (if (u : ℝ) < b then A - 2 * (u : ℝ) else 0) =
      A * min b 1 - min b 1 ^ 2 := by
  have hm0 : 0 ≤ min b 1 := le_min hb zero_le_one
  have h1 : ∫ u : unitInterval, (if (u : ℝ) < b then A - 2 * (u : ℝ) else 0) =
      ∫ u in Set.Icc (0 : ℝ) 1, (if u < b then A - 2 * u else 0) :=
    integral_subtype measurableSet_Icc fun u : ℝ => if u < b then A - 2 * u else 0
  have h2 : ∫ u in Set.Icc (0 : ℝ) 1, (if u < b then A - 2 * u else 0) =
      ∫ u in Set.Ioo (0 : ℝ) (min b 1), (A - 2 * u) := by
    rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases h3 : u ∈ Set.Ioo (0 : ℝ) (min b 1)
    · have h4 := lt_min_iff.1 h3.2
      simp [Set.indicator, h3.1, h4.1, h4.2, lt_min_iff]
    · by_cases h5 : u ∈ Set.Ioo (0 : ℝ) 1
      · have h6 : ¬ u < b := fun h => h3 ⟨h5.1, lt_min h h5.2⟩
        simp [Set.indicator, h6, lt_min_iff]
      · simp only [Set.indicator, h3, h5, ↓reduceIte]
  rw [h1, h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm0,
    intervalIntegral.integral_sub (by simp)
      ((by fun_prop : Continuous fun u : ℝ => 2 * u).intervalIntegrable _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-! ### The second unit -/

/-- The bid of the rival that has to be defeated for the second unit, and for the first one. -/
theorem kindBid_rival (y : KindType) : (kindBid y).1 (Fin.rev 1) = kindFirst y ∧
    (kindBid y).1 (Fin.rev 0) = kindSecond y.1 ∧ prevRival kindBid 1 y = kindSecond y.1 ∧
      prevRival kindBid 0 y = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem measurable_kindSecond : Measurable fun t : KindType => kindSecond t.1 :=
  (measurable_of_finite kindSecond).comp measurable_fst

/-- The contribution of the second unit, if its value is `x` and the bid for it is `b`. -/
noncomputable def kindGain (x b : ℝ) : ℝ :=
  (((x + b) * min b 1 - min b 1 ^ 2 - b) + ((if 10 < b then x + b - 20 else 0) - b) +
    ((x + b - 4) * min (max (b - 2) 0) 1 - min (max (b - 2) 0) 1 ^ 2 - max (b - 1) 0) +
      ((if 10 < b then x + b - 20 else 0) - max (b - 3) 0)) / 4

theorem kindGain_eq {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ 10) :
    ∫ y, unitSurplus 1 x b (kindFirst y) (kindSecond y.1) ∂kindLaw = kindGain x b ∧
      ∫ y, unitTie x b (kindFirst y) ∂kindLaw = 0 := by
  have := isProbabilityMeasure_kindLaw
  have hi := unitValue_eq (P := kindLaw) measurable_kindFirst measurable_kindSecond
    (fun t => (kind_bounds t).2.1.trans (kind_bounds t).1) (fun t => (kind_bounds t).2.1) 1 x hb
  have hstep : ∀ A c : ℝ, 0 ≤ c → Integrable (fun u : unitInterval =>
      if (u : ℝ) < c then A - 2 * (u : ℝ) else 0) := fun A c _ => by
    have hm : Measurable fun u : unitInterval => if (u : ℝ) < c then A - 2 * (u : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        (measurable_const.sub (measurable_subtype_coe.const_mul 2)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (|A| + 2) (Filter.Eventually.of_forall
      fun u => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith [u.2.1] : 0 ≤ 2 * (u : ℝ))]
      linarith [u.2.2]
    · rw [abs_zero]; positivity
  constructor
  · rw [integral_kindLaw hi.1, Fin.sum_univ_four, kindGain]
    have e0 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (0, u)) (kindSecond 0) =
        (x + b) * min b 1 - min b 1 ^ 2 - b := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (0, u)) (kindSecond 0) =
          (if (u : ℝ) < b then x + b - 2 * (u : ℝ) else 0) - b := fun u => by
        change (if (u : ℝ) < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * (u : ℝ) else 0) -
          ((1 : ℕ) : ℝ) * max (b - 0) 0 = _
        rw [sub_zero, max_eq_left hb]
        push_cast
        split_ifs <;> ring
      simp only [h1]
      rw [integral_sub (hstep _ _ hb) (integrable_const _), integral_kind_step _ hb]
      simp
    have e1 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (1, u)) (kindSecond 1) =
        (if 10 < b then x + b - 20 else 0) - b := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (1, u)) (kindSecond 1) =
          (if 10 < b then x + b - 20 else 0) - b := fun u => by
        change (if 10 < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * 10 else 0) -
          ((1 : ℕ) : ℝ) * max (b - 0) 0 = _
        rw [sub_zero, max_eq_left hb]
        push_cast
        split_ifs <;> ring
      simp only [h1]
      simp
    have e2 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (2, u)) (kindSecond 2) =
        (x + b - 4) * min (max (b - 2) 0) 1 - min (max (b - 2) 0) 1 ^ 2 - max (b - 1) 0 := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (2, u)) (kindSecond 2) =
          (if (u : ℝ) < max (b - 2) 0 then x + b - 4 - 2 * (u : ℝ) else 0) - max (b - 1) 0 :=
        fun u => by
          change (if 2 + (u : ℝ) < b then x + ((1 : ℕ) : ℝ) * b -
            (((1 : ℕ) : ℝ) + 1) * (2 + (u : ℝ)) else 0) - ((1 : ℕ) : ℝ) * max (b - 1) 0 = _
          have h2 : (2 + (u : ℝ) < b) = ((u : ℝ) < max (b - 2) 0) := propext ⟨fun h =>
            lt_max_of_lt_left (by linarith), fun h => by
              rcases lt_max_iff.1 h with h | h
              · linarith
              · exact absurd h (not_lt.2 u.2.1)⟩
          simp only [h2]
          push_cast
          split_ifs <;> ring
      simp only [h1]
      rw [integral_sub (hstep _ _ (le_max_right _ _)) (integrable_const _),
        integral_kind_step _ (le_max_right _ _)]
      simp
    have e3 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (3, u)) (kindSecond 3) =
        (if 10 < b then x + b - 20 else 0) - max (b - 3) 0 := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (3, u)) (kindSecond 3) =
          (if 10 < b then x + b - 20 else 0) - max (b - 3) 0 := fun u => by
        change (if 10 < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * 10 else 0) -
          ((1 : ℕ) : ℝ) * max (b - 3) 0 = _
        push_cast
        split_ifs <;> ring
      simp only [h1]
      simp
    rw [e0, e1, e2, e3]
  · refine integral_eq_zero_of_ae (ae_kindLaw.2 fun k => ?_)
    have hne : ∀ z : ℝ, ∀ᵐ u : unitInterval, (u : ℝ) ≠ z := fun z => by
      have h1 : Set.Subsingleton {u : unitInterval | (u : ℝ) = z} := fun u hu v hv =>
        Subtype.ext (hu.trans hv.symm)
      exact measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero _)
    have h10 : ∀ c, c = b → 10 ≤ c → max (x - b) 0 = 0 := fun c h h' => max_eq_right (by linarith)
    fin_cases k
    · filter_upwards [hne b] with u hu using ite_eq_right hu
    · refine Filter.Eventually.of_forall fun u => ?_
      change (if (10 : ℝ) = b then max (x - b) 0 else 0) = 0
      split_ifs with h
      exacts [h10 _ h le_rfl, rfl]
    · filter_upwards [hne (b - 2)] with u hu
      refine ite_eq_right fun h : 2 + (u : ℝ) = b => hu (by linarith)
    · refine Filter.Eventually.of_forall fun u => ?_
      change (if (10 : ℝ) = b then max (x - b) 0 else 0) = 0
      split_ifs with h
      exacts [h10 _ h le_rfl, rfl]

/-- The bids for the second unit are optimal. -/
theorem kindGain_le (k : Fin 4) {b : ℝ} (hb : 0 ≤ b) :
    kindGain (kindMarginal k) b ≤ kindGain (kindMarginal k) (kindSecond k) := by
  have key : ∀ x s : ℝ, (x = 0 ∧ s = 0) ∨ (x = 2 ∧ s = 1) ∨ (x = 8 ∧ s = 3) →
      kindGain x b ≤ kindGain x s := by
    rintro x s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> unfold kindGain <;>
      refine div_le_div_of_nonneg_right ?_ (by norm_num) <;> norm_num
    all_goals
      rcases le_total b 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith : b - 2 ≤ 0),
          max_eq_right (by linarith : b - 1 ≤ 0), max_eq_right (by linarith : b - 3 ≤ 0),
          ite_eq_right (by linarith : ¬ 10 < b)]
        norm_num
        nlinarith
      · rw [min_eq_right h1, max_eq_left (by linarith : 0 ≤ b - 1)]
        rcases le_total b 2 with h2 | h2
        · rw [max_eq_right (by linarith : b - 2 ≤ 0), max_eq_right (by linarith : b - 3 ≤ 0),
            ite_eq_right (by linarith : ¬ 10 < b)]
          norm_num
          nlinarith
        · rw [max_eq_left (by linarith : 0 ≤ b - 2)]
          rcases le_total b 3 with h3 | h3
          · rw [min_eq_left (by linarith : b - 2 ≤ 1), max_eq_right (by linarith : b - 3 ≤ 0),
              ite_eq_right (by linarith : ¬ 10 < b)]
            nlinarith
          · rw [min_eq_right (by linarith : 1 ≤ b - 2), max_eq_left (by linarith : 0 ≤ b - 3)]
            split_ifs <;> linarith
  refine key _ _ ?_
  fin_cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- **The uniform-price equilibrium.** The bids are optimal for every type among all bid vectors. -/
theorem kindBid_isBNE :
    haveI := isProbabilityMeasure_kindLaw
    ((uniformPrice (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      fun _ => kindValue).IsBNE fun _ => kindBid := by
  have := isProbabilityMeasure_kindLaw
  refine (IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn kindLaw
    measurable_kindValue measurable_kindBid (C := 10) (fun t l => ?_) Set.univ (fun t _ l => ?_)
      fun t _ l b hb => ?_)
  · have h := kind_bounds t
    fin_cases l
    · exact h.2.2.2.2
    · exact h.1.trans h.2.2.2.2
  · have h := kind_bounds t
    fin_cases l
    · exact le_rfl
    · exact h.2.2.2.1
  · have hc0 : ∀ y : KindType, 0 ≤ kindSecond y.1 := fun y => (kind_bounds y).2.1
    fin_cases l
    · have hv := fun {b : ℝ} (hb : 0 ≤ b) => unitValue_eq (P := kindLaw)
        measurable_kindSecond (c' := fun _ => 0) measurable_const hc0 (fun _ => le_rfl) 0
          (kindFirst t) hb
      change unitValue kindLaw (fun y => kindSecond y.1) (fun _ => 0) 0 (kindFirst t) b ≤
        ∫ y : KindType, unitSurplus 0 (kindFirst t) (kindFirst t) (kindSecond y.1) 0 ∂kindLaw
      rw [← (hv hb).2.2, ← integral_add (hv hb).1 (hv hb).2.1]
      refine integral_mono ((hv hb).1.add (hv hb).2.1) (hv ((hc0 t).trans (kind_bounds t).1)).1
        fun y => ?_
      simp only [unitSurplus, unitTie, Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul,
        add_zero]
      rcases lt_trichotomy (kindSecond y.1) b with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.ne]
        split_ifs with h'
        · linarith
        · linarith
      · rw [ite_eq_right h.not_lt, ite_eq_left h, h]
        split_ifs with h'
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
      · rw [ite_eq_right h.not_gt, ite_eq_right h.ne']
        split_ifs with h' <;> linarith
    · have hx : kindMarginal t.1 ≤ 10 := (kind_bounds t).2.2.1.trans (kind_bounds t).2.2.2.2
      have hv := unitValue_eq (P := kindLaw) measurable_kindFirst measurable_kindSecond
        (fun t => (kind_bounds t).2.1.trans (kind_bounds t).1) (fun t => (kind_bounds t).2.1) 1
          (kindMarginal t.1) hb
      change unitValue kindLaw kindFirst (fun y => kindSecond y.1) 1 (kindMarginal t.1) b ≤
        ∫ y : KindType, unitSurplus 1 (kindMarginal t.1) (kindSecond t.1) (kindFirst y)
          (kindSecond y.1) ∂kindLaw
      rw [← hv.2.2, (kindGain_eq hb hx).1, (kindGain_eq hb hx).2, add_zero,
        (kindGain_eq (hc0 t) hx).1]
      exact kindGain_le t.1 hb

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# English auctions of two units between two bidders

Preparations for `EnglishNonequivalence` (Krishna, *Auction Theory*, pp. 180 and 186-187): what can
be said about an ascending auction of two units between two bidders with arbitrary strategies, if
the first event is that bidder `j` gives up exactly one unit at the price `0` (`oneClosed j`).

`SameOutcome`: an English auction has the outcome of a uniform-price auction.
-/

namespace Krishna.MultiunitPrivate

/-- The English auction with the strategies `σ` has an outcome of the uniform-price auction with the
bids `b`: the price is the same, and however ties are broken in the English auction, everybody gets
the same number of units as in the uniform-price auction with some set of winning bids. -/
def SameOutcome {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι] (σ : ι → ClockStrategy ι K)
    (b : ι → Fin K → ℝ) : Prop :=
  endPrice σ = clearingPrice b ∧
    ∀ S ∈ ascendingSales σ, ∃ T, IsWinning b T ∧ ∀ i, units S i = units T i

/-- The state in which bidder `j` has given up one unit at the price `0`, and nothing else has
happened. -/
noncomputable def oneClosed (j : Fin 2) : UnitClock (Fin 2) 2 :=
  ⟨fun c => if c = (j, 1) then some 0 else none, 0⟩

theorem mem_openClaims_oneClosed (j : Fin 2) (c : Fin 2 × Fin 2) :
    c ∈ openClaims (oneClosed j) ↔ c ≠ (j, 1) := by
  rw [mem_openClaims]
  simp only [oneClosed]
  split_ifs with h <;> simp [h]

theorem openClaims_oneClosed (j : Fin 2) :
    openClaims (oneClosed j) = {(j + 1, 0), (j + 1, 1), (j, 0)} := by
  ext c
  rw [mem_openClaims_oneClosed]
  revert c j
  decide

theorem card_openClaims_oneClosed (j : Fin 2) : (openClaims (oneClosed j)).card = 3 := by
  rw [openClaims_oneClosed]
  revert j
  decide

/-- The claims that can be the last ones after `oneClosed j`. -/
theorem oneClosed_pairs (j : Fin 2) :
    (j + 1, (0 : Fin 2)) ≠ (j + 1, 1) ∧ (j + 1, (0 : Fin 2)) ≠ (j, 0) ∧
      units ({(j + 1, 0), (j + 1, 1)} : Finset (Fin 2 × Fin 2)) (j + 1) = 2 ∧
        units ({(j + 1, 0), (j, 0)} : Finset (Fin 2 × Fin 2)) (j + 1) = 1 := by
  revert j
  decide

theorem oneClosed_ne_start (j : Fin 2) : clockStart (Fin 2) 2 0 ≠ oneClosed j := fun h => by
  have h1 := congrFun (congrArg UnitClock.exit h) (j, 1)
  simp [clockStart, oneClosed] at h1

variable {ρ : Fin 2 → ClockStrategy (Fin 2) 2}

theorem ascendingPath_zero : ascendingPath ρ 0 = clockStart (Fin 2) 2 0 := rfl

/-- The first event takes place at the price `0` if a second claim is closed at the start. -/
theorem first_price_zero {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0) :
    (ascendingPath ρ 1).price = 0 ∧ (j, 1) ∉ openClaims (ascendingPath ρ 1) := by
  have h1 : closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) (j, 1) = 0 := by
    rw [closingPlan, ascendingPlan]
    simp only [h]
    exact max_self 0
  have h2 : nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) = 0 :=
    nextPrice_eq _ (by rw [openClaims_start]; exact Finset.mem_univ _) h1
      fun d _ => le_max_left _ _
  refine ⟨h2, fun h3 => ?_⟩
  exact ((mem_openClaims_step _).1 h3).2 (h1.trans h2.symm)

/-- If the auction ends at the price `0`, somebody gives up a unit at the start. -/
theorem exists_closed_at_start (h : endPrice ρ = 0) :
    ∃ j, (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0 := by
  have h0 := zero_lt_ascendingEnd (K := 2) (by norm_num) ρ
  have h1 : nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) ≤ 0 :=
    (clockPath_price_mono (ascendingPlan ρ) (clockStart (Fin 2) 2 0) h0).trans_eq h
  obtain ⟨c, -, hc⟩ := exists_nextPrice (ascendingPlan ρ) (s := clockStart (Fin 2) 2 0)
    (by rw [openClaims_start]; exact Finset.univ_nonempty)
  refine ⟨c.1, le_antisymm ?_ ((ρ c.1 _).2.2 1)⟩
  have h2 : (ρ c.1 (clockStart (Fin 2) 2 0)).1 c.2 ≤ 0 :=
    (le_max_right _ _).trans (hc.symm.le.trans h1)
  exact ((ρ c.1 _).2.1 (Fin.le_last c.2)).trans h2

/-- If the auction ends at a positive price and bidder `j` gives up a unit at the start, he does not
win two units. -/
theorem units_le_one_of_closed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0)
    (hp : 0 < endPrice ρ) {S : Finset (Fin 2 × Fin 2)} (hS : S ∈ ascendingSales ρ) :
    1 < ascendingEnd ρ ∧ units S j ≤ 1 := by
  obtain ⟨h1, h2⟩ := first_price_zero h
  have h0 := zero_lt_ascendingEnd (K := 2) (by norm_num) ρ
  have h3 : 1 < ascendingEnd ρ := by
    refine lt_of_le_of_ne h0 fun h4 => hp.ne' ?_
    rw [endPrice, ← h4]
    exact h1
  refine ⟨h3, ?_⟩
  have h4 : (j, 1) ∉ S := fun h5 => h2 (openClaims_path_anti (ascendingPlan ρ)
    (clockStart (Fin 2) 2 0) (show 1 ≤ ascendingEnd ρ - 1 by omega)
      ((mem_ascendingSales.1 hS).2.2 h5))
  have h5 : S.filter (fun c => c.1 = j) ⊆ {(j, 0)} := fun c hc => by
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    rw [Finset.mem_singleton]
    refine Prod.ext hc2 ?_
    rcases Fin.exists_fin_two.1 ⟨c.2, rfl⟩ with h6 | h6
    · exact h6
    · exact absurd hc1 ((Prod.ext hc2 h6 : c = (j, 1)) ▸ h4)
  exact (Finset.card_le_card h5).trans_eq (Finset.card_singleton _)

/-- If the auction ends at a positive price and bidder `j` gives up a unit at the start, the state
after the first event is `oneClosed j`, and the auction ends with the second event. -/
theorem path_one_of_closed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0)
    (hp : 0 < endPrice ρ) : ascendingPath ρ 1 = oneClosed j := by
  obtain ⟨h1, h2⟩ := first_price_zero h
  obtain ⟨S, hS⟩ := ascendingSales_nonempty (K := 2) (by norm_num) ρ
  have h3 := (units_le_one_of_closed h hp hS).1
  have h4 : 2 < (openClaims (ascendingPath ρ 1)).card := lt_card_of_lt_stopRound _ _ h3
  have h5 : openClaims (ascendingPath ρ 1) = Finset.univ.erase (j, 1) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => Finset.mem_erase.2
      ⟨fun h6 => h2 (h6 ▸ hc), Finset.mem_univ _⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact h4
  have h6 : (ascendingPath ρ 1).exit = (oneClosed j).exit := by
    funext c
    by_cases hc : c = (j, 1)
    · have h7 := exit_step_of_closed (ascendingPlan ρ) (s := clockStart (Fin 2) 2 0) (c := c)
        (by rw [openClaims_start]; exact Finset.mem_univ _) (hc ▸ h2)
      refine h7.trans ?_
      simp only [oneClosed, hc, ↓reduceIte]
      exact congrArg some h1
    · have h7 : c ∈ openClaims (ascendingPath ρ 1) := by
        rw [h5]; exact Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩
      rw [mem_openClaims.1 h7]
      simp only [oneClosed, hc, ↓reduceIte]
  calc ascendingPath ρ 1 = ⟨(ascendingPath ρ 1).exit, (ascendingPath ρ 1).price⟩ := rfl
    _ = oneClosed j := by rw [h6, h1]; rfl

/-- The end of the auction after `oneClosed j`. -/
theorem end_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j) :
    ascendingEnd ρ = 2 ∧ endPrice ρ = nextPrice (ascendingPlan ρ) (oneClosed j) ∧
      ∀ S ∈ ascendingSales ρ, S.card = 2 ∧
        openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) ⊆ S ∧
          S ⊆ openClaims (oneClosed j) := by
  have h3 : (openClaims (oneClosed j)).card = 3 :=
    card_openClaims_oneClosed j
  have hs : ascendingPath ρ 2 = clockStep (ascendingPlan ρ) (oneClosed j) := by rw [← h]; rfl
  have h4 := card_openClaims_step_lt (ascendingPlan ρ) (s := oneClosed j)
    (Finset.card_pos.1 (by omega))
  have h5 : ascendingEnd ρ = 2 := by
    refine stopRound_eq (t := 1) _ _ ?_ ?_
    · change 2 < (openClaims (ascendingPath ρ 1)).card
      rw [h]; omega
    · change (openClaims (ascendingPath ρ 2)).card ≤ 2
      rw [hs]; omega
  refine ⟨h5, by rw [endPrice, h5, hs]; rfl, fun S hS => ?_⟩
  obtain ⟨h6, h7, h8⟩ := mem_ascendingSales.1 hS
  rw [h5] at h7 h8
  exact ⟨h6, hs ▸ h7, h ▸ h8⟩

/-- The price at which bidder `j` gives up his other unit is not below the final price, and it is
equal to it if he does not get any unit. -/
theorem plan_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j) :
    endPrice ρ ≤ (ρ j (oneClosed j)).1 0 ∧
      ((∃ S ∈ ascendingSales ρ, units S j = 0) → (ρ j (oneClosed j)).1 0 = endPrice ρ) := by
  obtain ⟨-, h2, h3⟩ := end_of_oneClosed h
  have h4 : (j, 0) ∈ openClaims (oneClosed j) := by
    rw [mem_openClaims_oneClosed]
    simp
  have h5 : closingPlan (ascendingPlan ρ) (oneClosed j) (j, 0) = (ρ j (oneClosed j)).1 0 :=
    max_eq_right ((ρ j (oneClosed j)).2.2 0)
  refine ⟨h2.trans_le ((nextPrice_le _ h4).trans_eq h5), fun ⟨S, hS, hu⟩ => ?_⟩
  by_contra hne
  have h6 : (j, 0) ∈ S := (h3 S hS).2.1 ((mem_openClaims_step _).2
    ⟨h4, fun h7 => hne (h5.symm.trans (h7.trans h2.symm))⟩)
  exact absurd hu (Finset.card_pos.2 (show (S.filter fun c => c.1 = j).Nonempty from
    ⟨(j, 0), Finset.mem_filter.2 ⟨h6, rfl⟩⟩)).ne'

/-- After `oneClosed j` the other bidder plans to give up one unit at the price `1` and to keep the
other one. If bidder `j` gives up before that, his opponent gets both units at that price. Otherwise
each bidder gets a unit at the price `1`. -/
theorem outcome_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j)
    (h0 : (ρ (j + 1) (oneClosed j)).1 0 = 1000) (h1 : (ρ (j + 1) (oneClosed j)).1 1 = 1) :
    ((ρ j (oneClosed j)).1 0 < 1 → endPrice ρ = (ρ j (oneClosed j)).1 0 ∧
      ∀ S ∈ ascendingSales ρ, units S (j + 1) = 2) ∧
    (1 < (ρ j (oneClosed j)).1 0 → endPrice ρ = 1 ∧
      ∀ S ∈ ascendingSales ρ, units S (j + 1) = 1) := by
  obtain ⟨-, h2, h3⟩ := end_of_oneClosed h
  have hm : ∀ c, c ∈ openClaims (oneClosed j) ↔ c = (j + 1, 0) ∨ c = (j + 1, 1) ∨ c = (j, 0) :=
    fun c => by rw [openClaims_oneClosed]; simp
  have c0 : closingPlan (ascendingPlan ρ) (oneClosed j) (j + 1, 0) = 1000 := by
    rw [closingPlan, ascendingPlan]; simp only [h0]
    exact max_eq_right (show (0 : ℝ) ≤ 1000 by norm_num)
  have c1 : closingPlan (ascendingPlan ρ) (oneClosed j) (j + 1, 1) = 1 := by
    rw [closingPlan, ascendingPlan]; simp only [h1]
    exact max_eq_right zero_le_one
  have c2 : closingPlan (ascendingPlan ρ) (oneClosed j) (j, 0) = (ρ j (oneClosed j)).1 0 :=
    max_eq_right ((ρ j (oneClosed j)).2.2 0)
  have hsale : ∀ S ∈ ascendingSales ρ, ∀ a b : Fin 2 × Fin 2, a ≠ b →
      a ∈ openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) →
        b ∈ openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) → S = {a, b} := by
    intro S hS a b hab ha hb
    refine (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_).symm
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact (h3 S hS).2.1 ha
      · rw [Finset.mem_singleton.1 hc]; exact (h3 S hS).2.1 hb
    · rw [Finset.card_pair hab, (h3 S hS).1]
  obtain ⟨n1, n2, u1, u2⟩ := oneClosed_pairs j
  constructor
  · intro hq
    have hn : nextPrice (ascendingPlan ρ) (oneClosed j) = (ρ j (oneClosed j)).1 0 :=
      nextPrice_eq _ ((hm _).2 (Or.inr (Or.inr rfl))) c2 fun d hd => by
        rcases (hm d).1 hd with rfl | rfl | rfl
        · rw [c0]; linarith
        · rw [c1]; exact hq.le
        · rw [c2]
    refine ⟨h2.trans hn, fun S hS => ?_⟩
    rw [hsale S hS _ _ n1
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inl rfl), by rw [c0, hn]; linarith⟩)
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inr (Or.inl rfl)), by rw [c1, hn]; exact hq.ne'⟩)]
    exact u1
  · intro hq
    have hn : nextPrice (ascendingPlan ρ) (oneClosed j) = 1 :=
      nextPrice_eq _ ((hm _).2 (Or.inr (Or.inl rfl))) c1 fun d hd => by
        rcases (hm d).1 hd with rfl | rfl | rfl
        · rw [c0]; norm_num
        · rw [c1]
        · rw [c2]; exact hq.le
    refine ⟨h2.trans hn, fun S hS => ?_⟩
    rw [hsale S hS _ _ n2
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inl rfl), by rw [c0, hn]; norm_num⟩)
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inr (Or.inr rfl)), by rw [c2, hn]; exact hq.ne'⟩)]
    exact u2

/-- If the first event is not that bidder `j` gives up a unit at the price `0`, the state
`oneClosed j` does not occur in the course of the auction. -/
theorem path_ne_oneClosed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 ≠ 0) (t : ℕ) :
    ascendingPath ρ t ≠ oneClosed j := by
  intro h1
  have h2 := card_openClaims_path_le (ascendingPlan ρ) (clockStart (Fin 2) 2 0) t
  change (openClaims (ascendingPath ρ t)).card ≤ 2 * 2 - t at h2
  have h3 : (openClaims (oneClosed j)).card = 3 := card_openClaims_oneClosed j
  rw [h1, h3] at h2
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · exact oneClosed_ne_start j h1
  · have h4 : (j, 1) ∉ openClaims (clockStep (ascendingPlan ρ) (clockStart (Fin 2) 2 0)) := by
      change (j, 1) ∉ openClaims (ascendingPath ρ 1)
      rw [h1, mem_openClaims_oneClosed]; simp
    have h5 : closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) (j, 1) =
        nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) := by
      by_contra h6
      exact h4 ((mem_openClaims_step _).2 ⟨by rw [openClaims_start]; exact Finset.mem_univ _, h6⟩)
    have h6 : (ascendingPath ρ 1).price = 0 := by rw [h1]; rfl
    exact h ((max_eq_right ((ρ j (clockStart (Fin 2) 2 0)).2.2 1)).symm.trans (h5.trans h6))

/-- Strategies that agree in all states that occur lead to the same auction. -/
theorem ascending_congr {ρ' : Fin 2 → ClockStrategy (Fin 2) 2}
    (h : ∀ t i, ρ' i (ascendingPath ρ t) = ρ i (ascendingPath ρ t)) :
    ascendingSales ρ' = ascendingSales ρ ∧ endPrice ρ' = endPrice ρ := by
  have h1 : ∀ t, ascendingPath ρ' t = ascendingPath ρ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : closingPlan (ascendingPlan ρ') (ascendingPath ρ t) =
          closingPlan (ascendingPlan ρ) (ascendingPath ρ t) := funext fun c => by
        rw [closingPlan, closingPlan, ascendingPlan, ascendingPlan, h t c.1]
      have h3 : clockStep (ascendingPlan ρ') (ascendingPath ρ t) =
          clockStep (ascendingPlan ρ) (ascendingPath ρ t) := by
        unfold clockStep nextPrice
        rw [h2]
      change clockStep (ascendingPlan ρ') (ascendingPath ρ' t) = _
      rw [ih, h3]
      rfl
  have h2 : ascendingEnd ρ' = ascendingEnd ρ := by
    unfold ascendingEnd stopRound
    refine congrArg sInf (Set.ext fun t => ?_)
    change (openClaims (ascendingPath ρ' t)).card ≤ 2 ↔ (openClaims (ascendingPath ρ t)).card ≤ 2
    rw [h1]
  refine ⟨?_, by rw [endPrice, endPrice, h2, h1]⟩
  ext S
  rw [mem_ascendingSales, mem_ascendingSales, h2, h1, h1]

/-- The first event depends only on the plans at the start. -/
theorem path_one_congr {ρ' : Fin 2 → ClockStrategy (Fin 2) 2}
    (h : ∀ i, ρ' i (clockStart (Fin 2) 2 0) = ρ i (clockStart (Fin 2) 2 0)) :
    ascendingPath ρ' 1 = ascendingPath ρ 1 := by
  have h2 : closingPlan (ascendingPlan ρ') (clockStart (Fin 2) 2 0) =
      closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) := funext fun c => by
    rw [closingPlan, closingPlan, ascendingPlan, ascendingPlan, h c.1]
  change clockStep (ascendingPlan ρ') (clockStart (Fin 2) 2 0) =
    clockStep (ascendingPlan ρ) (clockStart (Fin 2) 2 0)
  unfold clockStep nextPrice
  rw [h2]

end Krishna.MultiunitPrivate

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A uniform-price equilibrium that no English auction equilibrium reproduces

Krishna, *Auction Theory*, pp. 186-187: every equilibrium of a sealed-bid auction is said to be
outcome equivalent to an equilibrium of the corresponding open auction (with a remark on p. 180 that
with private values the information released by the open auction is irrelevant).

`claim_13_english_equivalence_printed_false` refutes this for the uniform-price and the English
auction: in the symmetric undominated equilibrium `kindBid` of `LearningExample`, no profile of
strategies of the English auction that has the same outcomes for almost all types is an equilibrium.

The reason: two bidders of the kinds `0` and `1` get one unit each at the price `0`. Hence one of
the bidders, say `j`, gives up a unit at once if he is of such a kind, and only then. If his
opponent is of kind `3`, he learns this. Against kind `1` he would rather give up a unit at the
price `1` than, as in the uniform-price auction, at the price `3`; and this does not cost anything
against kind `0`, who gives up at a price below `1`. In the sealed-bid auction the second bid `3` is
needed against kind `2`, but this kind has been ruled out.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Two independent types -/

theorem fin_two_add (j : Fin 2) : j + 1 + 1 = j ∧ j + 1 ≠ j := by
  revert j
  decide

theorem ae_two_types {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : (Fin 2 → X) → Prop} (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => μ), A x) (i : Fin 2) :
    ∀ᵐ t ∂μ, ∀ᵐ y ∂μ, ∀ x, x i = t → x (i + 1) = y → A x := by
  have h1 := (measurePreserving_piFinTwo fun _ : Fin 2 => μ).symm.quasiMeasurePreserving.ae h
  have h2 : ∀ (z : X × X) (x : Fin 2 → X), x 0 = z.1 → x 1 = z.2 →
      (MeasurableEquiv.piFinTwo fun _ : Fin 2 => X).symm z = x := fun z x h3 h4 => by
    rw [MeasurableEquiv.symm_apply_eq]
    exact Prod.ext h3.symm h4.symm
  fin_cases i
  · filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht
    filter_upwards [ht] with y hy x hx hx'
    exact h2 (t, y) x hx hx' ▸ hy
  · have h3 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with t ht
    filter_upwards [ht] with y hy x hx hx'
    exact h2 (y, t) x hx' hx ▸ hy

/-- If a payoff is almost surely a function of the rival's type, the interim expected payoff is the
expectation of this function. -/
theorem integral_post_two {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : (Fin 2 → X) → ℝ} {g : X → ℝ} (hg : Measurable g)
    (i : Fin 2) (t : X) (h : ∀ᵐ y ∂μ, ∀ x, x i = t → x (i + 1) = y → F x = g y) :
    ∫ x, F x ∂((SignalStructure.indep fun _ : Fin 2 => μ).post i t) = ∫ y, g y ∂μ := by
  have hne := (fin_two_add i).2
  have hm : MeasurePreserving (fun x : Fin 2 → X => x (i + 1))
      ((SignalStructure.indep fun _ : Fin 2 => μ).post i t) μ := by
    refine ⟨measurable_pi_apply _, ?_⟩
    change ((Measure.pi fun _ : Fin 2 => μ).map fun x => Function.update x i t).map _ = μ
    rw [Measure.map_map (measurable_pi_apply _) measurable_update_left]
    have h1 : ((fun x : Fin 2 → X => x (i + 1)) ∘ fun x => Function.update x i t) =
        Function.eval (i + 1) := funext fun x => Function.update_of_ne hne _ _
    rw [h1]
    exact (measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)).map_eq
  have h2 : ∀ᵐ x ∂((SignalStructure.indep fun _ : Fin 2 => μ).post i t), F x = g (x (i + 1)) := by
    filter_upwards [((SignalStructure.indep fun _ : Fin 2 => μ).post_spec i).own t,
      hm.quasiMeasurePreserving.ae h] with x h3 h4
    exact h4 x h3 rfl
  rw [integral_congr_ae h2]
  have h3 := integral_map (μ := (SignalStructure.indep fun _ : Fin 2 => μ).post i t)
    hm.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [← h3, hm.map_eq]

/-! ### Outcomes of the uniform-price auction -/

/-- Two units, two bidders: the outcome if bidder `i` wins both units, and if each gets one. -/
theorem uniform_two_outcome {b : Fin 2 → Fin 2 → ℝ} (hb : ∀ k, Antitone (b k)) (i : Fin 2)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning b T) :
    (b (i + 1) 0 < b i 1 → units T i = 2 ∧ clearingPrice b = b (i + 1) 0) ∧
      (b i 1 < b (i + 1) 0 → b (i + 1) 1 < b i 0 →
        units T i = 1 ∧ clearingPrice b = max (b i 1) (b (i + 1) 1)) := by
  have hc : ∀ k, competing b i k = b (i + 1) k :=
    competing_of_two hb (fin_two_add i).2 (by clear hT; revert i; decide)
  constructor
  · intro h
    have h1 : units T i = 2 := (claim_12_units_iff b hb i le_rfl).2 ⟨fun k hk => by
      obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hc]; exact h, fun k hk => absurd hk k.2.ne⟩ T hT
    exact ⟨h1, ((claim_12_price_a hb hT (i := i) (k := 1) (by simpa using h1)).2 rfl).trans (hc _)⟩
  · intro h h'
    have h1 : units T i = 1 := (claim_12_units_iff b hb i one_le_two).2 ⟨fun k hk => by
      obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [hc]; exact h', fun k hk => by
        obtain rfl : k = 1 := Fin.ext (by simpa using hk)
        rw [hc]; exact h⟩ T hT
    refine ⟨h1, ((claim_12_price_a hb hT (i := i) (k := 0) (by simpa using h1)).1 1 rfl).trans ?_⟩
    rw [hc]; rfl

/-- The outcome of the English auction, if it is the same as in the uniform-price auction and
the latter does not depend on the tie-breaking. -/
theorem SameOutcome.payoff {ρ : Fin 2 → ClockStrategy (Fin 2) 2} {b : Fin 2 → Fin 2 → ℝ}
    (h : SameOutcome ρ b) {i : Fin 2} {n : ℕ} {p : ℝ}
    (hT : ∀ T, IsWinning b T → units T i = n ∧ clearingPrice b = p) :
    endPrice ρ = p ∧ (∀ S ∈ ascendingSales ρ, units S i = n) ∧
      ∀ v : ℕ → ℝ, englishPayoff ρ i v = v n - n * p := by
  have h1 : endPrice ρ = p := by
    obtain ⟨T, hT'⟩ := exists_isWinning b
    exact h.1.trans (hT T hT').2
  have h2 : ∀ S ∈ ascendingSales ρ, units S i = n := fun S hS => by
    obtain ⟨T, hT1, hT2⟩ := h.2 S hS
    rw [hT2 i, (hT T hT1).1]
  exact ⟨h1, h2, fun v => saleAverage_eq (ascendingSales_nonempty (by norm_num) ρ) fun S hS => by
    rw [h2 S hS, h1]⟩

/-- The profile of bids at given types. -/
noncomputable def kindBids (x : Fin 2 → KindType) : Fin 2 → Fin 2 → ℝ := fun k => (kindBid (x k)).1

theorem kindBids_antitone (x : Fin 2 → KindType) (k : Fin 2) : Antitone (kindBids x k) :=
  (kindBid (x k)).2.1

/-- The outcomes for a bidder of kind `3`. -/
theorem kind_three_outcome {x : Fin 2 → KindType} {i : Fin 2} {u : unitInterval}
    (hi : x i = (3, u)) {y : KindType} (hy : x (i + 1) = y) (hy1 : (y.2 : ℝ) < 1)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning (kindBids x) T) :
    units T i = ![2, 1, 2, 1] y.1 ∧
      clearingPrice (kindBids x) = ![(y.2 : ℝ), 3, 2 + y.2, 3] y.1 := by
  obtain ⟨h1, h2⟩ := uniform_two_outcome (kindBids_antitone x) i hT
  have e0 : kindBids x i 0 = 10 := by rw [kindBids, hi]; rfl
  have e1 : kindBids x i 1 = 3 := by rw [kindBids, hi]; rfl
  have f0 : kindBids x (i + 1) 0 = kindFirst y := by rw [kindBids, hy]; rfl
  have f1 : kindBids x (i + 1) 1 = kindSecond y.1 := by rw [kindBids, hy]; rfl
  rw [e1, f0] at h1 h2
  rw [e0, f1] at h2
  obtain ⟨k, v⟩ := y
  change (v : ℝ) < 1 at hy1
  fin_cases k
  · exact h1 (show (v : ℝ) < 3 by linarith)
  · have h3 := h2 (show (3 : ℝ) < 10 by norm_num) (show (0 : ℝ) < 10 by norm_num)
    exact ⟨h3.1, h3.2.trans (max_eq_left (show (0 : ℝ) ≤ 3 by norm_num))⟩
  · exact h1 (show 2 + (v : ℝ) < 3 by linarith)
  · have h3 := h2 (show (3 : ℝ) < 10 by norm_num) (show (3 : ℝ) < 10 by norm_num)
    exact ⟨h3.1, h3.2.trans (max_self 3)⟩

/-- Two bidders with a demand for one unit get one unit each at the price `0`. -/
theorem kind_single_price {x : Fin 2 → KindType} {T : Finset (Fin 2 × Fin 2)}
    (hT : IsWinning (kindBids x) T) (hx : ∀ i, ((x i).1 = 0 ∨ (x i).1 = 1) ∧ 0 < ((x i).2 : ℝ)) :
    clearingPrice (kindBids x) = 0 := by
  have h1 : ∀ i, 0 < kindBids x i 0 ∧ kindBids x i 1 = 0 := fun i => by
    have h0 := hx i
    change 0 < kindFirst (x i) ∧ kindSecond (x i).1 = 0
    generalize x i = z at h0
    obtain ⟨k, v⟩ := z
    obtain ⟨rfl | rfl, h2⟩ : (k = 0 ∨ k = 1) ∧ 0 < (v : ℝ) := h0
    · exact ⟨h2, rfl⟩
    · exact ⟨show (0 : ℝ) < 10 by norm_num, rfl⟩
  have h2 := ((uniform_two_outcome (kindBids_antitone x) 0 hT).2 ((h1 0).2.trans_lt (h1 1).1)
    ((h1 1).2.trans_lt (h1 0).1)).2
  rw [h2, (h1 0).2]
  exact (congrArg _ (h1 1).2).trans (max_self 0)

/-- A bidder of the kinds `2` and `3` gets both units if his opponent is of kind `0`. -/
theorem kind_large_outcome {x : Fin 2 → KindType} {j : Fin 2} {u : unitInterval}
    (hj : (x j).1 = 2 ∨ (x j).1 = 3) (hy : x (j + 1) = (0, u)) (hu : (u : ℝ) < 1)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning (kindBids x) T) :
    units T j = 2 ∧ clearingPrice (kindBids x) = u := by
  have f0 : kindBids x (j + 1) 0 = u := by rw [kindBids, hy]; rfl
  have e1 : 1 ≤ kindBids x j 1 := by
    change 1 ≤ kindSecond (x j).1
    rcases hj with h | h <;> rw [h]
    · exact le_rfl
    · exact (by norm_num : (1 : ℝ) ≤ 3)
  have h := (uniform_two_outcome (kindBids_antitone x) j hT).1
  rw [f0] at h
  exact h (hu.trans_le e1)

/-! ### The English auction -/

/-- The payoff of a bidder of kind `3` as a function of the type of his opponent: in the
uniform-price equilibrium. -/
noncomputable def kindPayoff (y : KindType) : ℝ :=
  ![18 - 2 * (y.2 : ℝ), 7, 14 - 2 * (y.2 : ℝ), 7] y.1

/-- The gain from using the information. -/
noncomputable def kindLearning (y : KindType) : ℝ := ![0, 2, 0, 0] y.1

theorem measurable_kindPayoff : Measurable kindPayoff :=
  measurable_from_prod_countable_right fun k => by
    fin_cases k <;> simp only [kindPayoff] <;> dsimp <;> fun_prop

theorem measurable_kindLearning : Measurable kindLearning :=
  (measurable_of_finite fun k : Fin 4 => (![0, 2, 0, 0] k : ℝ)).comp measurable_fst

theorem integral_kindLearning : ∫ y, (kindPayoff y + kindLearning y) ∂kindLaw =
    ∫ y, kindPayoff y ∂kindLaw + 1 / 2 := by
  have := isProbabilityMeasure_kindLaw
  have h1 : Integrable kindPayoff kindLaw := by
    refine Integrable.of_bound measurable_kindPayoff.aestronglyMeasurable 18
      (Filter.Eventually.of_forall fun ⟨k, u, hu0, hu1⟩ => ?_)
    rw [Real.norm_eq_abs, abs_le]
    fin_cases k
    · change -18 ≤ 18 - 2 * u ∧ 18 - 2 * u ≤ 18
      constructor <;> linarith
    · change (-18 : ℝ) ≤ 7 ∧ (7 : ℝ) ≤ 18
      norm_num
    · change -18 ≤ 14 - 2 * u ∧ 14 - 2 * u ≤ 18
      constructor <;> linarith
    · change (-18 : ℝ) ≤ 7 ∧ (7 : ℝ) ≤ 18
      norm_num
  have h2 : Integrable kindLearning kindLaw := by
    refine Integrable.of_bound measurable_kindLearning.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ⟨k, u⟩ => ?_)
    fin_cases k <;> simp [kindLearning]
  rw [integral_add h1 h2, integral_kindLaw h2, Fin.sum_univ_four]
  simp only [kindLearning]
  simp
  norm_num

open Classical in
/-- The deviation: if bidder `j` has given up exactly one unit at the price `0`, plan to give up a
unit at the price `1`. -/
noncomputable def learningStrategy (j : Fin 2) (s : ClockStrategy (Fin 2) 2) :
    ClockStrategy (Fin 2) 2 := fun z =>
  if z = oneClosed j then pairBid 1000 1 (by norm_num) zero_le_one else s z

theorem ae_kind_interior : ∀ᵐ y ∂kindLaw, 0 < (y.2 : ℝ) ∧ (y.2 : ℝ) < 1 := by
  refine ae_kindLaw.2 fun k => ?_
  have hne : ∀ z : unitInterval, ∀ᵐ u : unitInterval, u ≠ z := fun z =>
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton z)
  filter_upwards [hne 0, hne 1] with u h0 h1
  exact ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩

/-- The payoffs of a bidder of kind `3` whose opponent `j` gives up a unit at the start if and only
if he is of the kinds `0` and `1`. -/
theorem kind_three_payoffs {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2} {j : Fin 2}
    {u : unitInterval} {y : KindType} {x : Fin 2 → KindType} (hx : x (j + 1) = (3, u))
    (hxj : x j = y) (hS : SameOutcome (playAt σ x) (kindBids x))
    (hy : 0 < (y.2 : ℝ) ∧ (y.2 : ℝ) < 1)
    (h01 : y.1 = 0 ∨ y.1 = 1 → (σ j y (clockStart (Fin 2) 2 0)).1 1 = 0)
    (h23 : y.1 = 2 ∨ y.1 = 3 → (σ j y (clockStart (Fin 2) 2 0)).1 1 ≠ 0) :
    englishPayoff (playAt σ x) (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y ∧
      englishPayoff (Function.update (playAt σ x) (j + 1) (learningStrategy j (σ (j + 1) (3, u))))
        (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y + kindLearning y := by
  obtain ⟨hjj, hne⟩ := fin_two_add j
  set ρ := playAt σ x with hρ
  set ρ' := Function.update ρ (j + 1) (learningStrategy j (σ (j + 1) (3, u))) with hρ'
  have r1 : ρ j = σ j y := by rw [hρ, playAt, hxj]
  have r2 : ρ (j + 1) = σ (j + 1) (3, u) := by rw [hρ, playAt, hx]
  have r3 : ρ' j = ρ j := Function.update_of_ne hne.symm _ _
  have r4 : ρ' (j + 1) = learningStrategy j (σ (j + 1) (3, u)) := Function.update_self _ _ _
  have r5 : ∀ z, z ≠ oneClosed j → ∀ k, ρ' k z = ρ k z := fun z hz k => by
    by_cases hk : k = j + 1
    · rw [hk, r4, r2]
      simp only [learningStrategy, hz, ↓reduceIte]
    · rw [hρ', Function.update_of_ne hk]
  obtain ⟨v1, v2⟩ : totalValue (kindValue (3, u)).1 1 = 10 ∧
      totalValue (kindValue (3, u)).1 2 = 18 := by
    have h := totalValue_pair _ _ (kind_bounds (3, u)).2.2.1
      ((kind_bounds (3, u)).2.1.trans (kind_bounds (3, u)).2.2.2.1)
    exact ⟨h.2.1, h.2.2.trans (show (10 : ℝ) + 8 = 18 by norm_num)⟩
  obtain ⟨p1, p2, p3⟩ := hS.payoff (i := j + 1) fun T hT =>
    kind_three_outcome hx (hjj.symm ▸ hxj) hy.2 hT
  have hpay := p3 (totalValue (kindValue (3, u)).1)
  have hne' : (ascendingSales ρ').Nonempty := ascendingSales_nonempty (by norm_num) ρ'
  have hzero : ∀ {n : ℕ}, (∀ S ∈ ascendingSales ρ, units S (j + 1) = n) →
      ∀ S ∈ ascendingSales ρ, units S j = 2 - n := fun h S hS' => by
    have h1 := sum_units S
    rw [(mem_ascendingSales.1 hS').1, Fin.sum_univ_two] at h1
    have h2 := h S hS'
    have h3 : units S j + units S (j + 1) = 2 := by
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h4 | h4
      · rw [h4]; exact h1
      · rw [h4]; exact (add_comm _ _).trans h1
    omega
  have hfirst : (y.1 = 0 ∨ y.1 = 1) → 0 < endPrice ρ →
      ascendingPath ρ 1 = oneClosed j ∧ ascendingPath ρ' 1 = oneClosed j := fun h hp => by
    have h1 := path_one_of_closed (r1 ▸ h01 h) hp
    exact ⟨h1, (path_one_congr fun k => r5 _ (oneClosed_ne_start j) k).trans h1⟩
  have hsame : (y.1 = 2 ∨ y.1 = 3) → ∀ v, englishPayoff ρ' (j + 1) v = englishPayoff ρ (j + 1) v :=
    fun h v => by
      obtain ⟨h1, h2⟩ := ascending_congr (ρ := ρ) (ρ' := ρ') fun t k =>
        r5 _ (path_ne_oneClosed (r1 ▸ h23 h) t) k
      rw [englishPayoff, englishPayoff, h1, h2]
  have q0 : (ρ' (j + 1) (oneClosed j)).1 0 = 1000 ∧ (ρ' (j + 1) (oneClosed j)).1 1 = 1 := by
    rw [r4]
    simp only [learningStrategy, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  obtain ⟨k, v⟩ := y
  fin_cases k
  · change endPrice ρ = v at p1
    change ∀ S ∈ ascendingSales ρ, units S (j + 1) = 2 at p2
    change _ = totalValue _ 2 - ((2 : ℕ) : ℝ) * (v : ℝ) at hpay
    rw [v2] at hpay
    obtain ⟨a1, a2⟩ := hfirst (Or.inl rfl) (p1 ▸ hy.1)
    obtain ⟨S, hS'⟩ := ascendingSales_nonempty (K := 2) (by norm_num) ρ
    have b1 := ((plan_of_oneClosed a1).2 ⟨S, hS', hzero p2 S hS'⟩).trans p1
    have b2 := (outcome_of_oneClosed a2 q0.1 q0.2).1 (by rw [r3, b1]; exact hy.2)
    rw [r3, b1] at b2
    refine ⟨hpay.trans (by push_cast; rfl), ?_⟩
    rw [englishPayoff, saleAverage_eq (a := 18 - 2 * (v : ℝ)) hne' fun S hS => by
      rw [b2.2 S hS, b2.1, v2]; push_cast; rfl]
    exact (add_zero _).symm
  · change endPrice ρ = 3 at p1
    change _ = totalValue _ 1 - ((1 : ℕ) : ℝ) * 3 at hpay
    rw [v1] at hpay
    obtain ⟨a1, a2⟩ := hfirst (Or.inr rfl) (by rw [p1]; norm_num)
    have b1 := (plan_of_oneClosed a1).1
    rw [p1] at b1
    have b2 := (outcome_of_oneClosed a2 q0.1 q0.2).2 (by rw [r3]; linarith)
    refine ⟨hpay.trans (show (10 : ℝ) - ((1 : ℕ) : ℝ) * 3 = 7 by norm_num), ?_⟩
    rw [englishPayoff, saleAverage_eq (a := 9) hne' fun S hS => by
      rw [b2.2 S hS, b2.1, v1]; norm_num]
    exact (by norm_num : (9 : ℝ) = 7 + 2)
  · change _ = totalValue _ 2 - ((2 : ℕ) : ℝ) * (2 + (v : ℝ)) at hpay
    rw [v2] at hpay
    have h1 : englishPayoff ρ (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff (2, v) :=
      hpay.trans (show 18 - ((2 : ℕ) : ℝ) * (2 + (v : ℝ)) = 14 - 2 * (v : ℝ) by push_cast; ring)
    exact ⟨h1, ((hsame (Or.inl rfl) _).trans h1).trans (add_zero _).symm⟩
  · change _ = totalValue _ 1 - ((1 : ℕ) : ℝ) * 3 at hpay
    rw [v1] at hpay
    have h1 : englishPayoff ρ (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff (3, v) :=
      hpay.trans (show (10 : ℝ) - ((1 : ℕ) : ℝ) * 3 = 7 by norm_num)
    exact ⟨h1, ((hsame (Or.inr rfl) _).trans h1).trans (add_zero _).symm⟩

/-- If the outcomes are those of the uniform-price equilibrium, one of the bidders gives up a unit
at the start whenever he is of the kinds `0` and `1`. -/
theorem exists_early_bidder {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2}
    (hS : ∀ᵐ t ∂kindLaw, ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x 0 = t → x (0 + 1) = y →
      SameOutcome (playAt σ x) (kindBids x)) :
    ∃ j, ∀ᵐ y ∂kindLaw, y.1 = 0 ∨ y.1 = 1 → (σ j y (clockStart (Fin 2) 2 0)).1 1 = 0 := by
  by_cases h : ∀ᵐ y ∂kindLaw, y.1 = 0 ∨ y.1 = 1 → (σ 1 y (clockStart (Fin 2) 2 0)).1 1 = 0
  · exact ⟨1, h⟩
  refine ⟨0, ?_⟩
  filter_upwards [hS, ae_kind_interior] with t ht htu ht1
  by_contra h1
  refine h ?_
  filter_upwards [ht, ae_kind_interior] with y hy hyu hy1
  have h2 := hy ![t, y] rfl rfl
  obtain ⟨T, hT⟩ := exists_isWinning (kindBids ![t, y])
  have h3 := kind_single_price hT (Fin.forall_fin_two.2 ⟨⟨ht1, htu.1⟩, ⟨hy1, hyu.1⟩⟩)
  obtain ⟨j, hj⟩ := exists_closed_at_start (h2.1.trans h3)
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h4 | h4 <;> subst h4
  · exact absurd hj h1
  · exact hj

/-- Bidders of the kinds `2` and `3` do not give up a unit at the start. -/
theorem ae_no_early_exit {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2} {j : Fin 2}
    (hS : ∀ᵐ t ∂kindLaw, ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x j = t → x (j + 1) = y →
      SameOutcome (playAt σ x) (kindBids x)) :
    ∀ᵐ t ∂kindLaw, t.1 = 2 ∨ t.1 = 3 → (σ j t (clockStart (Fin 2) 2 0)).1 1 ≠ 0 := by
  filter_upwards [hS] with t ht ht1 h0
  obtain ⟨u, hu, hu0, hu1⟩ := (ae_kindLaw.1 (ht.and ae_kind_interior) 0).exists
  set x : Fin 2 → KindType := Function.update (fun _ => (0, u)) j t with hx
  have h1 : x j = t := Function.update_self _ _ _
  have h2 : x (j + 1) = (0, u) := Function.update_of_ne (fin_two_add j).2 _ _
  have h3 := hu x h1 h2
  obtain ⟨p1, p2, -⟩ := h3.payoff (i := j) fun T hT =>
    kind_large_outcome (h1.symm ▸ ht1) h2 hu1 hT
  obtain ⟨S, hS'⟩ := ascendingSales_nonempty (K := 2) (by norm_num) (playAt σ x)
  have h4 : (playAt σ x j (clockStart (Fin 2) 2 0)).1 1 = 0 := by rw [playAt, h1]; exact h0
  have h5 := (units_le_one_of_closed h4 (p1.symm ▸ hu0) hS').2
  rw [p2 S hS'] at h5
  omega

/-- No equilibrium of the English auction has the outcomes of the uniform-price equilibrium. -/
theorem not_isBNE_of_sameOutcome {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2}
    (hS : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => kindLaw), SameOutcome (playAt σ x) (kindBids x)) :
    haveI := isProbabilityMeasure_kindLaw
    ¬ (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).IsBNE σ := by
  have := isProbabilityMeasure_kindLaw
  intro hB
  have hA := ae_two_types hS
  obtain ⟨j, hj⟩ := exists_early_bidder (hA 0)
  have hj' := ae_no_early_exit (hA j)
  obtain ⟨u, hu⟩ := (ae_kindLaw.1 (hA (j + 1)) 3).exists
  have key : ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x (j + 1) = (3, u) → x (j + 1 + 1) = y →
      englishPayoff (playAt σ x) (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y ∧
        englishPayoff (Function.update (playAt σ x) (j + 1)
          (learningStrategy j (σ (j + 1) (3, u)))) (j + 1) (totalValue (kindValue (3, u)).1) =
            kindPayoff y + kindLearning y := by
    filter_upwards [hu, hj, hj', ae_kind_interior] with y h1 h2 h3 h4 x hx hx'
    exact kind_three_payoffs hx ((congrArg x (fin_two_add j).1).symm.trans hx') (h1 x hx hx') h4
      h2 h3
  have h1 := hB (j + 1) (3, u) (learningStrategy j (σ (j + 1) (3, u)))
  have e1 : (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).interim σ (j + 1) (3, u) (σ (j + 1) (3, u)) =
        ∫ y, kindPayoff y ∂kindLaw := by
    refine integral_post_two measurable_kindPayoff (j + 1) (3, u) ?_
    filter_upwards [key] with y hy x hx hx'
    have h2 := (hy x hx hx').1
    change englishPayoff (Function.update (playAt σ x) (j + 1) (σ (j + 1) (3, u))) (j + 1)
      (totalValue (kindValue (x (j + 1))).1) = _
    rw [hx, ← h2]
    have h3 := playAt_update_self σ (j + 1) x
    rw [hx] at h3
    rw [h3]
  have e2 : (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).interim σ (j + 1) (3, u)
        (learningStrategy j (σ (j + 1) (3, u))) =
          ∫ y, (kindPayoff y + kindLearning y) ∂kindLaw := by
    refine integral_post_two (g := fun y => kindPayoff y + kindLearning y)
      (measurable_kindPayoff.add measurable_kindLearning) (j + 1) (3, u) ?_
    filter_upwards [key] with y hy x hx hx'
    have h2 := (hy x hx hx').2
    change englishPayoff (Function.update (playAt σ x) (j + 1) _) (j + 1)
      (totalValue (kindValue (x (j + 1))).1) = _
    rw [hx]
    exact h2
  rw [e1, e2, integral_kindLearning] at h1
  linarith

/-- **pp. 186-187** (Krishna): "every equilibrium of the uniform-price auction is outcome equivalent
to an equilibrium of the English auction" is false, even for symmetric undominated equilibria with
independent private values, two units and two bidders. `kindBid` is such an equilibrium of the
uniform-price auction. But no profile `σ` of strategies of the English auction which, for almost all
types, leads to the same price and the same numbers of units is an equilibrium. -/
theorem claim_13_english_equivalence_printed_false :
    haveI := isProbabilityMeasure_kindLaw
    ((uniformPrice (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      fun _ => kindValue).IsUndominatedEq (fun _ => kindBid) ∧
    ∀ σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2,
      (∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => kindLaw),
        SameOutcome (playAt σ x) fun k => (kindBid (x k)).1) →
      ¬ (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
        (privateValue fun _ => kindValue)).IsBNE σ := by
  have := isProbabilityMeasure_kindLaw
  have : Nonempty KindType := ⟨(0, 0)⟩
  refine ⟨⟨kindBid_isBNE, fun i => ?_⟩, fun σ hσ => not_isBNE_of_sameOutcome hσ⟩
  exact (isUndominated_iff_bids _ _ _ i _).2 fun t =>
    (claim_13_undominated_two i (kindValue t) (kindBid t)).2 ⟨rfl, (kind_bounds t).2.2.2.1⟩

end Krishna.MultiunitPrivate

set_option linter.style.longLine false
#print axioms Krishna.MultiunitPrivate.le_orderStat_iff
#print axioms Krishna.MultiunitPrivate.lt_orderStat_iff
#print axioms Krishna.MultiunitPrivate.orderStat_eq_of_card
#print axioms Krishna.MultiunitPrivate.demand
#print axioms Krishna.MultiunitPrivate.demand_eq_card
#print axioms Krishna.MultiunitPrivate.demand_le
#print axioms Krishna.MultiunitPrivate.lt_demand_iff
#print axioms Krishna.MultiunitPrivate.equation_12_1
#print axioms Krishna.MultiunitPrivate.equation_12_1_range
#print axioms Krishna.MultiunitPrivate.claim_12_demand_eq_iff
#print axioms Krishna.MultiunitPrivate.claim_12_demand_antitone
#print axioms Krishna.MultiunitPrivate.isGreatest_demand
#print axioms Krishna.MultiunitPrivate.IsDemandFunction
#print axioms Krishna.MultiunitPrivate.IsDemandFunction.mk
#print axioms Krishna.MultiunitPrivate.IsDemandFunction.antitone
#print axioms Krishna.MultiunitPrivate.IsDemandFunction.zero
#print axioms Krishna.MultiunitPrivate.IsDemandFunction.closed
#print axioms Krishna.MultiunitPrivate.IsDemandFunction.eventually
#print axioms Krishna.MultiunitPrivate.demand_bijOn
#print axioms Krishna.MultiunitPrivate.aggregateDemand
#print axioms Krishna.MultiunitPrivate.aggregateDemand_eq_card
#print axioms Krishna.MultiunitPrivate.aggregateDemand_antitone
#print axioms Krishna.MultiunitPrivate.clearingPrice
#print axioms Krishna.MultiunitPrivate.lowestWinningBid
#print axioms Krishna.MultiunitPrivate.succ_le_card_bids
#print axioms Krishna.MultiunitPrivate.demand_eq_supply_iff
#print axioms Krishna.MultiunitPrivate.claim_12_clearing_printed_false
#print axioms Krishna.MultiunitPrivate.clearingPrice_le_lowestWinningBid
#print axioms Krishna.MultiunitPrivate.residualSupply
#print axioms Krishna.MultiunitPrivate.equation_12_2
#print axioms Krishna.MultiunitPrivate.claim_12_residualSupply_monotone
#print axioms Krishna.MultiunitPrivate.residualSupply_le
#print axioms Krishna.MultiunitPrivate.competing
#print axioms Krishna.MultiunitPrivate.le_card_rivalBids
#print axioms Krishna.MultiunitPrivate.competing_antitone
#print axioms Krishna.MultiunitPrivate.competing_congr
#print axioms Krishna.MultiunitPrivate.competing_update
#print axioms Krishna.MultiunitPrivate.competing_nonneg
#print axioms Krishna.MultiunitPrivate.sum_demand_others
#print axioms Krishna.MultiunitPrivate.lt_residualSupply_iff
#print axioms Krishna.MultiunitPrivate.equation_12_3
#print axioms Krishna.MultiunitPrivate.IsWinning
#print axioms Krishna.MultiunitPrivate.IsWinning.mk
#print axioms Krishna.MultiunitPrivate.IsWinning.card
#print axioms Krishna.MultiunitPrivate.IsWinning.le
#print axioms Krishna.MultiunitPrivate.units
#print axioms Krishna.MultiunitPrivate.isWinning_iff_of_threshold
#print axioms Krishna.MultiunitPrivate.units_le
#print axioms Krishna.MultiunitPrivate.sum_units
#print axioms Krishna.MultiunitPrivate.wonUnits
#print axioms Krishna.MultiunitPrivate.card_wonUnits
#print axioms Krishna.MultiunitPrivate.rivalWins
#print axioms Krishna.MultiunitPrivate.card_rivalWins
#print axioms Krishna.MultiunitPrivate.exists_won_ge
#print axioms Krishna.MultiunitPrivate.exists_lost_le
#print axioms Krishna.MultiunitPrivate.IsWinning.competing_le
#print axioms Krishna.MultiunitPrivate.IsWinning.le_competing
#print axioms Krishna.MultiunitPrivate.exists_isWinning_units
#print axioms Krishna.MultiunitPrivate.exists_isWinning
#print axioms Krishna.MultiunitPrivate.claim_12_units_iff
#print axioms Krishna.MultiunitPrivate.IsWinning.clearingPrice_spec
#print axioms Krishna.MultiunitPrivate.claim_12_price_a
#print axioms Krishna.MultiunitPrivate.claim_12_price_b
#print axioms Krishna.MultiunitPrivate.winningSets
#print axioms Krishna.MultiunitPrivate.mem_winningSets
#print axioms Krishna.MultiunitPrivate.winningSets_nonempty
#print axioms Krishna.MultiunitPrivate.tieAverage
#print axioms Krishna.MultiunitPrivate.card_winningSets_pos
#print axioms Krishna.MultiunitPrivate.tieAverage_congr
#print axioms Krishna.MultiunitPrivate.tieAverage_eq
#print axioms Krishna.MultiunitPrivate.tieAverage_const
#print axioms Krishna.MultiunitPrivate.tieAverage_mono
#print axioms Krishna.MultiunitPrivate.tieAverage_le
#print axioms Krishna.MultiunitPrivate.le_tieAverage
#print axioms Krishna.MultiunitPrivate.tieAverage_lt
#print axioms Krishna.MultiunitPrivate.tieAverage_add
#print axioms Krishna.MultiunitPrivate.tieAverage_sub
#print axioms Krishna.MultiunitPrivate.tieAverage_mul_const
#print axioms Krishna.MultiunitPrivate.tieAverage_sum
#print axioms Krishna.MultiunitPrivate.abs_tieAverage_le
#print axioms Krishna.MultiunitPrivate.exists_tieAverage_le
#print axioms Krishna.MultiunitPrivate.isWinning_congr
#print axioms Krishna.MultiunitPrivate.IsTop
#print axioms Krishna.MultiunitPrivate.IsTop.sum_le
#print axioms Krishna.MultiunitPrivate.isTop_sum_eq
#print axioms Krishna.MultiunitPrivate.totalValue
#print axioms Krishna.MultiunitPrivate.totalValue_zero
#print axioms Krishna.MultiunitPrivate.totalValue_succ
#print axioms Krishna.MultiunitPrivate.totalValue_eq_sum_filter
#print axioms Krishna.MultiunitPrivate.totalValue_eq_sum_fin
#print axioms Krishna.MultiunitPrivate.totalValue_mono_left
#print axioms Krishna.MultiunitPrivate.totalValue_nonneg
#print axioms Krishna.MultiunitPrivate.measurable_totalValue
#print axioms Krishna.MultiunitPrivate.totalValue_sub_totalValue
#print axioms Krishna.MultiunitPrivate.totalValue_le_of_sign
#print axioms Krishna.MultiunitPrivate.allocWelfare
#print axioms Krishna.MultiunitPrivate.IsEfficientAlloc
#print axioms Krishna.MultiunitPrivate.IsEfficientAlloc.mk
#print axioms Krishna.MultiunitPrivate.IsEfficientAlloc.sum_eq
#print axioms Krishna.MultiunitPrivate.IsEfficientAlloc.opt
#print axioms Krishna.MultiunitPrivate.firstUnits
#print axioms Krishna.MultiunitPrivate.mem_firstUnits
#print axioms Krishna.MultiunitPrivate.sum_firstUnits
#print axioms Krishna.MultiunitPrivate.units_firstUnits
#print axioms Krishna.MultiunitPrivate.card_firstUnits
#print axioms Krishna.MultiunitPrivate.card_firstUnits_le
#print axioms Krishna.MultiunitPrivate.IsWinning.firstUnits
#print axioms Krishna.MultiunitPrivate.IsWinning.isEfficientAlloc
#print axioms Krishna.MultiunitPrivate.IsEfficientAlloc.isWinning
#print axioms Krishna.MultiunitPrivate.isEfficientAlloc_iff
#print axioms Krishna.MultiunitPrivate.sum_others_eq
#print axioms Krishna.MultiunitPrivate.isGreatest_others
#print axioms Krishna.MultiunitPrivate.externality
#print axioms Krishna.MultiunitPrivate.MultiunitFormat
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.mk
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.pay
#print axioms Krishna.MultiunitPrivate.discriminatory
#print axioms Krishna.MultiunitPrivate.uniformPrice
#print axioms Krishna.MultiunitPrivate.vickrey
#print axioms Krishna.MultiunitPrivate.equation_13_3
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payment
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payoff
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.revenueAt
#print axioms Krishna.MultiunitPrivate.unitProb
#print axioms Krishna.MultiunitPrivate.unitProb_nonneg
#print axioms Krishna.MultiunitPrivate.tieAverage_units
#print axioms Krishna.MultiunitPrivate.sum_unitProb
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payoff_eq_sum
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payment_eq_sum
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payoff_eq_sub
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.payoff_eq_of_units
#print axioms Krishna.MultiunitPrivate.pay_zero
#print axioms Krishna.MultiunitPrivate.measurableSet_isWinning
#print axioms Krishna.MultiunitPrivate.measurable_tieAverage
#print axioms Krishna.MultiunitPrivate.measurable_unitProb
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.IsMeasurable
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.IsMeasurable.payoff
#print axioms Krishna.MultiunitPrivate.measurable_bid
#print axioms Krishna.MultiunitPrivate.measurable_clearingPrice
#print axioms Krishna.MultiunitPrivate.measurable_competing
#print axioms Krishna.MultiunitPrivate.discriminatory_isMeasurable
#print axioms Krishna.MultiunitPrivate.uniformPrice_isMeasurable
#print axioms Krishna.MultiunitPrivate.vickrey_isMeasurable
#print axioms Krishna.MultiunitPrivate.BidVec
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.game
#print axioms Krishna.MultiunitPrivate.MultiunitFormat.privateGame
#print axioms Krishna.MultiunitPrivate.claim_12_externality
#print axioms Krishna.MultiunitPrivate.claim_12_payment_order
#print axioms Krishna.MultiunitPrivate.isWinning_one_iff
#print axioms Krishna.MultiunitPrivate.tieAverage_one
#print axioms Krishna.MultiunitPrivate.payoff_one
#print axioms Krishna.MultiunitPrivate.claim_12_discriminatory_one
#print axioms Krishna.MultiunitPrivate.clearingPrice_one
#print axioms Krishna.MultiunitPrivate.competing_one
#print axioms Krishna.MultiunitPrivate.claim_12_vickrey_one
#print axioms Krishna.MultiunitPrivate.claim_12_uniform_one
#print axioms Krishna.MultiunitPrivate.integral_unit_step
#print axioms Krishna.MultiunitPrivate.integral_steps
#print axioms Krishna.MultiunitPrivate.card_initial
#print axioms Krishna.MultiunitPrivate.claim_12_discriminatory_area
#print axioms Krishna.MultiunitPrivate.claim_12_uniform_area
#print axioms Krishna.MultiunitPrivate.claim_12_vickrey_area
#print axioms Krishna.MultiunitPrivate.exampleBidsNat
#print axioms Krishna.MultiunitPrivate.exampleBids
#print axioms Krishna.MultiunitPrivate.exampleBids_antitone
#print axioms Krishna.MultiunitPrivate.exampleBids_nonneg
#print axioms Krishna.MultiunitPrivate.exampleWinners
#print axioms Krishna.MultiunitPrivate.example_12_winning
#print axioms Krishna.MultiunitPrivate.example_12_units
#print axioms Krishna.MultiunitPrivate.exampleCompetingNat
#print axioms Krishna.MultiunitPrivate.example_12_competing
#print axioms Krishna.MultiunitPrivate.example_12_price
#print axioms Krishna.MultiunitPrivate.example_12_payment
#print axioms Krishna.MultiunitPrivate.example_12_discriminatory
#print axioms Krishna.MultiunitPrivate.example_12_uniform
#print axioms Krishna.MultiunitPrivate.example_12_vickrey
#print axioms Krishna.MultiunitPrivate.example_12_absent
#print axioms Krishna.MultiunitPrivate.example_12_residualSupply
#print axioms Krishna.MultiunitPrivate.UnitClock
#print axioms Krishna.MultiunitPrivate.UnitClock.mk
#print axioms Krishna.MultiunitPrivate.UnitClock.exit
#print axioms Krishna.MultiunitPrivate.UnitClock.price
#print axioms Krishna.MultiunitPrivate.clockStart
#print axioms Krishna.MultiunitPrivate.closingPlan
#print axioms Krishna.MultiunitPrivate.openClaims
#print axioms Krishna.MultiunitPrivate.mem_openClaims
#print axioms Krishna.MultiunitPrivate.openClaims_start
#print axioms Krishna.MultiunitPrivate.nextPrice
#print axioms Krishna.MultiunitPrivate.clockStep
#print axioms Krishna.MultiunitPrivate.clockPath
#print axioms Krishna.MultiunitPrivate.stopRound
#print axioms Krishna.MultiunitPrivate.nextPrice_le
#print axioms Krishna.MultiunitPrivate.exists_nextPrice
#print axioms Krishna.MultiunitPrivate.nextPrice_eq
#print axioms Krishna.MultiunitPrivate.price_le_nextPrice
#print axioms Krishna.MultiunitPrivate.mem_openClaims_step
#print axioms Krishna.MultiunitPrivate.openClaims_step_subset
#print axioms Krishna.MultiunitPrivate.card_openClaims_step_lt
#print axioms Krishna.MultiunitPrivate.exit_step_of_closed
#print axioms Krishna.MultiunitPrivate.exit_step_of_notMem
#print axioms Krishna.MultiunitPrivate.clockPath_succ
#print axioms Krishna.MultiunitPrivate.clockPath_price_mono
#print axioms Krishna.MultiunitPrivate.openClaims_path_anti
#print axioms Krishna.MultiunitPrivate.card_openClaims_path_le
#print axioms Krishna.MultiunitPrivate.stopRound_spec
#print axioms Krishna.MultiunitPrivate.lt_card_of_lt_stopRound
#print axioms Krishna.MultiunitPrivate.stopRound_eq
#print axioms Krishna.MultiunitPrivate.stopRound_pos
#print axioms Krishna.MultiunitPrivate.clockPath_const
#print axioms Krishna.MultiunitPrivate.clockPath_const_all
#print axioms Krishna.MultiunitPrivate.ClockStrategy
#print axioms Krishna.MultiunitPrivate.constStrategy
#print axioms Krishna.MultiunitPrivate.ascendingPlan
#print axioms Krishna.MultiunitPrivate.UnitClock.mirror
#print axioms Krishna.MultiunitPrivate.descendingPlan
#print axioms Krishna.MultiunitPrivate.saleAverage
#print axioms Krishna.MultiunitPrivate.saleAverage_congr
#print axioms Krishna.MultiunitPrivate.saleAverage_le
#print axioms Krishna.MultiunitPrivate.saleAverage_eq
#print axioms Krishna.MultiunitPrivate.tieAverage_eq_saleAverage
#print axioms Krishna.MultiunitPrivate.ascendingPath
#print axioms Krishna.MultiunitPrivate.ascendingEnd
#print axioms Krishna.MultiunitPrivate.ascendingSales
#print axioms Krishna.MultiunitPrivate.mem_ascendingSales
#print axioms Krishna.MultiunitPrivate.endPrice
#print axioms Krishna.MultiunitPrivate.zero_lt_ascendingEnd
#print axioms Krishna.MultiunitPrivate.ascendingSales_nonempty
#print axioms Krishna.MultiunitPrivate.englishPayoff
#print axioms Krishna.MultiunitPrivate.clinched
#print axioms Krishna.MultiunitPrivate.ausubelPay
#print axioms Krishna.MultiunitPrivate.ausubelPayoff
#print axioms Krishna.MultiunitPrivate.rivalWins_mono
#print axioms Krishna.MultiunitPrivate.clinched_le_units
#print axioms Krishna.MultiunitPrivate.clinched_lt_units_open
#print axioms Krishna.MultiunitPrivate.totalValue_sub_of_const
#print axioms Krishna.MultiunitPrivate.clinched_start
#print axioms Krishna.MultiunitPrivate.competing_eq_price
#print axioms Krishna.MultiunitPrivate.ausubelPay_eq
#print axioms Krishna.MultiunitPrivate.ascending_const
#print axioms Krishna.MultiunitPrivate.claim_12_english
#print axioms Krishna.MultiunitPrivate.claim_12_ausubel
#print axioms Krishna.MultiunitPrivate.descendingPath
#print axioms Krishna.MultiunitPrivate.descendingEnd
#print axioms Krishna.MultiunitPrivate.dutchSales
#print axioms Krishna.MultiunitPrivate.mem_dutchSales
#print axioms Krishna.MultiunitPrivate.purchasePrice
#print axioms Krishna.MultiunitPrivate.dutchPay
#print axioms Krishna.MultiunitPrivate.dutchPayoff
#print axioms Krishna.MultiunitPrivate.zero_lt_descendingEnd
#print axioms Krishna.MultiunitPrivate.dutchSales_nonempty
#print axioms Krishna.MultiunitPrivate.IsWinning.sum_own
#print axioms Krishna.MultiunitPrivate.dutch_const
#print axioms Krishna.MultiunitPrivate.claim_12_dutch
#print axioms Krishna.MultiunitPrivate.supplyAbove
#print axioms Krishna.MultiunitPrivate.residualSupply_eventually
#print axioms Krishna.MultiunitPrivate.residualSupply_le_supplyAbove
#print axioms Krishna.MultiunitPrivate.supplyAbove_le_residualSupply
#print axioms Krishna.MultiunitPrivate.clinched_const
#print axioms Krishna.MultiunitPrivate.exists_event
#print axioms Krishna.MultiunitPrivate.exampleBidVec
#print axioms Krishna.MultiunitPrivate.example_12_residualSupply_printed_false
#print axioms Krishna.MultiunitPrivate.supplyAbove_example
#print axioms Krishna.MultiunitPrivate.example_12_supplyAbove
#print axioms Krishna.MultiunitPrivate.example_12_ausubel
#print axioms Krishna.MultiunitPrivate.example_12_ausubel_payment
#print axioms Krishna.MultiunitPrivate.averageBid
#print axioms Krishna.MultiunitPrivate.averagePrice
#print axioms Krishna.MultiunitPrivate.averageBid_mul
#print axioms Krishna.MultiunitPrivate.claim_12_average_revenue
#print axioms Krishna.MultiunitPrivate.voucherShare
#print axioms Krishna.MultiunitPrivate.claim_12_voucher
#print axioms Krishna.MultiunitPrivate.claim_12_lottery
#print axioms Krishna.MultiunitPrivate.claim_12_voucher_inefficient
#print axioms Krishna.MultiunitPrivate.noRegret_isExPost
#print axioms Krishna.MultiunitPrivate.totalValue_lt_of_sign
#print axioms Krishna.MultiunitPrivate.vickrey_payoff_eq
#print axioms Krishna.MultiunitPrivate.claim_13_truthful_signs
#print axioms Krishna.MultiunitPrivate.vickrey_payoff_truthful
#print axioms Krishna.MultiunitPrivate.vickrey_le_truthful
#print axioms Krishna.MultiunitPrivate.vickrey_truthful_bounds
#print axioms Krishna.MultiunitPrivate.competing_const
#print axioms Krishna.MultiunitPrivate.vickrey_isAlwaysOptimal
#print axioms Krishna.MultiunitPrivate.proposition_13_1
#print axioms Krishna.MultiunitPrivate.proposition_13_1_exPost
#print axioms Krishna.MultiunitPrivate.proposition_13_2
#print axioms Krishna.MultiunitPrivate.claim_13_prices_monotone
#print axioms Krishna.MultiunitPrivate.competing_of_two
#print axioms Krishna.MultiunitPrivate.claim_13_prices_printed_false
#print axioms Krishna.MultiunitPrivate.example_13_unfair
#print axioms Krishna.MultiunitPrivate.claim_13_competing_le
#print axioms Krishna.MultiunitPrivate.claim_13_unfair
#print axioms Krishna.MultiunitPrivate.ausubelGame
#print axioms Krishna.MultiunitPrivate.englishGame
#print axioms Krishna.MultiunitPrivate.dutchGame
#print axioms Krishna.MultiunitPrivate.privateValue
#print axioms Krishna.MultiunitPrivate.ausubelPayoff_le
#print axioms Krishna.MultiunitPrivate.claim_13_ausubel
#print axioms Krishna.MultiunitPrivate.claim_13_ausubel_efficient
#print axioms Krishna.MultiunitPrivate.claim_13_vickrey_ausubel
#print axioms Krishna.MultiunitPrivate.claim_12_footnote_3
#print axioms Krishna.MultiunitPrivate.clockStep_eq
#print axioms Krishna.MultiunitPrivate.pairBid
#print axioms Krishna.MultiunitPrivate.forall_claim
#print axioms Krishna.MultiunitPrivate.followingStrategy
#print axioms Krishna.MultiunitPrivate.followingProfile
#print axioms Krishna.MultiunitPrivate.following_path
#print axioms Krishna.MultiunitPrivate.following_path_equal
#print axioms Krishna.MultiunitPrivate.knownValue
#print axioms Krishna.MultiunitPrivate.claim_12_english_not_strategic
#print axioms Krishna.MultiunitPrivate.claim_12_ausubel_not_strategic
#print axioms Krishna.MultiunitPrivate.halfPriceStrategy
#print axioms Krishna.MultiunitPrivate.halfPrice_path
#print axioms Krishna.MultiunitPrivate.claim_12_dutch_not_strategic
#print axioms Krishna.MultiunitPrivate.englishInfoValue
#print axioms Krishna.MultiunitPrivate.fairCoin
#print axioms Krishna.MultiunitPrivate.isProbabilityMeasure_fairCoin
#print axioms Krishna.MultiunitPrivate.integral_fairCoin
#print axioms Krishna.MultiunitPrivate.coinSignals
#print axioms Krishna.MultiunitPrivate.interim_coinSignals
#print axioms Krishna.MultiunitPrivate.totalValue_pair
#print axioms Krishna.MultiunitPrivate.uniform_payoff_le
#print axioms Krishna.MultiunitPrivate.uniform_payoff_truthful
#print axioms Krishna.MultiunitPrivate.uniform_payoff_rival
#print axioms Krishna.MultiunitPrivate.uniform_payoff_rival_truthful
#print axioms Krishna.MultiunitPrivate.claim_12_english_information_printed_false
#print axioms Krishna.MultiunitPrivate.singleBid
#print axioms Krishna.MultiunitPrivate.singleBid_mul
#print axioms Krishna.MultiunitPrivate.singleBid_strictMono
#print axioms Krishna.MultiunitPrivate.singleBid_nonneg
#print axioms Krishna.MultiunitPrivate.singleBid_pos
#print axioms Krishna.MultiunitPrivate.singleBid_le
#print axioms Krishna.MultiunitPrivate.singleBid_continuousOn
#print axioms Krishna.MultiunitPrivate.measurable_singleBid
#print axioms Krishna.MultiunitPrivate.clip
#print axioms Krishna.MultiunitPrivate.clip_mem
#print axioms Krishna.MultiunitPrivate.clip_of_mem
#print axioms Krishna.MultiunitPrivate.measurable_clip
#print axioms Krishna.MultiunitPrivate.unitLaw
#print axioms Krishna.MultiunitPrivate.isProbabilityMeasure_unitLaw
#print axioms Krishna.MultiunitPrivate.unitLaw_clip
#print axioms Krishna.MultiunitPrivate.unitSignals
#print axioms Krishna.MultiunitPrivate.singleValue
#print axioms Krishna.MultiunitPrivate.singleStrategy
#print axioms Krishna.MultiunitPrivate.totalValue_single
#print axioms Krishna.MultiunitPrivate.disc_payoff_le
#print axioms Krishna.MultiunitPrivate.disc_payoff_ge
#print axioms Krishna.MultiunitPrivate.prob_rival
#print axioms Krishna.MultiunitPrivate.single_optimal
#print axioms Krishna.MultiunitPrivate.measurable_singleValue
#print axioms Krishna.MultiunitPrivate.measurable_singleStrategy
#print axioms Krishna.MultiunitPrivate.singleUnit_isBNE
#print axioms Krishna.MultiunitPrivate.clockStep_congr
#print axioms Krishna.MultiunitPrivate.saleState
#print axioms Krishna.MultiunitPrivate.mirror_exit_eq_none
#print axioms Krishna.MultiunitPrivate.mem_openClaims_of_mirror
#print axioms Krishna.MultiunitPrivate.price_of_mirror
#print axioms Krishna.MultiunitPrivate.exit_descending
#print axioms Krishna.MultiunitPrivate.card_claims
#print axioms Krishna.MultiunitPrivate.card_open_add
#print axioms Krishna.MultiunitPrivate.first_sale
#print axioms Krishna.MultiunitPrivate.dutchPayoff_congr
#print axioms Krishna.MultiunitPrivate.second_event
#print axioms Krishna.MultiunitPrivate.last_unit_sale
#print axioms Krishna.MultiunitPrivate.last_unit_too_late
#print axioms Krishna.MultiunitPrivate.SameDutchOutcome
#print axioms Krishna.MultiunitPrivate.single_outcome
#print axioms Krishna.MultiunitPrivate.same_first_sale
#print axioms Krishna.MultiunitPrivate.same_payoff
#print axioms Krishna.MultiunitPrivate.claimAt
#print axioms Krishna.MultiunitPrivate.saleState_injective
#print axioms Krishna.MultiunitPrivate.claimAt_plan_eq
#print axioms Krishna.MultiunitPrivate.start_not_sale
#print axioms Krishna.MultiunitPrivate.claimAt_first
#print axioms Krishna.MultiunitPrivate.payoff_deviation_same
#print axioms Krishna.MultiunitPrivate.claimAt_closing
#print axioms Krishna.MultiunitPrivate.payoff_deviation_low
#print axioms Krishna.MultiunitPrivate.payoff_deviation_high
#print axioms Krishna.MultiunitPrivate.deviation_cases
#print axioms Krishna.MultiunitPrivate.rivalBox
#print axioms Krishna.MultiunitPrivate.measurableSet_rivalBox
#print axioms Krishna.MultiunitPrivate.unitLaw_Ioo
#print axioms Krishna.MultiunitPrivate.post_rivalBox
#print axioms Krishna.MultiunitPrivate.deviation_sum
#print axioms Krishna.MultiunitPrivate.deviation_gain_pos
#print axioms Krishna.MultiunitPrivate.claim_13_dutch_printed_false
#print axioms Krishna.MultiunitPrivate.valueSet
#print axioms Krishna.MultiunitPrivate.equation_13_1
#print axioms Krishna.MultiunitPrivate.valueBid
#print axioms Krishna.MultiunitPrivate.measurable_valueBid
#print axioms Krishna.MultiunitPrivate.claim_13_declining
#print axioms Krishna.MultiunitPrivate.equation_13_2
#print axioms Krishna.MultiunitPrivate.claim_13_true_demand
#print axioms Krishna.MultiunitPrivate.openValueSet
#print axioms Krishna.MultiunitPrivate.openValueSet_subset
#print axioms Krishna.MultiunitPrivate.isOpen_openValueSet
#print axioms Krishna.MultiunitPrivate.openValueSet_dense
#print axioms Krishna.MultiunitPrivate.IsValueLaw
#print axioms Krishna.MultiunitPrivate.IsValueLaw.mk
#print axioms Krishna.MultiunitPrivate.IsValueLaw.prob
#print axioms Krishna.MultiunitPrivate.IsValueLaw.ac
#print axioms Krishna.MultiunitPrivate.IsValueLaw.mem
#print axioms Krishna.MultiunitPrivate.IsValueLaw.pos
#print axioms Krishna.MultiunitPrivate.isValueLaw_withDensity
#print axioms Krishna.MultiunitPrivate.symmetricSignals
#print axioms Krishna.MultiunitPrivate.proposition_13_1_symmetric
#print axioms Krishna.MultiunitPrivate.limitedSet
#print axioms Krishna.MultiunitPrivate.padUnits
#print axioms Krishna.MultiunitPrivate.claim_13_limited
#print axioms Krishna.MultiunitPrivate.claim_13_single_unit
#print axioms Krishna.MultiunitPrivate.multiuseValue
#print axioms Krishna.MultiunitPrivate.claim_13_multiuse
#print axioms Krishna.MultiunitPrivate.claim_13_multiuse_law
#print axioms Krishna.MultiunitPrivate.uniformValueLaw
#print axioms Krishna.MultiunitPrivate.EfficientAt
#print axioms Krishna.MultiunitPrivate.le_competing_of_ne
#print axioms Krishna.MultiunitPrivate.competing_eq_of_ne
#print axioms Krishna.MultiunitPrivate.exists_isWinning_le
#print axioms Krishna.MultiunitPrivate.EfficientAt.marginal
#print axioms Krishna.MultiunitPrivate.const_mem_valueSet
#print axioms Krishna.MultiunitPrivate.efficient_step
#print axioms Krishna.MultiunitPrivate.efficient_lt
#print axioms Krishna.MultiunitPrivate.efficientAt_of_lt
#print axioms Krishna.MultiunitPrivate.equation_13_4
#print axioms Krishna.MultiunitPrivate.proposition_13_3_if
#print axioms Krishna.MultiunitPrivate.proposition_13_3_countable
#print axioms Krishna.MultiunitPrivate.towards_const_mem
#print axioms Krishna.MultiunitPrivate.tendsto_towards_const
#print axioms Krishna.MultiunitPrivate.proposition_13_3_continuous
#print axioms Krishna.MultiunitPrivate.claim_13_vickrey_identity
#print axioms Krishna.MultiunitPrivate.kinkPrice
#print axioms Krishna.MultiunitPrivate.kinkPrice_mono
#print axioms Krishna.MultiunitPrivate.measurable_kinkPrice
#print axioms Krishna.MultiunitPrivate.kinkPrice_nonneg
#print axioms Krishna.MultiunitPrivate.kinkedVickrey
#print axioms Krishna.MultiunitPrivate.kinkedVickrey_isMeasurable
#print axioms Krishna.MultiunitPrivate.kinked_optimal
#print axioms Krishna.MultiunitPrivate.kinkUnitBid
#print axioms Krishna.MultiunitPrivate.kinkBid
#print axioms Krishna.MultiunitPrivate.kinkBid_spec
#print axioms Krishna.MultiunitPrivate.kinkBid_lt
#print axioms Krishna.MultiunitPrivate.kinkPrice_kinkBid
#print axioms Krishna.MultiunitPrivate.kinkBid_antitone
#print axioms Krishna.MultiunitPrivate.kinkBid_nonneg
#print axioms Krishna.MultiunitPrivate.measurable_kinkBid
#print axioms Krishna.MultiunitPrivate.kinkStrategy
#print axioms Krishna.MultiunitPrivate.kinkStrategy_isExPost
#print axioms Krishna.MultiunitPrivate.kinkBid_efficient
#print axioms Krishna.MultiunitPrivate.pair_mem_valueSet
#print axioms Krishna.MultiunitPrivate.kinkBid_one
#print axioms Krishna.MultiunitPrivate.proposition_13_3_printed_false
#print axioms Krishna.MultiunitPrivate.equation_13_4_printed_false
#print axioms Krishna.MultiunitPrivate.claim_13_weakly_increasing_false
#print axioms Krishna.MultiunitPrivate.measurePreserving_redraw
#print axioms Krishna.MultiunitPrivate.ae_redraw
#print axioms Krishna.MultiunitPrivate.IsValueLaw.ae_notMem
#print axioms Krishna.MultiunitPrivate.IsValueLaw.ae_mem_Ioo
#print axioms Krishna.MultiunitPrivate.isOpen_between
#print axioms Krishna.MultiunitPrivate.IsValueLaw.pos_between
#print axioms Krishna.MultiunitPrivate.IsValueLaw.exists_between
#print axioms Krishna.MultiunitPrivate.ae_step
#print axioms Krishna.MultiunitPrivate.IsGoodValue
#print axioms Krishna.MultiunitPrivate.ae_isGoodValue
#print axioms Krishna.MultiunitPrivate.good_lower_self
#print axioms Krishna.MultiunitPrivate.good_lower
#print axioms Krishna.MultiunitPrivate.good_upper_self
#print axioms Krishna.MultiunitPrivate.good_upper
#print axioms Krishna.MultiunitPrivate.good_lt
#print axioms Krishna.MultiunitPrivate.proposition_13_3
#print axioms Krishna.MultiunitPrivate.bidsAtLeast
#print axioms Krishna.MultiunitPrivate.bidsAbove
#print axioms Krishna.MultiunitPrivate.lt_clearingPrice_iff
#print axioms Krishna.MultiunitPrivate.le_clearingPrice_iff
#print axioms Krishna.MultiunitPrivate.clearingPrice_mono
#print axioms Krishna.MultiunitPrivate.exists_eq_clearingPrice
#print axioms Krishna.MultiunitPrivate.clearingPrice_nonneg
#print axioms Krishna.MultiunitPrivate.IsWinning.clearingPrice_le
#print axioms Krishna.MultiunitPrivate.IsWinning.le_clearingPrice
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_eq
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_congr
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_le_of_units
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_nonneg
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_eq_zero
#print axioms Krishna.MultiunitPrivate.bidsWith
#print axioms Krishna.MultiunitPrivate.bidsWith_self
#print axioms Krishna.MultiunitPrivate.bidsWith_of_ne
#print axioms Krishna.MultiunitPrivate.bidsWith_antitone
#print axioms Krishna.MultiunitPrivate.bidsWith_nonneg
#print axioms Krishna.MultiunitPrivate.BidDominates
#print axioms Krishna.MultiunitPrivate.BidUndominated
#print axioms Krishna.MultiunitPrivate.isUndominated_iff_bids
#print axioms Krishna.MultiunitPrivate.lowerBid
#print axioms Krishna.MultiunitPrivate.lowerBid_le
#print axioms Krishna.MultiunitPrivate.lowerBid_eq_min
#print axioms Krishna.MultiunitPrivate.lowerBid_eq
#print axioms Krishna.MultiunitPrivate.le_lowerBid
#print axioms Krishna.MultiunitPrivate.lowerBid_antitone
#print axioms Krishna.MultiunitPrivate.lowerBid_nonneg
#print axioms Krishna.MultiunitPrivate.lowerBid_units
#print axioms Krishna.MultiunitPrivate.lowerBid_payoff_le
#print axioms Krishna.MultiunitPrivate.flatBid
#print axioms Krishna.MultiunitPrivate.oneRival
#print axioms Krishna.MultiunitPrivate.oneRival_le
#print axioms Krishna.MultiunitPrivate.oneRival_price
#print axioms Krishna.MultiunitPrivate.exists_between_ne
#print axioms Krishna.MultiunitPrivate.tieAverage_lt_of_forall
#print axioms Krishna.MultiunitPrivate.claim_13_overbid
#print axioms Krishna.MultiunitPrivate.tieAverage_raise
#print axioms Krishna.MultiunitPrivate.truthfulFirst
#print axioms Krishna.MultiunitPrivate.truthfulFirst_le
#print axioms Krishna.MultiunitPrivate.truthfulFirst_antitone
#print axioms Krishna.MultiunitPrivate.truthfulFirst_nonneg
#print axioms Krishna.MultiunitPrivate.truthfulFirst_payoff_le
#print axioms Krishna.MultiunitPrivate.claim_13_first_unit
#print axioms Krishna.MultiunitPrivate.oneRival_payoff
#print axioms Krishna.MultiunitPrivate.stepBid
#print axioms Krishna.MultiunitPrivate.stepRival_payoff
#print axioms Krishna.MultiunitPrivate.claim_13_undominated_of_le
#print axioms Krishna.MultiunitPrivate.claim_13_undominated_iff
#print axioms Krishna.MultiunitPrivate.claim_13_undominated_two
#print axioms Krishna.MultiunitPrivate.tiedSets
#print axioms Krishna.MultiunitPrivate.tied_payoff
#print axioms Krishna.MultiunitPrivate.totalValue_three
#print axioms Krishna.MultiunitPrivate.ownBids
#print axioms Krishna.MultiunitPrivate.tieValue
#print axioms Krishna.MultiunitPrivate.tieProfile
#print axioms Krishna.MultiunitPrivate.tieProfile_apply
#print axioms Krishna.MultiunitPrivate.tied_payoff_eq
#print axioms Krishna.MultiunitPrivate.claim_13_dominated_printed_false
#print axioms Krishna.MultiunitPrivate.measurable_bidsWith
#print axioms Krishna.MultiunitPrivate.interim_eq_integral
#print axioms Krishna.MultiunitPrivate.shadeBid
#print axioms Krishna.MultiunitPrivate.shadeBid_le
#print axioms Krishna.MultiunitPrivate.shadeBid_antitone
#print axioms Krishna.MultiunitPrivate.card_filter_split
#print axioms Krishna.MultiunitPrivate.units_of_no_tie
#print axioms Krishna.MultiunitPrivate.Shading
#print axioms Krishna.MultiunitPrivate.Shading.mk
#print axioms Krishna.MultiunitPrivate.Shading.anti
#print axioms Krishna.MultiunitPrivate.Shading.anti'
#print axioms Krishna.MultiunitPrivate.Shading.values
#print axioms Krishna.MultiunitPrivate.Shading.le
#print axioms Krishna.MultiunitPrivate.Shading.bid
#print axioms Krishna.MultiunitPrivate.Shading.value
#print axioms Krishna.MultiunitPrivate.Shading.pos
#print axioms Krishna.MultiunitPrivate.Shading.own
#print axioms Krishna.MultiunitPrivate.Shading.shade
#print axioms Krishna.MultiunitPrivate.Shading.others
#print axioms Krishna.MultiunitPrivate.Shading.noTie
#print axioms Krishna.MultiunitPrivate.shading_instance
#print axioms Krishna.MultiunitPrivate.Shading.payoff_le
#print axioms Krishna.MultiunitPrivate.Shading.payoff_gain
#print axioms Krishna.MultiunitPrivate.exists_small_gap
#print axioms Krishna.MultiunitPrivate.abs_uniformPrice_payoff_le
#print axioms Krishna.MultiunitPrivate.integrable_uniformPrice_payoff
#print axioms Krishna.MultiunitPrivate.shading_profitable
#print axioms Krishna.MultiunitPrivate.claim_13_demand_reduction
#print axioms Krishna.MultiunitPrivate.pos_of_isOpen
#print axioms Krishna.MultiunitPrivate.pos_one_high
#print axioms Krishna.MultiunitPrivate.truthful_not_optimal
#print axioms Krishna.MultiunitPrivate.undominated_bids
#print axioms Krishna.MultiunitPrivate.demand_reduction
#print axioms Krishna.MultiunitPrivate.proposition_13_4
#print axioms Krishna.MultiunitPrivate.proposition_13_4_two
#print axioms Krishna.MultiunitPrivate.undominated_first
#print axioms Krishna.MultiunitPrivate.efficient_bids
#print axioms Krishna.MultiunitPrivate.proposition_13_5
#print axioms Krishna.MultiunitPrivate.prevBid
#print axioms Krishna.MultiunitPrivate.unitSurplus
#print axioms Krishna.MultiunitPrivate.unitTie
#print axioms Krishna.MultiunitPrivate.uniformPrice_units_identity
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_le_units
#print axioms Krishna.MultiunitPrivate.le_uniformPrice_payoff_units
#print axioms Krishna.MultiunitPrivate.uniformPrice_payoff_eq_units
#print axioms Krishna.MultiunitPrivate.integral_max_sub
#print axioms Krishna.MultiunitPrivate.integral_unitSurplus
#print axioms Krishna.MultiunitPrivate.rivalBid
#print axioms Krishna.MultiunitPrivate.competing_bidsWith
#print axioms Krishna.MultiunitPrivate.rivalBid_nonneg
#print axioms Krishna.MultiunitPrivate.measurable_rivalBid
#print axioms Krishna.MultiunitPrivate.claim_13_payoff_units
#print axioms Krishna.MultiunitPrivate.twoUnitPayoff
#print axioms Krishna.MultiunitPrivate.claim_13_payoff_regions
#print axioms Krishna.MultiunitPrivate.claim_13_payoff_two
#print axioms Krishna.MultiunitPrivate.density_facts
#print axioms Krishna.MultiunitPrivate.claim_13_payoff_density
#print axioms Krishna.MultiunitPrivate.equation_13_5
#print axioms Krishna.MultiunitPrivate.claim_13_derivative_at_value
#print axioms Krishna.MultiunitPrivate.claim_13_derivative_neg
#print axioms Krishna.MultiunitPrivate.unitValue
#print axioms Krishna.MultiunitPrivate.unitValue_eq
#print axioms Krishna.MultiunitPrivate.prevRival
#print axioms Krishna.MultiunitPrivate.prevRival_nonneg
#print axioms Krishna.MultiunitPrivate.measurable_prevRival
#print axioms Krishna.MultiunitPrivate.two_competing
#print axioms Krishna.MultiunitPrivate.twoBidder_interim
#print axioms Krishna.MultiunitPrivate.twoBidder_isBNEOn
#print axioms Krishna.MultiunitPrivate.unitValue_zero
#print axioms Krishna.MultiunitPrivate.unitValue_le_one
#print axioms Krishna.MultiunitPrivate.valueLawOn
#print axioms Krishna.MultiunitPrivate.measurableSet_valueSet
#print axioms Krishna.MultiunitPrivate.valueLawOn_map
#print axioms Krishna.MultiunitPrivate.isProbabilityMeasure_valueLawOn
#print axioms Krishna.MultiunitPrivate.uniformValues
#print axioms Krishna.MultiunitPrivate.uniformValues_isValueLaw
#print axioms Krishna.MultiunitPrivate.uniformValues_cdf
#print axioms Krishna.MultiunitPrivate.uniformValues_atom
#print axioms Krishna.MultiunitPrivate.zeroSecond
#print axioms Krishna.MultiunitPrivate.zeroSecond_apply
#print axioms Krishna.MultiunitPrivate.measurable_zeroSecond
#print axioms Krishna.MultiunitPrivate.example_13_1_cdf
#print axioms Krishna.MultiunitPrivate.example_13_1_derivative
#print axioms Krishna.MultiunitPrivate.example_13_1_bound
#print axioms Krishna.MultiunitPrivate.example_13_1
#print axioms Krishna.MultiunitPrivate.example_13_1_outcome
#print axioms Krishna.MultiunitPrivate.example_13_1_ae
#print axioms Krishna.MultiunitPrivate.example_13_1_inefficient
#print axioms Krishna.MultiunitPrivate.orderStat_le_clearingPrice
#print axioms Krishna.MultiunitPrivate.claim_13_low_revenue
#print axioms Krishna.MultiunitPrivate.cornerBids
#print axioms Krishna.MultiunitPrivate.cornerBids_apply
#print axioms Krishna.MultiunitPrivate.cornerBids_price
#print axioms Krishna.MultiunitPrivate.cornerBids_competing
#print axioms Krishna.MultiunitPrivate.cornerBids_le_price
#print axioms Krishna.MultiunitPrivate.cornerBids_payoff
#print axioms Krishna.MultiunitPrivate.cornerBids_deviation
#print axioms Krishna.MultiunitPrivate.claim_13_low_revenue_printed_false
#print axioms Krishna.MultiunitPrivate.firstTwo
#print axioms Krishna.MultiunitPrivate.firstTwo_apply
#print axioms Krishna.MultiunitPrivate.measurable_firstTwo
#print axioms Krishna.MultiunitPrivate.integral_cdf_eq
#print axioms Krishna.MultiunitPrivate.fourDraws_cdf
#print axioms Krishna.MultiunitPrivate.unitSurplus_zero
#print axioms Krishna.MultiunitPrivate.unshaded_isUndominatedEq
#print axioms Krishna.MultiunitPrivate.proposition_13_4_printed_false
#print axioms Krishna.MultiunitPrivate.IsWinning.competing_le_price
#print axioms Krishna.MultiunitPrivate.single_sum_le
#print axioms Krishna.MultiunitPrivate.single_payoff_le
#print axioms Krishna.MultiunitPrivate.single_payoff_truthful
#print axioms Krishna.MultiunitPrivate.single_bidDominates
#print axioms Krishna.MultiunitPrivate.claim_13_single_dominant
#print axioms Krishna.MultiunitPrivate.claim_13_single_efficient
#print axioms Krishna.MultiunitPrivate.oneUnitBid
#print axioms Krishna.MultiunitPrivate.oneUnitBid_first
#print axioms Krishna.MultiunitPrivate.oneUnitBid_zero
#print axioms Krishna.MultiunitPrivate.uncertainSupply
#print axioms Krishna.MultiunitPrivate.uncertainSupply_payoff
#print axioms Krishna.MultiunitPrivate.oneUnitBid_update
#print axioms Krishna.MultiunitPrivate.problem_13_2_supply
#print axioms Krishna.MultiunitPrivate.problem_13_2_strict
#print axioms Krishna.MultiunitPrivate.problem_13_2
#print axioms Krishna.MultiunitPrivate.unitValue_first
#print axioms Krishna.MultiunitPrivate.unitValue_eq_of_atom
#print axioms Krishna.MultiunitPrivate.cdf_atom
#print axioms Krishna.MultiunitPrivate.squareSecond
#print axioms Krishna.MultiunitPrivate.measurable_squareSecond
#print axioms Krishna.MultiunitPrivate.integral_sqrt_cdf
#print axioms Krishna.MultiunitPrivate.problem_13_1
#print axioms Krishna.MultiunitPrivate.problem_13_1_instance
#print axioms Krishna.MultiunitPrivate.problem_13_3_degenerate
#print axioms Krishna.MultiunitPrivate.problem_13_3_no_density
#print axioms Krishna.MultiunitPrivate.gammaBid
#print axioms Krishna.MultiunitPrivate.gammaBid_isBNEOn
#print axioms Krishna.MultiunitPrivate.problem_13_3_everywhere
#print axioms Krishna.MultiunitPrivate.problem_13_3
#print axioms Krishna.MultiunitPrivate.problem_13_3_instance
#print axioms Krishna.MultiunitPrivate.problem_13_3_truthful
#print axioms Krishna.MultiunitPrivate.bidGain
#print axioms Krishna.MultiunitPrivate.discriminatory_payoff_eq
#print axioms Krishna.MultiunitPrivate.discriminatory_payoff_le_units
#print axioms Krishna.MultiunitPrivate.le_discriminatory_payoff_units
#print axioms Krishna.MultiunitPrivate.discriminatory_payoff_eq_units
#print axioms Krishna.MultiunitPrivate.claim_13_discriminatory_truthful
#print axioms Krishna.MultiunitPrivate.measurable_bidGain
#print axioms Krishna.MultiunitPrivate.integral_bidGain
#print axioms Krishna.MultiunitPrivate.integral_unitTie
#print axioms Krishna.MultiunitPrivate.integrable_discriminatory_payoff
#print axioms Krishna.MultiunitPrivate.claim_13_discriminatory_units
#print axioms Krishna.MultiunitPrivate.equation_13_7
#print axioms Krishna.MultiunitPrivate.claim_13_discriminatory_regions
#print axioms Krishna.MultiunitPrivate.totalValue_combination
#print axioms Krishna.MultiunitPrivate.claim_13_optimal_convex
#print axioms Krishna.MultiunitPrivate.continuous_cdf
#print axioms Krishna.MultiunitPrivate.DenselyOptimal
#print axioms Krishna.MultiunitPrivate.DenselyOptimal.continuousAt
#print axioms Krishna.MultiunitPrivate.DenselyOptimal.optimal
#print axioms Krishna.MultiunitPrivate.hasDerivAt_of_optimal
#print axioms Krishna.MultiunitPrivate.common_bid_proportional
#print axioms Krishna.MultiunitPrivate.rivalValue
#print axioms Krishna.MultiunitPrivate.measurable_rivalValue
#print axioms Krishna.MultiunitPrivate.rivalBid_compare
#print axioms Krishna.MultiunitPrivate.ae_values
#print axioms Krishna.MultiunitPrivate.rivalValue_atom
#print axioms Krishna.MultiunitPrivate.rivalCDF
#print axioms Krishna.MultiunitPrivate.rivalCDF_monotone
#print axioms Krishna.MultiunitPrivate.rivalCDF_pos
#print axioms Krishna.MultiunitPrivate.rivalValue_one_high
#print axioms Krishna.MultiunitPrivate.rivalValue_le
#print axioms Krishna.MultiunitPrivate.measure_real_lt
#print axioms Krishna.MultiunitPrivate.rivalCDF_lt
#print axioms Krishna.MultiunitPrivate.common_bid_interim
#print axioms Krishna.MultiunitPrivate.antitone_update
#print axioms Krishna.MultiunitPrivate.update_mem_valueSet
#print axioms Krishna.MultiunitPrivate.proposition_13_7
#print axioms Krishna.MultiunitPrivate.competingCDF
#print axioms Krishna.MultiunitPrivate.claim_13_stochastic_dominance
#print axioms Krishna.MultiunitPrivate.interim_of_noAtoms
#print axioms Krishna.MultiunitPrivate.interim_optimal
#print axioms Krishna.MultiunitPrivate.hasDerivAt_bidValue
#print axioms Krishna.MultiunitPrivate.equation_13_8
#print axioms Krishna.MultiunitPrivate.equation_13_9
#print axioms Krishna.MultiunitPrivate.equation_13_10
#print axioms Krishna.MultiunitPrivate.claim_13_flat_direction
#print axioms Krishna.MultiunitPrivate.claim_13_separable
#print axioms Krishna.MultiunitPrivate.claim_13_isobid
#print axioms Krishna.MultiunitPrivate.claim_13_isobid_printed_false
#print axioms Krishna.MultiunitPrivate.bidCDF
#print axioms Krishna.MultiunitPrivate.bidCDF_mem
#print axioms Krishna.MultiunitPrivate.bidCDF_mono
#print axioms Krishna.MultiunitPrivate.measurable_bid_unit
#print axioms Krishna.MultiunitPrivate.twoBidder_integrable
#print axioms Krishna.MultiunitPrivate.twoBidder_upper
#print axioms Krishna.MultiunitPrivate.twoBidder_lower
#print axioms Krishna.MultiunitPrivate.near_bid
#print axioms Krishna.MultiunitPrivate.upper_unit
#print axioms Krishna.MultiunitPrivate.symmetric_payoff_ge
#print axioms Krishna.MultiunitPrivate.symmetric_bid_le
#print axioms Krishna.MultiunitPrivate.symmetric_optimal
#print axioms Krishna.MultiunitPrivate.claim_13_highest_bid
#print axioms Krishna.MultiunitPrivate.equation_13_6
#print axioms Krishna.MultiunitPrivate.IsBestBid
#print axioms Krishna.MultiunitPrivate.IsBidCDF
#print axioms Krishna.MultiunitPrivate.IsBidCDF.mk
#print axioms Krishna.MultiunitPrivate.IsBidCDF.cont
#print axioms Krishna.MultiunitPrivate.IsBidCDF.mono
#print axioms Krishna.MultiunitPrivate.IsBidCDF.zero
#print axioms Krishna.MultiunitPrivate.IsBidCDF.pos
#print axioms Krishna.MultiunitPrivate.IsBidCDF.le_one
#print axioms Krishna.MultiunitPrivate.isBidCDF_uniform
#print axioms Krishna.MultiunitPrivate.topBid
#print axioms Krishna.MultiunitPrivate.lowBid
#print axioms Krishna.MultiunitPrivate.bestValue
#print axioms Krishna.MultiunitPrivate.IsBidCDF.nonneg
#print axioms Krishna.MultiunitPrivate.IsBestBid.pos
#print axioms Krishna.MultiunitPrivate.IsBestBid.lt_of_lt
#print axioms Krishna.MultiunitPrivate.IsBestBid.lt_of_gt
#print axioms Krishna.MultiunitPrivate.IsBestBid.mono
#print axioms Krishna.MultiunitPrivate.isBestBid_isCompact
#print axioms Krishna.MultiunitPrivate.exists_bestBid
#print axioms Krishna.MultiunitPrivate.topBid_spec
#print axioms Krishna.MultiunitPrivate.lowBid_spec
#print axioms Krishna.MultiunitPrivate.lowBid_le_topBid
#print axioms Krishna.MultiunitPrivate.IsBestBid.value
#print axioms Krishna.MultiunitPrivate.bestValue_pos
#print axioms Krishna.MultiunitPrivate.IsBestBid.value_le
#print axioms Krishna.MultiunitPrivate.tendsto_right
#print axioms Krishna.MultiunitPrivate.tendsto_left
#print axioms Krishna.MultiunitPrivate.bestValue_lipschitz
#print axioms Krishna.MultiunitPrivate.bestValue_continuousOn
#print axioms Krishna.MultiunitPrivate.bestValue_hasDerivWithinAt
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.mk
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.deriv₁
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.deriv₂
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.cont₁
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.cont₂
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.pos₁
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.pos₂
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.top₁
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.top₂
#print axioms Krishna.MultiunitPrivate.ReverseHazardDominates.dom
#print axioms Krishna.MultiunitPrivate.reverseHazard_strictMonoOn
#print axioms Krishna.MultiunitPrivate.bestValue_ratio_anti
#print axioms Krishna.MultiunitPrivate.aggression_weak
#print axioms Krishna.MultiunitPrivate.aggression_core
#print axioms Krishna.MultiunitPrivate.isBidCDF_of_noAtoms
#print axioms Krishna.MultiunitPrivate.aggression_of_bids
#print axioms Krishna.MultiunitPrivate.claim_13_second_unit_aggressive
#print axioms Krishna.MultiunitPrivate.claim_13_multiuse_reverse_hazard
#print axioms Krishna.MultiunitPrivate.multiuse_reverse_hazard_uniform
#print axioms Krishna.MultiunitPrivate.claim_13_multiuse_marginals
#print axioms Krishna.MultiunitPrivate.cdf_zero_null
#print axioms Krishna.MultiunitPrivate.symmetric_noAtoms
#print axioms Krishna.MultiunitPrivate.OptimalBids
#print axioms Krishna.MultiunitPrivate.SeparableBids
#print axioms Krishna.MultiunitPrivate.le_first
#print axioms Krishna.MultiunitPrivate.claim_13_sloping
#print axioms Krishna.MultiunitPrivate.logConcave_between
#print axioms Krishna.MultiunitPrivate.separableBids_of_logConcave
#print axioms Krishna.MultiunitPrivate.bid_le_of_common
#print axioms Krishna.MultiunitPrivate.box_small
#print axioms Krishna.MultiunitPrivate.equilibrium_aggression
#print axioms Krishna.MultiunitPrivate.proposition_13_6
#print axioms Krishna.MultiunitPrivate.conditionalMean
#print axioms Krishna.MultiunitPrivate.measure_le_of_initial
#print axioms Krishna.MultiunitPrivate.ae_interval_pos
#print axioms Krishna.MultiunitPrivate.integrableOn_below
#print axioms Krishna.MultiunitPrivate.conditionalMean_mul
#print axioms Krishna.MultiunitPrivate.conditionalMean_mem
#print axioms Krishna.MultiunitPrivate.conditionalMean_split
#print axioms Krishna.MultiunitPrivate.conditionalMean_mono_aux
#print axioms Krishna.MultiunitPrivate.conditionalMean_mono
#print axioms Krishna.MultiunitPrivate.conditionalMean_lt
#print axioms Krishna.MultiunitPrivate.conditionalMean_optimal
#print axioms Krishna.MultiunitPrivate.orderStat_comp_monotone
#print axioms Krishna.MultiunitPrivate.card_rivals
#print axioms Krishna.MultiunitPrivate.competing_single
#print axioms Krishna.MultiunitPrivate.kthLaw
#print axioms Krishna.MultiunitPrivate.kthLaw_eq
#print axioms Krishna.MultiunitPrivate.isProbabilityMeasure_kthLaw
#print axioms Krishna.MultiunitPrivate.kthLaw_nonneg
#print axioms Krishna.MultiunitPrivate.kthLaw_noAtoms
#print axioms Krishna.MultiunitPrivate.kthLaw_pos
#print axioms Krishna.MultiunitPrivate.kthMeanBid
#print axioms Krishna.MultiunitPrivate.kthMeanBid_eq
#print axioms Krishna.MultiunitPrivate.measurable_oneUnitBid
#print axioms Krishna.MultiunitPrivate.measurable_kthMeanBid
#print axioms Krishna.MultiunitPrivate.kthMeanBid_rival
#print axioms Krishna.MultiunitPrivate.claim_13_single_discriminatory
#print axioms Krishna.MultiunitPrivate.claim_13_single_discriminatory_efficient
#print axioms Krishna.MultiunitPrivate.KindType
#print axioms Krishna.MultiunitPrivate.kindFirst
#print axioms Krishna.MultiunitPrivate.kindSecond
#print axioms Krishna.MultiunitPrivate.kindMarginal
#print axioms Krishna.MultiunitPrivate.kind_bounds
#print axioms Krishna.MultiunitPrivate.kindBid
#print axioms Krishna.MultiunitPrivate.kindValue
#print axioms Krishna.MultiunitPrivate.kindLaw
#print axioms Krishna.MultiunitPrivate.measurable_kindFirst
#print axioms Krishna.MultiunitPrivate.measurable_kindPair
#print axioms Krishna.MultiunitPrivate.measurable_kindBid
#print axioms Krishna.MultiunitPrivate.measurable_kindValue
#print axioms Krishna.MultiunitPrivate.ae_kindLaw
#print axioms Krishna.MultiunitPrivate.isProbabilityMeasure_kindLaw
#print axioms Krishna.MultiunitPrivate.integral_kindLaw
#print axioms Krishna.MultiunitPrivate.integral_kind_step
#print axioms Krishna.MultiunitPrivate.kindBid_rival
#print axioms Krishna.MultiunitPrivate.measurable_kindSecond
#print axioms Krishna.MultiunitPrivate.kindGain
#print axioms Krishna.MultiunitPrivate.kindGain_eq
#print axioms Krishna.MultiunitPrivate.kindGain_le
#print axioms Krishna.MultiunitPrivate.kindBid_isBNE
#print axioms Krishna.MultiunitPrivate.SameOutcome
#print axioms Krishna.MultiunitPrivate.oneClosed
#print axioms Krishna.MultiunitPrivate.mem_openClaims_oneClosed
#print axioms Krishna.MultiunitPrivate.openClaims_oneClosed
#print axioms Krishna.MultiunitPrivate.card_openClaims_oneClosed
#print axioms Krishna.MultiunitPrivate.oneClosed_pairs
#print axioms Krishna.MultiunitPrivate.oneClosed_ne_start
#print axioms Krishna.MultiunitPrivate.ascendingPath_zero
#print axioms Krishna.MultiunitPrivate.first_price_zero
#print axioms Krishna.MultiunitPrivate.exists_closed_at_start
#print axioms Krishna.MultiunitPrivate.units_le_one_of_closed
#print axioms Krishna.MultiunitPrivate.path_one_of_closed
#print axioms Krishna.MultiunitPrivate.end_of_oneClosed
#print axioms Krishna.MultiunitPrivate.plan_of_oneClosed
#print axioms Krishna.MultiunitPrivate.outcome_of_oneClosed
#print axioms Krishna.MultiunitPrivate.path_ne_oneClosed
#print axioms Krishna.MultiunitPrivate.ascending_congr
#print axioms Krishna.MultiunitPrivate.path_one_congr
#print axioms Krishna.MultiunitPrivate.fin_two_add
#print axioms Krishna.MultiunitPrivate.ae_two_types
#print axioms Krishna.MultiunitPrivate.integral_post_two
#print axioms Krishna.MultiunitPrivate.uniform_two_outcome
#print axioms Krishna.MultiunitPrivate.SameOutcome.payoff
#print axioms Krishna.MultiunitPrivate.kindBids
#print axioms Krishna.MultiunitPrivate.kindBids_antitone
#print axioms Krishna.MultiunitPrivate.kind_three_outcome
#print axioms Krishna.MultiunitPrivate.kind_single_price
#print axioms Krishna.MultiunitPrivate.kind_large_outcome
#print axioms Krishna.MultiunitPrivate.kindPayoff
#print axioms Krishna.MultiunitPrivate.kindLearning
#print axioms Krishna.MultiunitPrivate.measurable_kindPayoff
#print axioms Krishna.MultiunitPrivate.measurable_kindLearning
#print axioms Krishna.MultiunitPrivate.integral_kindLearning
#print axioms Krishna.MultiunitPrivate.learningStrategy
#print axioms Krishna.MultiunitPrivate.ae_kind_interior
#print axioms Krishna.MultiunitPrivate.kind_three_payoffs
#print axioms Krishna.MultiunitPrivate.exists_early_bidder
#print axioms Krishna.MultiunitPrivate.ae_no_early_exit
#print axioms Krishna.MultiunitPrivate.not_isBNE_of_sameOutcome
#print axioms Krishna.MultiunitPrivate.claim_13_english_equivalence_printed_false
