/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatistics
import Mathlib.Topology.Instances.NNReal.Lemmas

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
