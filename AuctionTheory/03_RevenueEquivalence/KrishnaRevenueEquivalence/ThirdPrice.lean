/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.AllPay
import KrishnaRevenueEquivalence.RivalOrderStatistics

/-!
# Third-price auctions: rules, dominance and expected payments

Krishna, *Auction Theory*, §3.2.1 (pp. 30-32). There are at least three bidders. The highest bidder
gets the object and pays the third-highest bid.

* `thirdPrice`: the auction. For the winner the third-highest bid is the second-highest bid of his
  rivals (`orderStat_three_eq`).
* `claim_3_e`: bidding below one's value is dominated, by bidding one's value.
* `claim_3_f`: bidding above one's value is not dominated, if the value is positive;
  `claim_3_f_zero` shows that the value must be positive.
* `equation_3_4`: the expected payment in terms of the density of `Y₂` given `Y₁ < x`;
  `equation_3_3`: its value in an increasing equilibrium.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rules -/

omit [DecidableEq ι] in
variable (ι) in
/-- **The third-price auction** (Krishna, p. 30) with reserve price `r`: the highest bidder gets the
object and pays the third-highest bid, or `r` if that is larger. -/
noncomputable def thirdPrice (r : ℝ) : Format ι where
  reserve := r
  payWin b _ := max r (orderStat 3 b)
  payLose _ _ := 0

/-- For a highest bidder the third-highest bid is the second-highest bid of the others. -/
theorem orderStat_three_eq (h3 : 3 ≤ Fintype.card ι) {b : ι → ℝ} {i : ι} (h : ∀ j, b j ≤ b i) :
    orderStat 3 b = secondRival b i := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  refine eq_of_forall_ge_iff fun y => ?_
  rw [secondRival, orderStat_le_iff (by norm_num) h3, orderStat_le_iff (by norm_num) (by omega)]
  have h1 : (Finset.univ.filter fun j : {j // j ≠ i} => y < b j).card =
      ((Finset.univ.filter fun j => y < b j).erase i).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext j
    simp [and_comm]
  rw [h1]
  by_cases hy : y < b i
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hy⟩)]
    have hi : i ∈ Finset.univ.filter fun j => y < b j :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hy⟩
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega
  · have h0 : (Finset.univ.filter fun j => y < b j) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ hj => hy (hj.trans_le (h j))
    rw [h0]
    simp

theorem thirdPrice_payoff (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (thirdPrice ι r).payoff b i v = winProb r b i * (v - max r (secondRival b i)) := by
  by_cases hi : i ∈ winners r b
  · simp only [Format.payoff, thirdPrice, orderStat_three_eq h3 (mem_winners.1 hi).2]
    ring
  · simp [Format.payoff, thirdPrice, winProb_of_notMem hi]

theorem thirdPrice_payment (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) :
    (thirdPrice ι r).payment b i = winProb r b i * max r (secondRival b i) := by
  by_cases hi : i ∈ winners r b
  · simp only [Format.payment, thirdPrice, orderStat_three_eq h3 (mem_winners.1 hi).2]
    ring
  · simp [Format.payment, thirdPrice, winProb_of_notMem hi]

omit [DecidableEq ι] in
theorem thirdPrice_isMeasurable (r : ℝ) : (thirdPrice ι r).IsMeasurable :=
  ⟨fun _ => measurable_const.max (measurable_orderStat 3), fun _ => measurable_const⟩

omit [DecidableEq ι] in
/-- The winner of a third-price auction pays at most his bid. -/
theorem thirdPrice_paysAtMostBid (h3 : 3 ≤ Fintype.card ι) : PaysAtMostBid (thirdPrice ι 0) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun b i hi => ⟨le_max_left _ _, max_le (le_max_right _ _) ?_⟩,
    fun _ _ => ⟨le_rfl, le_max_right _ _⟩⟩
  rw [orderStat_three_eq h3 (mem_winners.1 hi).2]
  exact ((secondRival_le h3 b i).trans (highestRival_le_of_mem_winners hi)).trans (le_max_left _ _)

/-- The payoff from the bid `z` against the bids `b` of the others: it depends only on the two
highest rival bids. -/
theorem thirdPrice_payoff_update (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (thirdPrice ι r).payoff (Function.update b i z) i v =
      winProb r (Function.update b i z) i * (v - max r (secondRival b i)) := by
  rw [thirdPrice_payoff h3, secondRival_update]

/-- A bid above the reserve price and all rival bids wins for sure; a bid below a rival bid or the
reserve price loses. -/
theorem winProb_update_of_lt [Nontrivial ι] {r : ℝ} {b : ι → ℝ} {i : ι} {z : ℝ} (hr : r ≤ z)
    (h : highestRival b i < z) : winProb r (Function.update b i z) i = 1 :=
  winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]
    exact (highestRival_lt_iff b i z).1 h j hj

theorem winProb_update_of_gt [Nontrivial ι] {r : ℝ} {b : ι → ℝ} {i : ι} {z : ℝ}
    (h : z < highestRival b i) : winProb r (Function.update b i z) i = 0 := by
  obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
  exact winProb_of_lt (j := j) (by
    rw [Function.update_self, Function.update_of_ne hj, ← hb]; exact h)

/-! ### Dominance -/

/-- Against any bids of the others, bidding the value `v` is at least as good as bidding less. -/
theorem thirdPrice_payoff_le_of_le (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι)
    {v z : ℝ} (hz : z ≤ v) : (thirdPrice ι r).payoff (Function.update b i z) i v ≤
      (thirdPrice ι r).payoff (Function.update b i v) i v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rcases hz.eq_or_lt with rfl | hlt
  · exact le_rfl
  rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3]
  have hle := secondRival_le h3 b i
  by_cases hw : i ∈ winners r (Function.update b i z)
  · have h1 := reserve_le_of_mem_winners hw
    have h2 := highestRival_le_of_mem_winners hw
    rw [Function.update_self] at h1 h2
    rw [highestRival_update] at h2
    rw [winProb_update_of_lt (h1.trans hz) (h2.trans_lt hlt), one_mul]
    exact mul_le_of_le_one_left (sub_nonneg.2 (max_le (h1.trans hz) ((hle.trans h2).trans hz)))
      (winProb_le_one _ _ _)
  · rw [winProb_of_notMem hw, zero_mul]
    by_cases hv : i ∈ winners r (Function.update b i v)
    · have h1 := reserve_le_of_mem_winners hv
      have h2 := highestRival_le_of_mem_winners hv
      rw [Function.update_self] at h1 h2
      rw [highestRival_update] at h2
      exact mul_nonneg (winProb_nonneg _ _ _) (sub_nonneg.2 (max_le h1 (hle.trans h2)))
    · rw [winProb_of_notMem hv, zero_mul]

/-- The bids of the rivals of `i` when one of them, `j`, bids `p` and the others bid `q ≤ p`: the
highest rival bid is `p`, and the second-highest is `q`. -/
theorem two_bids (h3 : 3 ≤ Fintype.card ι) {i j : ι} (hj : j ≠ i) {p q : ℝ} (hqp : q ≤ p) :
    highestRival (fun k => if k = j then p else q) i = p ∧
      secondRival (fun k => if k = j then p else q) i = q := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hmax : ∀ k : {k // k ≠ i}, (if (k : ι) = j then p else q) ≤
      if ((⟨j, hj⟩ : {k // k ≠ i}) : ι) = j then p else q := fun k => by
    simp only [↓reduceIte]; split_ifs <;> [exact le_rfl; exact hqp]
  constructor
  · rw [highestRival, orderStat_one_eq_of_forall_le (i := (⟨j, hj⟩ : {k // k ≠ i})) hmax]
    simp
  · rw [secondRival, orderStat_two_eq_of_forall_le (i := (⟨j, hj⟩ : {k // k ≠ i})) hmax (by omega)]
    have hne : Nonempty {k : {k // k ≠ i} // k ≠ ⟨j, hj⟩} :=
      Fintype.card_pos_iff.1 (by simp only [Fintype.card_subtype_compl, Fintype.card_unique]; omega)
    have : (fun k : {k : {k // k ≠ i} // k ≠ ⟨j, hj⟩} => if ((k : {k // k ≠ i}) : ι) = j then p
        else q) = fun _ => q := by
      funext k
      have : ((k : {k // k ≠ i}) : ι) ≠ j := fun h => k.2 (Subtype.ext h)
      simp only [this, ↓reduceIte]
    rw [this, orderStat_one_eq_of_forall_le (i := hne.some) fun _ => le_rfl]

/-- **p. 32** (Krishna): in a third-price auction it is dominated to bid below one's value. A
strategy that bids below the value at some positive value `x₀` is dominated, in the sense of
Appendix F, by the strategy that corrects such bids to the value. The values can have any joint
distribution. -/
theorem claim_3_e (h3 : 3 ≤ Fintype.card ι) (S : SignalStructure fun _ : ι => ℝ) (i : ι)
    {α : ℝ → ℝ} {x₀ : ℝ} (hx : 0 < x₀) (hα : α x₀ < x₀) :
    ((thirdPrice ι 0).game S).Dominates i (fun x => max (α x) x) α := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun x a => ?_, ?_⟩
  · simp only [Format.game]
    rcases le_total (α (x i)) (x i) with h | h
    · rw [max_eq_right h]
      exact thirdPrice_payoff_le_of_le h3 0 a i h
    · rw [max_eq_left h]
  · obtain ⟨j, hj⟩ := exists_ne i
    set p := max ((α x₀ + x₀) / 2) (x₀ / 2) with hp
    have hp0 : 0 < p := (half_pos hx).trans_le (le_max_right _ _)
    have hpx : p < x₀ := max_lt (by linarith) (by linarith)
    have hαp : α x₀ < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨h1, h2⟩ := two_bids h3 hj hp0.le
    refine ⟨fun _ => x₀, fun k => if k = j then p else 0, ?_⟩
    simp only [Format.game]
    rw [max_eq_right hα.le, thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (by rwa [h1]), winProb_update_of_lt hx.le (by rwa [h1])]
    simpa using hx

/-- **p. 32** (Krishna): in a third-price auction it is not dominated to bid above one's value. A
strategy that bids the value or more at every positive value, and the value itself at values
`x ≤ 0`, is undominated in the sense of Appendix F. -/
theorem claim_3_f (h3 : 3 ≤ Fintype.card ι) (S : SignalStructure fun _ : ι => ℝ) (i : ι)
    {α : ℝ → ℝ} (hpos : ∀ x, 0 < x → x ≤ α x) (hneg : ∀ x, x ≤ 0 → α x = x) :
    ((thirdPrice ι 0).game S).IsUndominated i α := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rintro ⟨α', hle, x, a, hlt⟩
  simp only [Format.game] at hle hlt
  have hne : α' (x i) ≠ α (x i) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨j, hj⟩ := exists_ne i
  rcases le_or_gt (x i) 0 with h0 | h0
  · -- at a value `x ≤ 0` the strategy yields `0`, and nothing yields more
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3] at hlt
    have h1 : winProb 0 (Function.update a i (α' (x i))) i * (x i - max 0 (secondRival a i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _)
        (by linarith [le_max_left 0 (secondRival a i)])
    have h2 : winProb 0 (Function.update a i (α (x i))) i *
        (x i - max 0 (secondRival a i)) = 0 := by
      rw [hneg _ h0]
      rcases h0.lt_or_eq with h | h
      · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
      · by_cases hw : i ∈ winners 0 (Function.update a i (x i))
        · have h4 := highestRival_le_of_mem_winners hw
          rw [Function.update_self, highestRival_update, h] at h4
          rw [max_eq_left ((secondRival_le h3 a i).trans h4), h, sub_zero, mul_zero]
        · rw [winProb_of_notMem hw, zero_mul]
    linarith
  have hαx := hpos _ h0
  rcases lt_or_gt_of_ne hne with h | h
  · -- a lower bid loses against rival bids just below `α x` and `0`
    set p := max ((α' (x i) + α (x i)) / 2) (α (x i) / 2) with hp
    have hp0 : 0 < p := (half_pos (h0.trans_le hαx)).trans_le (le_max_right _ _)
    have hpx : p < α (x i) := max_lt (by linarith) (by linarith)
    have hαp : α' (x i) < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨h1, h2⟩ := two_bids h3 hj hp0.le
    have h4 := hle x fun k => if k = j then p else 0
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (z := α' (x i)) (by rwa [h1]),
      winProb_update_of_lt (z := α (x i)) (h0.le.trans hαx) (by rwa [h1])] at h4
    simp only [max_self, sub_zero, one_mul, zero_mul] at h4
    linarith
  · -- a higher bid wins at a price above the value against rival bids just above `α x`
    obtain ⟨h1, h2⟩ := two_bids h3 hj (le_refl ((α (x i) + α' (x i)) / 2))
    have h4 := hle x fun k => if k = j then (α (x i) + α' (x i)) / 2
      else (α (x i) + α' (x i)) / 2
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (z := α (x i)) (by rw [h1]; linarith),
      winProb_update_of_lt (z := α' (x i)) (by linarith) (by rw [h1]; linarith),
      max_eq_right (by linarith)] at h4
    linarith

/-- For a bidder with value `0` it *is* dominated to bid a positive amount: bidding `0` is never
worse, and better if the rivals' bids are between `0` and his bid. So the claim on p. 32 needs a
positive value. -/
theorem claim_3_f_zero (h3 : 3 ≤ Fintype.card ι) (i : ι) {z : ℝ} (hz : 0 < z) :
    (∀ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i z) i 0 ≤
        (thirdPrice ι 0).payoff (Function.update b i 0) i 0) ∧
      ∃ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i z) i 0 <
        (thirdPrice ι 0).payoff (Function.update b i 0) i 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h0 : ∀ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i 0) i 0 = 0 := fun b => by
    rw [thirdPrice_payoff_update h3]
    by_cases hw : i ∈ winners 0 (Function.update b i 0)
    · have h4 := highestRival_le_of_mem_winners hw
      rw [Function.update_self, highestRival_update] at h4
      rw [max_eq_left ((secondRival_le h3 b i).trans h4), sub_zero, mul_zero]
    · rw [winProb_of_notMem hw, zero_mul]
  constructor
  · intro b
    rw [h0, thirdPrice_payoff_update h3]
    exact mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _)
      (by linarith [le_max_left 0 (secondRival b i)])
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨h1, h2⟩ := two_bids h3 hj (le_refl (z / 2))
    refine ⟨fun k => if k = j then z / 2 else z / 2, ?_⟩
    rw [h0, thirdPrice_payoff_update h3, h2, winProb_update_of_lt hz.le (by rw [h1]; linarith),
      max_eq_right (by linarith)]
    linarith

/-! ### Expected payments -/

/-- The bids of the rivals of `i` in terms of their values: if they follow an increasing strategy,
the two highest bids are the bids at the two highest values. -/
theorem rival_bids (h3 : 3 ≤ Fintype.card ι) {ω : EReal} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (halfSupport ω)) (i : ι) {y : ι → ℝ} (hy : ∀ j, y j ∈ openSupport ω) :
    highestRival (fun j => β (y j)) i = β (highestRival y i) ∧
      secondRival (fun j => β (y j)) i = β (secondRival y i) := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  exact ⟨orderStat_comp_of_strictMonoOn (x := fun j : {j // j ≠ i} => y j) hβ
      (fun j => openSupport_subset_half _ (hy j)) le_rfl (by omega),
    orderStat_comp_of_strictMonoOn (x := fun j : {j // j ≠ i} => y j) hβ
      (fun j => openSupport_subset_half _ (hy j)) (by norm_num) (by omega)⟩

/-- The two highest rival values are in the interior of the support. -/
theorem rival_values_mem (h3 : 3 ≤ Fintype.card ι) {ω : EReal} (i : ι) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ openSupport ω) :
    highestRival y i ∈ openSupport ω ∧ secondRival y i ∈ openSupport ω := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  constructor
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl (by omega) fun j : {j // j ≠ i} => y j
    exact (show highestRival y i = _ from hj) ▸ hy j
  · obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num) (by omega)
      fun j : {j // j ≠ i} => y j
    exact (show secondRival y i = _ from hj) ▸ hy j

omit [DecidableEq ι] in
/-- Almost surely all values are in the interior of the support. -/
theorem ae_values_mem (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport

/-- The expected payment in a third-price auction if the others follow the increasing strategy `β`
with nonnegative bids, and the bid `b` beats exactly the rivals with values below `z`:
`E[β(Y₂); Y₁ < z]`. -/
theorem thirdPrice_interimPayment (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {b z : ℝ} (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hbz : ∀ y ∈ openSupport D.ω, β y < b ↔ y < z) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i b =
      ∫ y in (0 : ℝ)..z, β y * secondBelowPDF D (Fintype.card ι - 1) z y := by
  have := D.isProbabilityMeasure_law
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [← secondRival_integral D h3 i (half_aemeasurable hβ.monotoneOn) hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_values_mem D, winProb_ae_eq_indicator (β := fun _ => β)
    (μ := fun _ : ι => D.law) (i := i) hb fun _ _ => half_law_eq_zero hβ b] with y hy hw
  obtain ⟨h1, h2⟩ := rival_bids h3 hβ.monotoneOn i hy
  obtain ⟨h4, h5⟩ := rival_values_mem h3 i hy
  rw [thirdPrice_payment h3, hw, secondRival_update, h2, max_eq_right (h0.trans
    (hβ.monotoneOn (zero_mem_half D.ω_pos) (openSupport_subset_half _ h5) h5.1.le))]
  by_cases h : highestRival y i < z
  · rw [Set.indicator_of_mem (show highestRival y i ∈ Set.Iio z from h),
      Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < b} from fun j hj =>
        (hbz _ (hy j)).2 ((highestRival_lt_iff y i z).1 h j hj)), one_mul]
  · rw [Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio z from h),
      Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < b} from fun h' =>
        h ((highestRival_lt_iff y i z).2 fun j hj => (hbz _ (hy j)).1 (h' j hj))), zero_mul]

/-- **(3.4)** (Krishna, p. 31). If all follow an increasing strategy `β` with nonnegative bids in a
third-price auction with `N ≥ 3` bidders, the expected payment of a bidder with value `x` is

`m^III(x) = ∫₀ˣ β(y) (N-1) (F(x) - F(y)) f₁^{(N-2)}(y) dy`. -/
theorem equation_3_4 (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      ∫ y in (0 : ℝ)..x, β y * (((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F x - D.F y) *
        highestPDF D (Fintype.card ι - 2) y) :=
  thirdPrice_interimPayment h3 hβ h0 i
    (h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hx hx.1)) hx.1
    fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hx

/-- **(3.4)**, first line (Krishna, p. 31): `m^III(x) = F₁^{(N-1)}(x) E[β(Y₂) | Y₁ < x]`, where
`Y₁ ≥ Y₂` are the two highest of the `N - 1` other values. -/
theorem equation_3_4_cond (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) (hx0 : 0 < x) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      D.F x ^ (Fintype.card ι - 1) *
        ∫ y, β (orderStat 2 y) ∂(ProbabilityTheory.cond
          (Measure.pi fun _ : Fin (Fintype.card ι - 1) => D.law) {y | orderStat 1 y < x}) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hP : (Measure.pi fun _ : Fin (Fintype.card ι - 1) => D.law) {y | orderStat 1 y < x} =
      ENNReal.ofReal (D.F x ^ (Fintype.card ι - 1)) := by
    have h1 := orderStatLaw_one_Iio D.law (m := Fintype.card ι - 1) (by omega) x
    rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
      ← ENNReal.ofReal_pow (D.F_nonneg x)] at h1
    exact h1
  have hF : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  rw [equation_3_4 h3 hβ h0 i hx, ProbabilityTheory.cond, integral_smul_measure, hP,
    rivalSecond_integral D (Fintype.card_fin _) (by omega) (half_aemeasurable hβ.monotoneOn) hx.1,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hF.le, smul_eq_mul, mul_inv_cancel_left₀ hF.ne']
  rfl

/-- **(3.3)** (Krishna, p. 30): by revenue equivalence, `m^III(x) = ∫₀ˣ y g(y) dy` in an increasing
equilibrium of the third-price auction. The condition `m(0) = 0` holds automatically. -/
theorem equation_3_3 (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) (i : ι) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      ∫ y in (0 : ℝ)..x, y * highestPDF D (Fintype.card ι - 1) y := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact (equation_3_2 (thirdPrice_isMeasurable 0) h i
    ((thirdPrice_paysAtMostBid h3).payment_zero (thirdPrice_isMeasurable 0) h i) hx).1

end Krishna.RevenueEquivalence
