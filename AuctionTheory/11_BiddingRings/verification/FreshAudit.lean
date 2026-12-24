import KrishnaMechanismDesign.VCGSecondPrice
import KrishnaMechanismDesign.UniformValues
import KrishnaMechanismDesign.TwoAgents
import KrishnaPrivateValues.OptimalReserve
import KrishnaPrivateValues.ReservePrices
import KrishnaPrivateValues.FirstPrice
import Mathlib.Probability.ConditionalProbability
import KrishnaMechanismDesign.ProblemPartnership
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A bidding ring in a second-price auction

Krishna, *Auction Theory*, §11.1 (pp. 158-161), at given values.

* `topOr r S x = max {Y₁^S, r}`: the highest of the values of the bidders in `S` and of the reserve
  price `r`. The book's `P_i` is `topOr r (univ.erase i) x` and its `P̂_I` is
  `topOr r (univ \ C) x`, where `C` is the ring.
* `collusive C r`: the auction in which the ring `C` colludes efficiently. A member with the highest
  value in the ring, chosen at random in a tie, bids his value; the other members do not make a
  serious bid; the bidders outside the ring bid their values.
* `claim_11_a_*`: the bids that are weakly dominant for an outsider and for the ring as a whole.
* `claim_11_b_*` to `claim_11_h_*`: prices, payoffs, the gains of the ring and the loss of the
  seller, and a larger ring, at every profile of values.
* `claim_11_i_*`: in the second-price auction the agreement is self-enforcing.

A nonserious bid is a bid below `r`, which never wins. The book also allows bids equal to `r`. Such
a bid makes no difference if the ring's representative bids more than `r`
(`nonserious_at_reserve`), but if no value reaches `r`, a member who bids `r` gets the object at a
price above its value to him (`nonserious_at_reserve_loss`).
-/

namespace Krishna.BiddingRings

open Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*}

/-! ### The highest value in a set of bidders -/

/-- Krishna, p. 158: `max {Y₁^S, r}`, where `Y₁^S` is the highest value among the bidders in
`S`. -/
noncomputable def topOr (r : ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ := S.fold max r x

theorem topOr_le_iff {r : ℝ} {S : Finset ι} {x : ι → ℝ} {c : ℝ} :
    topOr r S x ≤ c ↔ r ≤ c ∧ ∀ i ∈ S, x i ≤ c := Finset.fold_max_le c

theorem topOr_lt_iff {r : ℝ} {S : Finset ι} {x : ι → ℝ} {c : ℝ} :
    topOr r S x < c ↔ r < c ∧ ∀ i ∈ S, x i < c := Finset.fold_max_lt c

theorem lt_topOr_iff {r : ℝ} {S : Finset ι} {x : ι → ℝ} {c : ℝ} :
    c < topOr r S x ↔ c < r ∨ ∃ i ∈ S, c < x i := Finset.lt_fold_max c

theorem le_topOr (r : ℝ) (S : Finset ι) (x : ι → ℝ) : r ≤ topOr r S x :=
  (topOr_le_iff.1 le_rfl).1

theorem le_topOr_of_mem {r : ℝ} {S : Finset ι} {x : ι → ℝ} {i : ι} (h : i ∈ S) :
    x i ≤ topOr r S x := (topOr_le_iff.1 le_rfl).2 i h

theorem topOr_mono {r : ℝ} {S T : Finset ι} (h : S ⊆ T) (x : ι → ℝ) :
    topOr r S x ≤ topOr r T x :=
  topOr_le_iff.2 ⟨le_topOr _ _ _, fun _ hi => le_topOr_of_mem (h hi)⟩

theorem topOr_congr {r : ℝ} {S : Finset ι} {x y : ι → ℝ} (h : ∀ i ∈ S, x i = y i) :
    topOr r S x = topOr r S y :=
  eq_of_forall_ge_iff fun c => by
    rw [topOr_le_iff, topOr_le_iff]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i hi]

theorem topOr_empty (r : ℝ) (x : ι → ℝ) : topOr r ∅ x = r := rfl

theorem topOr_eq_max_top {r : ℝ} {S : Finset ι} (x : ι → ℝ)
    (h : S.Nonempty ∨ 0 ≤ r) : topOr r S x = max (orderStat 1 fun i : S => x i) r := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [topOr_le_iff, max_le_iff, and_comm]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hr : 0 ≤ r := h.resolve_left (by simp)
    have h0 : (orderStat 1 fun i : (∅ : Finset ι) => x i) = 0 := by simp [orderStat]
    rw [h0]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun h => ⟨hr.trans h, h⟩, fun h => h.2⟩
  · have : Nonempty S := hS.to_subtype
    rw [orderStat_one_le_iff]
    simp

theorem measurable_topOr (r : ℝ) (S : Finset ι) :
    Measurable fun x : ι → ℝ => topOr r S x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact measurable_const
  | insert a S ha ih =>
    have : (fun x : ι → ℝ => topOr r (insert a S) x) = fun x => max (x a) (topOr r S x) :=
      funext fun x => Finset.fold_insert ha
    rw [this]
    exact (measurable_pi_apply a).max ih

theorem topOr_update_of_notMem [DecidableEq ι] {r : ℝ} {S : Finset ι} {i : ι} (h : i ∉ S)
    (x : ι → ℝ) (z : ℝ) : topOr r S (Function.update x i z) = topOr r S x :=
  topOr_congr fun j hj => Function.update_of_ne (fun e : j = i => h (e ▸ hj)) _ _

/-! ### The ring at the auction -/

variable {C : Finset ι} {r : ℝ}

/-- The members of the ring `C` who report the highest value in the ring. -/
noncomputable def ringTop (C : Finset ι) (z : ι → ℝ) : Finset ι :=
  C.filter fun k => ∀ j ∈ C, z j ≤ z k

theorem mem_ringTop {z : ι → ℝ} {k : ι} : k ∈ ringTop C z ↔ k ∈ C ∧ ∀ j ∈ C, z j ≤ z k := by
  simp [ringTop]

theorem ringTop_nonempty (hC : C.Nonempty) (z : ι → ℝ) : (ringTop C z).Nonempty :=
  let ⟨k, hk, h⟩ := C.exists_max_image z hC
  ⟨k, mem_ringTop.2 ⟨hk, h⟩⟩

variable [DecidableEq ι]

/-- The probability that member `k` represents the ring when the reports are `z`: a member with the
highest report is chosen, with equal chances in a tie. -/
noncomputable def repChance (C : Finset ι) (z : ι → ℝ) (k : ι) : ℝ :=
  if k ∈ ringTop C z then ((ringTop C z).card : ℝ)⁻¹ else 0

theorem repChance_nonneg (C : Finset ι) (z : ι → ℝ) (k : ι) : 0 ≤ repChance C z k := by
  unfold repChance; split_ifs <;> positivity

theorem repChance_of_notMem {z : ι → ℝ} {k : ι} (h : k ∉ ringTop C z) : repChance C z k = 0 := by
  simp [repChance, h]

theorem repChance_of_mem {z : ι → ℝ} {k : ι} (h : k ∈ ringTop C z) :
    repChance C z k = ((ringTop C z).card : ℝ)⁻¹ := by
  simp [repChance, h]

theorem sum_repChance (hC : C.Nonempty) (z : ι → ℝ) : ∑ k ∈ C, repChance C z k = 1 := by
  have hsub : ringTop C z ⊆ C := Finset.filter_subset _ _
  have hc : ((ringTop C z).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 (ringTop_nonempty hC z)).ne'
  rw [← Finset.sum_subset hsub fun k _ hk => repChance_of_notMem hk,
    Finset.sum_congr rfl fun k hk => repChance_of_mem hk, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

theorem repChance_le_one (hC : C.Nonempty) (z : ι → ℝ) (k : ι) : repChance C z k ≤ 1 := by
  by_cases h : k ∈ ringTop C z
  · rw [← sum_repChance hC z]
    exact Finset.single_le_sum (fun j _ => repChance_nonneg C z j) (mem_ringTop.1 h).1
  · rw [repChance_of_notMem h]; exact zero_le_one

/-- A member whose report is higher than those of all other members represents the ring. -/
theorem repChance_of_forall_lt {z : ι → ℝ} {k : ι} (hk : k ∈ C)
    (h : ∀ j ∈ C, j ≠ k → z j < z k) : repChance C z k = 1 := by
  have : ringTop C z = {k} := by
    ext j
    rw [mem_ringTop, Finset.mem_singleton]
    refine ⟨fun hj => ?_, ?_⟩
    · by_contra hne
      exact absurd (hj.2 k hk) (not_le.2 (h j hj.1 hne))
    · rintro rfl
      exact ⟨hk, fun i hi => by
        by_cases e : i = j
        · rw [e]
        · exact (h i hi e).le⟩
  rw [repChance_of_mem (by simp [this]), this]
  simp

/-- An average over the possible representatives of a quantity that is the same for all members
with the highest report. -/
theorem sum_repChance_mul (hC : C.Nonempty) {z : ι → ℝ} {g : ι → ℝ} {c : ℝ}
    (h : ∀ k ∈ ringTop C z, g k = c) : ∑ k ∈ C, repChance C z k * g k = c := by
  refine Eq.trans ?_ (one_mul c)
  rw [← sum_repChance hC z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ ringTop C z
  · rw [h k hk]
  · rw [repChance_of_notMem hk, zero_mul, zero_mul]

/-- The bids at the auction when member `k` represents the ring `C`: the other members do not make
a serious bid, and everybody else bids `b`. A nonserious bid is taken to be `r - 1`; every bid
below `r` has the same effect (`outcome_congr_of_lt`). -/
noncomputable def ringBids (r : ℝ) (C : Finset ι) (k : ι) (b : ι → ℝ) : ι → ℝ :=
  fun j => if j ∈ C ∧ j ≠ k then r - 1 else b j

theorem ringBids_self (r : ℝ) (C : Finset ι) (k : ι) (b : ι → ℝ) : ringBids r C k b k = b k := by
  simp [ringBids]

theorem ringBids_of_notMem {j : ι} (hj : j ∉ C) (k : ι) (b : ι → ℝ) :
    ringBids r C k b j = b j := by simp [ringBids, hj]

theorem ringBids_of_ne {j k : ι} (hj : j ∈ C) (hk : j ≠ k) (b : ι → ℝ) :
    ringBids r C k b j = r - 1 := by simp [ringBids, hj, hk]

/-- A ring with one member is no ring. -/
theorem ringBids_singleton (r : ℝ) (k : ι) (b : ι → ℝ) : ringBids r {k} k b = b := by
  funext j
  by_cases h : j = k <;> simp [ringBids, h]

variable [Fintype ι]

/-- The price in a second-price auction is the highest of the other bids and the reserve price. -/
theorem max_highestRival_eq [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) :
    max r (highestRival b i) = topOr r (Finset.univ.erase i) b :=
  eq_of_forall_ge_iff fun c => by
    rw [topOr_le_iff, max_le_iff, highestRival_le_iff]
    simp

/-- The profit of a bidder who bids his value in a second-price auction. -/
theorem payoff_truthful [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) :
    (secondPrice ι r).payoff b i (b i) = max (b i - topOr r (Finset.univ.erase i) b) 0 := by
  have h := secondPrice_payoff_self r b i (b i)
  rwa [Function.update_eq_self, max_highestRival_eq] at h

/-- A bid below `r` loses, and it gives a profit of zero. -/
theorem payoff_of_lt_reserve {r : ℝ} {b : ι → ℝ} {i : ι} (h : b i < r) (v : ℝ) :
    (secondPrice ι r).payoff b i v = 0 := by
  rw [secondPrice_payoff, winProb_of_lt_reserve h, zero_mul]

/-! ### Bids that do not matter -/

/-- What happens at the auction does not depend on the size of the bids below the reserve price. -/
theorem outcome_congr_of_lt [Nontrivial ι] {b b' : ι → ℝ}
    (h : ∀ j, b j = b' j ∨ b j < r ∧ b' j < r) (i : ι) :
    winProb r b i = winProb r b' i ∧
      (secondPrice ι r).payment b i = (secondPrice ι r).payment b' i := by
  have h1 : ∀ c, r ≤ c → ∀ j, b j ≤ c ↔ b' j ≤ c := fun c hc j => by
    rcases h j with e | ⟨h1, h2⟩
    · rw [e]
    · exact ⟨fun _ => h2.le.trans hc, fun _ => h1.le.trans hc⟩
  have hw : winners r b = winners r b' := by
    ext j
    rw [mem_winners, mem_winners]
    rcases h j with e | ⟨h1', h2'⟩
    · rw [e]
      exact and_congr_right fun hr => forall_congr' (h1 _ hr)
    · exact ⟨fun hj => absurd hj.1 (not_le.2 h1'), fun hj => absurd hj.1 (not_le.2 h2')⟩
  have hp : winProb r b i = winProb r b' i := by simp [winProb, hw]
  refine ⟨hp, ?_⟩
  rw [secondPrice_payment, secondPrice_payment, hp, max_highestRival_eq, max_highestRival_eq]
  congr 1
  refine eq_of_forall_ge_iff fun c => ?_
  rw [topOr_le_iff, topOr_le_iff]
  exact and_congr_right fun hc => forall₂_congr fun j _ => h1 c hc j

/-- **p. 158** (Krishna): the nonserious bids may also be equal to the reserve price, provided that
somebody bids more. -/
theorem nonserious_at_reserve [Nontrivial ι] {b b' : ι → ℝ}
    (h : ∀ j, b j = b' j ∨ b j ≤ r ∧ b' j ≤ r) {k : ι} (hk : r < b k) (i : ι) :
    winProb r b i = winProb r b' i ∧
      (secondPrice ι r).payment b i = (secondPrice ι r).payment b' i := by
  have hk' : r < b' k := by
    rcases h k with e | e
    · rwa [← e]
    · exact absurd e.1 (not_le.2 hk)
  have h1 : ∀ c, r ≤ c → ∀ j, b j ≤ c ↔ b' j ≤ c := fun c hc j => by
    rcases h j with e | ⟨h1, h2⟩
    · rw [e]
    · exact ⟨fun _ => h2.trans hc, fun _ => h1.trans hc⟩
  have hw : winners r b = winners r b' := by
    ext j
    rw [mem_winners, mem_winners]
    rcases h j with e | ⟨h1', h2'⟩
    · rw [e]
      exact and_congr_right fun hr => forall_congr' (h1 _ hr)
    · exact ⟨fun hj => absurd (hj.2 k) (not_le.2 (h1'.trans_lt hk)),
        fun hj => absurd (hj.2 k) (not_le.2 (h2'.trans_lt hk'))⟩
  have hp : winProb r b i = winProb r b' i := by simp [winProb, hw]
  refine ⟨hp, ?_⟩
  rw [secondPrice_payment, secondPrice_payment, hp, max_highestRival_eq, max_highestRival_eq]
  congr 1
  refine eq_of_forall_ge_iff fun c => ?_
  rw [topOr_le_iff, topOr_le_iff]
  exact and_congr_right fun hc => forall₂_congr fun j _ => h1 c hc j

/-- **p. 158** (Krishna), as printed ("at or below"), needs care: if nobody bids more than `r` and
some values are below `r`, a member with a value below `r` whose nonserious bid is `r` can get the
object, at a loss. -/
theorem nonserious_at_reserve_loss [Nontrivial ι] {b : ι → ℝ} {i : ι} (hi : b i = r)
    (hb : ∀ j, b j ≤ r) {v : ℝ} (hv : v < r) : (secondPrice ι r).payoff b i v < 0 := by
  rw [secondPrice_payoff, max_highestRival_eq]
  have h1 : topOr r (Finset.univ.erase i) b = r :=
    le_antisymm (topOr_le_iff.2 ⟨le_rfl, fun j _ => hb j⟩) (le_topOr _ _ _)
  rw [h1]
  exact mul_neg_of_pos_of_neg (winProb_pos_iff.2 (mem_winners.2 ⟨hi.ge, fun j => hi ▸ hb j⟩))
    (sub_neg.2 hv)

/-- Krishna, §11.1: the second-price auction with reserve price `r` in which the ring `C` colludes
efficiently, as a direct mechanism. At the values `x` a member with the highest value in the ring
represents it and bids his value, the other members do not bid seriously, and the bidders outside
the ring bid their values. The payments are those to the seller. -/
noncomputable def collusive (C : Finset ι) (r : ℝ) : DirectMechanism ι where
  Q x i := ∑ k ∈ C, repChance C x k * winProb r (ringBids r C k x) i
  M x i := ∑ k ∈ C, repChance C x k * (secondPrice ι r).payment (ringBids r C k x) i

/-- The noncollusive second-price auction: the outcome when all bid their values. -/
theorem collusive_singleton (k : ι) (r : ℝ) :
    collusive {k} r = secondPriceDirect ι r := by
  have h : ∀ x : ι → ℝ, repChance {k} x k = 1 := fun x =>
    repChance_of_forall_lt (by simp) fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne
  simp only [collusive, Finset.sum_singleton, h, one_mul, ringBids_singleton]
  rfl

/-- The profit of bidder `i` at the values `x` in a direct mechanism for the sale of an object. -/
noncomputable def profitAt (K : DirectMechanism ι) (x : ι → ℝ) (i : ι) : ℝ :=
  K.Q x i * x i - K.M x i

theorem profitAt_collusive (C : Finset ι) (r : ℝ) (x : ι → ℝ) (i : ι) :
    profitAt (collusive C r) x i =
      ∑ k ∈ C, repChance C x k * (secondPrice ι r).payoff (ringBids r C k x) i (x i) := by
  simp only [profitAt, collusive, Format.payoff_eq, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, mul_assoc]
  rfl

/-- The profit of bidder `i` without a ring is `max {x_i - P_i, 0}` with
`P_i = max {Y₁^{N∖i}, r}`. -/
theorem profitAt_secondPriceDirect [Nontrivial ι] (r : ℝ) (x : ι → ℝ) (i : ι) :
    profitAt (secondPriceDirect ι r) x i =
      max (x i - topOr r (Finset.univ.erase i) x) 0 := by
  have h := payoff_truthful r x i
  rw [Format.payoff_eq] at h
  exact h

/-! ### Prices -/

/-- **p. 159** (Krishna): when member `k` represents the ring, his price upon winning is
`P̂_I = max {Y₁^{N∖I}, r}`: the bids of the other members have no influence. -/
theorem claim_11_b_member {k : ι} (hk : k ∈ C) (b : ι → ℝ) :
    topOr r (Finset.univ.erase k) (ringBids r C k b) = topOr r (Finset.univ \ C) b := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [topOr_le_iff, topOr_le_iff]
  refine and_congr_right fun hc => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have hjC : j ∉ C := (Finset.mem_sdiff.1 hj).2
    have := h j (Finset.mem_erase.2 ⟨fun e => hjC (e ▸ hk), Finset.mem_univ j⟩)
    rwa [ringBids_of_notMem hjC] at this
  · by_cases hjC : j ∈ C
    · rw [ringBids_of_ne hjC (Finset.ne_of_mem_erase hj)]; linarith
    · rw [ringBids_of_notMem hjC]
      exact h j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjC⟩)

/-- **p. 159** (Krishna): the price that a bidder `j` outside the ring pays upon winning is the
same with and without the ring,
`max {Y₁^I, Y₁^{N∖I∖j}, r} = max {Y₁^{N∖j}, r}`. -/
theorem claim_11_b_outsider {j k : ι} (hj : j ∉ C) {x : ι → ℝ} (hk : k ∈ ringTop C x) :
    topOr r (Finset.univ.erase j) (ringBids r C k x) = topOr r (Finset.univ.erase j) x := by
  obtain ⟨hkC, hkm⟩ := mem_ringTop.1 hk
  have hkj : k ≠ j := fun e => hj (e ▸ hkC)
  refine eq_of_forall_ge_iff fun c => ?_
  rw [topOr_le_iff, topOr_le_iff]
  refine and_congr_right fun hc => ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · by_cases hiC : i ∈ C
    · have h1 := h k (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
      rw [ringBids_self] at h1
      exact (hkm i hiC).trans h1
    · have h1 := h i hi
      rwa [ringBids_of_notMem hiC] at h1
  · by_cases hiC : i ∈ C ∧ i ≠ k
    · rw [ringBids_of_ne hiC.1 hiC.2]; linarith
    · have : ringBids r C k x i = x i := by simp only [ringBids, hiC, ↓reduceIte]
      rw [this]; exact h i hi

/-- **p. 159** (Krishna), the display itself: the highest value in the ring, the values of the other
outsiders and the reserve price have the same maximum as all the other values and the reserve
price. -/
theorem claim_11_b_display {j : ι} (hj : j ∉ C) (x : ι → ℝ) :
    max (topOr r C x) (topOr r ((Finset.univ \ C).erase j) x) =
      topOr r (Finset.univ.erase j) x := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [max_le_iff, topOr_le_iff, topOr_le_iff, topOr_le_iff]
  refine ⟨fun h => ⟨h.1.1, fun i hi => ?_⟩, fun h => ⟨⟨h.1, fun i hi => ?_⟩, h.1, fun i hi => ?_⟩⟩
  · by_cases hiC : i ∈ C
    · exact h.1.2 i hiC
    · exact h.2.2 i (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hi,
        Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiC⟩⟩)
  · exact h.2 i (Finset.mem_erase.2 ⟨fun e => hj (e ▸ hi), Finset.mem_univ i⟩)
  · exact h.2 i (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ i⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- A member with the highest value in the ring has the value `Y₁^I`. -/
theorem topOr_ring {x : ι → ℝ} {k : ι} (hk : k ∈ ringTop C x) : topOr r C x = max (x k) r := by
  obtain ⟨hkC, hkm⟩ := mem_ringTop.1 hk
  refine le_antisymm (topOr_le_iff.2 ⟨le_max_right _ _, fun i hi =>
    (hkm i hi).trans (le_max_left _ _)⟩) (max_le (le_topOr_of_mem hkC) (le_topOr _ _ _))

/-! ### Profits at given values -/

/-- **p. 159** (Krishna): the profit of a bidder outside the ring is the same with and without the
ring. This holds at every profile of values, also when there are ties. -/
theorem claim_11_c_profit [Nontrivial ι] (hC : C.Nonempty) {j : ι} (hj : j ∉ C) (r : ℝ)
    (x : ι → ℝ) :
    profitAt (collusive C r) x j = profitAt (secondPriceDirect ι r) x j := by
  rw [profitAt_collusive, profitAt_secondPriceDirect]
  refine sum_repChance_mul hC fun k hk => ?_
  have h := payoff_truthful r (ringBids r C k x) j
  rwa [ringBids_of_notMem hj, claim_11_b_outsider hj hk] at h

/-- The profit of a ring member at the auction is `max {x_i - P̂_I, 0}` if he represents the ring
and zero otherwise. -/
theorem profitAt_collusive_member [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (x : ι → ℝ) :
    profitAt (collusive C r) x i =
      repChance C x i * max (x i - topOr r (Finset.univ \ C) x) 0 := by
  rw [profitAt_collusive, Finset.sum_eq_single_of_mem i hi fun k _ hne => ?_]
  · have h := payoff_truthful r (ringBids r C i x) i
    rw [ringBids_self, claim_11_b_member hi] at h
    rw [h]
  · rw [payoff_of_lt_reserve (by rw [ringBids_of_ne hi hne.symm]; linarith), mul_zero]

/-- **p. 159** (Krishna): the profits that the ring `C` as a whole makes at the auction are
`max {Y₁^I - P̂_I, 0}`. -/
theorem claim_11_d_ring_profit [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (x : ι → ℝ) :
    ∑ i ∈ C, profitAt (collusive C r) x i =
      max (topOr r C x - topOr r (Finset.univ \ C) x) 0 := by
  rw [Finset.sum_congr rfl fun i hi => profitAt_collusive_member hi r x]
  refine sum_repChance_mul hC fun k hk => ?_
  rw [topOr_ring hk]
  rcases le_total r (x k) with h | h
  · rw [max_eq_left h]
  · have h1 := le_topOr r (Finset.univ \ C) x
    rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]

/-- **pp. 158-159** (Krishna): a ring member with the highest value of all bidders, `x_i > r`, pays
`P̂_I = max {Y₁^{N∖I}, r}` instead of `P_i = max {Y₁^{N∖i}, r}`, and `P̂_I ≤ P_i`. His profit
rises by the difference. The profits of the other members are zero in both cases. -/
theorem claim_11_d_gain [Nontrivial ι] {i : ι} (hi : i ∈ C) {x : ι → ℝ} (hr : r < x i)
    (hx : ∀ j, j ≠ i → x j < x i) :
    (collusive C r).Q x i = 1 ∧ (collusive C r).M x i = topOr r (Finset.univ \ C) x ∧
      (secondPriceDirect ι r).Q x i = 1 ∧
      (secondPriceDirect ι r).M x i = topOr r (Finset.univ.erase i) x ∧
      topOr r (Finset.univ \ C) x ≤ topOr r (Finset.univ.erase i) x := by
  have hrep : repChance C x i = 1 := repChance_of_forall_lt hi fun j _ hne => hx j hne
  have h0 : ∀ k ∈ C, k ≠ i → repChance C x k = 0 := fun k hk hne =>
    repChance_of_notMem fun h => absurd ((mem_ringTop.1 h).2 i hi) (not_le.2 (hx k hne))
  have hw : winProb r (ringBids r C i x) i = 1 := by
    refine winProb_of_forall_lt (by rw [ringBids_self]; exact hr.le) fun j hj => ?_
    rw [ringBids_self]
    by_cases hjC : j ∈ C
    · rw [ringBids_of_ne hjC hj]; linarith
    · rw [ringBids_of_notMem hjC]; exact hx j hj
  have hw' : winProb r x i = 1 := winProb_of_forall_lt hr.le hx
  refine ⟨?_, ?_, hw', ?_, topOr_mono (fun j hj => ?_) x⟩
  · change ∑ k ∈ C, _ = _
    rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep, hw,
      one_mul]
  · change ∑ k ∈ C, _ = _
    rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep,
      secondPrice_payment, hw, max_highestRival_eq, claim_11_b_member hi, one_mul, one_mul]
  · rw [secondPriceDirect_M, hw', max_highestRival_eq, one_mul]
  · exact Finset.mem_erase.2 ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩

/-- At every profile of values a ring member's profit at the auction is at least as high as without
the ring. -/
theorem claim_11_d_member_le [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (x : ι → ℝ) :
    profitAt (secondPriceDirect ι r) x i ≤ profitAt (collusive C r) x i := by
  rw [profitAt_collusive_member hi, profitAt_secondPriceDirect]
  have hsub : topOr r (Finset.univ \ C) x ≤ topOr r (Finset.univ.erase i) x :=
    topOr_mono (fun j hj => Finset.mem_erase.2
      ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) x
  by_cases h : ∀ j ∈ C, j ≠ i → x j < x i
  · rw [repChance_of_forall_lt hi h, one_mul]
    exact max_le_max (by linarith) le_rfl
  · push Not at h
    obtain ⟨j, hjC, hne, hj⟩ := h
    have h1 : x i ≤ topOr r (Finset.univ.erase i) x :=
      hj.trans (le_topOr_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩))
    rw [max_eq_right (sub_nonpos.2 h1)]
    exact mul_nonneg (repChance_nonneg _ _ _) (le_max_right _ _)

/-! ### The seller -/

/-- The seller's revenue at the values `x`. -/
noncomputable def revenueAt (K : DirectMechanism ι) (x : ι → ℝ) : ℝ := ∑ i, K.M x i

omit [DecidableEq ι] in
/-- The value of the object to the bidder who gets it is the highest of all values if this is at
least `r`, and the object is not sold otherwise. -/
theorem welfare_secondPriceDirect (r : ℝ) (x : ι → ℝ) :
    ∑ i, winProb r x i * x i = if ∃ i, r ≤ x i then orderStat 1 x else 0 := by
  split_ifs with h
  · rw [← one_mul (orderStat 1 x), ← sum_winProb h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ winners r x
    · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
    · rw [winProb_of_notMem hi, zero_mul, zero_mul]
  · push Not at h
    exact Finset.sum_eq_zero fun i _ => by rw [winProb_eq_zero_of_forall_lt h, zero_mul]

/-- The ring does not change the value of the object to the bidder who gets it. -/
theorem welfare_collusive (hC : C.Nonempty) (r : ℝ) (x : ι → ℝ) :
    ∑ i, (collusive C r).Q x i * x i = ∑ i, (secondPriceDirect ι r).Q x i * x i := by
  have h1 : ∑ i, (collusive C r).Q x i * x i =
      ∑ k ∈ C, repChance C x k * ∑ i, winProb r (ringBids r C k x) i * x i := by
    simp only [collusive, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1]
  refine sum_repChance_mul hC fun k hk => ?_
  change _ = ∑ i, winProb r x i * x i
  obtain ⟨hkC, hkm⟩ := mem_ringTop.1 hk
  have h2 : ∀ i, winProb r (ringBids r C k x) i * x i =
      winProb r (ringBids r C k x) i * ringBids r C k x i := fun i => by
    by_cases hi : i ∈ C ∧ i ≠ k
    · rw [winProb_of_lt_reserve (by rw [ringBids_of_ne hi.1 hi.2]; linarith), zero_mul, zero_mul]
    · have : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
      rw [this]
  simp only [h2]
  rw [welfare_secondPriceDirect, welfare_secondPriceDirect]
  have hle : ∀ c, r ≤ c → ((∀ i, ringBids r C k x i ≤ c) ↔ ∀ i, x i ≤ c) := fun c hc => by
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · by_cases hi : i ∈ C
      · have := h k
        rw [ringBids_self] at this
        exact (hkm i hi).trans this
      · have := h i
        rwa [ringBids_of_notMem hi] at this
    · by_cases hi : i ∈ C ∧ i ≠ k
      · rw [ringBids_of_ne hi.1 hi.2]; linarith
      · have : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
        rw [this]; exact h i
  have : Nonempty ι := ⟨k⟩
  have hiff : (∃ i, r ≤ ringBids r C k x i) ↔ ∃ i, r ≤ x i := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · by_cases h : i ∈ C ∧ i ≠ k
      · rw [ringBids_of_ne h.1 h.2] at hi; linarith
      · have : ringBids r C k x i = x i := by simp only [ringBids, h, ↓reduceIte]
        exact ⟨i, this ▸ hi⟩
    · by_cases h : i ∈ C
      · exact ⟨k, by rw [ringBids_self]; exact hi.trans (hkm i h)⟩
      · exact ⟨i, by rwa [ringBids_of_notMem h]⟩
  by_cases h : ∃ i, r ≤ x i
  · simp only [h, hiff.2 h, ↓reduceIte]
    obtain ⟨i, hi⟩ := h
    obtain ⟨i', hi'⟩ := hiff.2 ⟨i, hi⟩
    have ha := hi.trans (le_orderStat_one x i)
    have hb := hi'.trans (le_orderStat_one _ i')
    refine le_antisymm ?_ ?_
    · rw [orderStat_one_le_iff, hle _ ha]; exact le_orderStat_one x
    · rw [orderStat_one_le_iff, ← hle _ hb]; exact le_orderStat_one _
  · simp only [h, mt hiff.1 h, ↓reduceIte]

omit [DecidableEq ι] in
theorem revenueAt_eq (K : DirectMechanism ι) (x : ι → ℝ) :
    revenueAt K x = ∑ i, K.Q x i * x i - ∑ i, profitAt K x i := by
  simp only [revenueAt, profitAt, Finset.sum_sub_distrib]; ring

/-- **p. 159** (Krishna): the gains accruing to the ring as a whole are equal to the loss suffered
by the seller. This holds at every profile of values, and hence in expectation. -/
theorem claim_11_e [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (x : ι → ℝ) :
    ∑ i ∈ C, (profitAt (collusive C r) x i - profitAt (secondPriceDirect ι r) x i) =
      revenueAt (secondPriceDirect ι r) x - revenueAt (collusive C r) x := by
  have h1 : ∑ i, (profitAt (collusive C r) x i - profitAt (secondPriceDirect ι r) x i) =
      ∑ i ∈ C, (profitAt (collusive C r) x i - profitAt (secondPriceDirect ι r) x i) :=
    (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => by
      rw [claim_11_c_profit hC hi, sub_self]).symm
  rw [← h1, revenueAt_eq, revenueAt_eq, welfare_collusive hC, Finset.sum_sub_distrib]
  ring

/-! ### Larger rings -/

/-- **p. 160** (Krishna): with a larger ring `J ⊇ I` the price upon winning is not higher,
`P̂_J ≤ P̂_I`. -/
theorem claim_11_f_price {C' : Finset ι} (h : C ⊆ C') (r : ℝ) (x : ι → ℝ) :
    topOr r (Finset.univ \ C') x ≤ topOr r (Finset.univ \ C) x :=
  topOr_mono (Finset.sdiff_subset_sdiff le_rfl h) x

/-- **p. 160** (Krishna): the members of the larger ring together make at least the profits that
they make when only the smaller ring operates, and the seller's revenue is not higher. This holds at
every profile of values. -/
theorem claim_11_f_profits [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C') (r : ℝ)
    (x : ι → ℝ) :
    ∑ i ∈ C', profitAt (collusive C r) x i ≤ ∑ i ∈ C', profitAt (collusive C' r) x i ∧
      revenueAt (collusive C' r) x ≤ revenueAt (collusive C r) x := by
  have hC' : C'.Nonempty := hC.mono h
  -- the profits of the outsiders of both rings are the same
  have h0 : ∀ i, i ∉ C' → profitAt (collusive C r) x i = profitAt (collusive C' r) x i :=
    fun i hi => by rw [claim_11_c_profit hC (fun h' => hi (h h')), claim_11_c_profit hC' hi]
  have key : ∑ i ∈ C', profitAt (collusive C r) x i ≤
      ∑ i ∈ C', profitAt (collusive C' r) x i := by
    rw [claim_11_d_ring_profit hC', ← Finset.sum_sdiff h, claim_11_d_ring_profit hC,
      Finset.sum_congr rfl fun i hi => by
        rw [claim_11_c_profit hC (Finset.mem_sdiff.1 hi).2, profitAt_secondPriceDirect]]
    set P := topOr r (Finset.univ \ C') x with hP
    have hrP : r ≤ P := le_topOr _ _ _
    -- at most one of the numbers on the left is positive
    by_cases hq : ∃ i ∈ C' \ C, topOr r (Finset.univ.erase i) x < x i
    · obtain ⟨i, hi, hlt⟩ := hq
      have hi' := Finset.mem_sdiff.1 hi
      have hr : r < x i := (topOr_lt_iff.1 hlt).1
      have hall : ∀ j, j ≠ i → x j < x i := fun j hj =>
        (topOr_lt_iff.1 hlt).2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      have h2 : topOr r C x < x i := topOr_lt_iff.2 ⟨hr, fun j hj =>
        hall j fun e => hi'.2 (e ▸ hj)⟩
      have h3 : x i ≤ topOr r (Finset.univ \ C) x :=
        le_topOr_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi'.2⟩)
      have h4 : topOr r C' x = x i := by
        refine le_antisymm (topOr_le_iff.2 ⟨hr.le, fun j _ => ?_⟩) (le_topOr_of_mem hi'.1)
        by_cases e : j = i
        · rw [e]
        · exact (hall j e).le
      have h5 : P ≤ topOr r (Finset.univ.erase i) x :=
        topOr_mono (fun j hj => Finset.mem_erase.2
          ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi'.1), Finset.mem_univ j⟩) x
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hne => max_eq_right (sub_nonpos.2
        ((hall j hne).le.trans (le_topOr_of_mem (Finset.mem_erase.2
          ⟨fun e => hne e.symm, Finset.mem_univ i⟩)))),
        max_eq_right (by linarith : topOr r C x - topOr r (Finset.univ \ C) x ≤ 0), h4, add_zero]
      exact max_le_max (by linarith) le_rfl
    · push Not at hq
      rw [Finset.sum_eq_zero fun i hi => max_eq_right (sub_nonpos.2 (hq i hi)), zero_add]
      exact max_le_max (sub_le_sub (topOr_mono h x) (claim_11_f_price h r x)) le_rfl
  refine ⟨key, ?_⟩
  rw [revenueAt_eq, revenueAt_eq, welfare_collusive hC', welfare_collusive hC]
  refine sub_le_sub_left ?_ _
  rw [← Finset.sum_sdiff (Finset.subset_univ C'), ← Finset.sum_sdiff (Finset.subset_univ C'),
    Finset.sum_congr rfl fun i hi => h0 i (Finset.mem_sdiff.1 hi).2]
  exact add_le_add le_rfl key

/-! ### Dominant bids -/

/-- **p. 158** (Krishna): for a bidder outside the ring it is weakly dominant to bid his value:
whatever the others bid, no other bid gives more. -/
theorem claim_11_a_outsider [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (j : ι) (v z : ℝ) :
    (secondPrice ι r).payoff (Function.update b j z) j v ≤
      (secondPrice ι r).payoff (Function.update b j v) j v :=
  secondPrice_payoff_le_self r b j v z

/-- The profits of the ring at the bids `b` if the object is passed on to a member with the highest
value `v` in the ring. -/
noncomputable def ringPayoff (C : Finset ι) (r : ℝ) (b : ι → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ C, (secondPrice ι r).payoff b i v

/-- The ring's profits if member `k` bids `z` and the other members make no serious bid. -/
theorem ringPayoff_single [Nontrivial ι] {k : ι} (hk : k ∈ C) (r : ℝ) (b : ι → ℝ) (v z : ℝ) :
    ringPayoff C r (ringBids r C k (Function.update b k z)) v =
      winProb r (ringBids r C k (Function.update b k z)) k *
        (v - topOr r (Finset.univ \ C) b) := by
  rw [ringPayoff, Finset.sum_eq_single_of_mem k hk fun i hi hne => payoff_of_lt_reserve
    (by rw [ringBids_of_ne hi hne]; linarith) v, secondPrice_payoff, max_highestRival_eq,
    claim_11_b_member hk, topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hk]

/-- **p. 158** (Krishna): it is weakly dominant for the ring to submit a single serious bid equal to
its highest value `v = Y₁^I`. Whatever the outsiders bid, no other bids of *all* the members
together give the ring more. -/
theorem claim_11_a_ring [Nontrivial ι] {k : ι} (hk : k ∈ C) (r : ℝ) (b b' : ι → ℝ)
    (hb : ∀ j, j ∉ C → b' j = b j) (v : ℝ) :
    ringPayoff C r b' v ≤ ringPayoff C r (ringBids r C k (Function.update b k v)) v ∧
      ringPayoff C r (ringBids r C k (Function.update b k v)) v =
        max (v - topOr r (Finset.univ \ C) b) 0 := by
  set P := topOr r (Finset.univ \ C) b with hP
  have h1 : ringPayoff C r (ringBids r C k (Function.update b k v)) v = max (v - P) 0 := by
    rw [ringPayoff, Finset.sum_eq_single_of_mem k hk fun i hi hne => payoff_of_lt_reserve
      (by rw [ringBids_of_ne hi hne]; linarith) v]
    have h := payoff_truthful r (ringBids r C k (Function.update b k v)) k
    rwa [ringBids_self, Function.update_self, claim_11_b_member hk,
      topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hk] at h
  refine ⟨?_, h1⟩
  rw [h1]
  have h2 : ∀ i ∈ C, (secondPrice ι r).payoff b' i v ≤ winProb r b' i * max (v - P) 0 :=
    fun i hi => by
      rw [secondPrice_payoff, max_highestRival_eq]
      refine mul_le_mul_of_nonneg_left (le_max_of_le_left (sub_le_sub_left ?_ v))
        (winProb_nonneg r b' i)
      rw [hP, ← topOr_congr fun j hj => hb j (Finset.mem_sdiff.1 hj).2]
      exact topOr_mono (fun j hj => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) b'
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (le_max_right _ _) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun i _ _ =>
    winProb_nonneg r b' i).trans (winProb_mem_saleAlloc r b').2

/-- **p. 158** (Krishna), *weakly dominant* and not only optimal: if the ring makes another single
bid `z` and not both of `z` and `Y₁^I` are at most the reserve price, there are bids of the
outsiders at which the ring gets strictly less. This needs an outsider. -/
theorem claim_11_a_ring_strict [Nontrivial ι] {k j : ι} (hk : k ∈ C) (hj : j ∉ C) {v z : ℝ}
    (hne : z ≠ v) (hr : r < max z v) : ∃ b : ι → ℝ,
      ringPayoff C r (ringBids r C k (Function.update b k z)) v <
        ringPayoff C r (ringBids r C k (Function.update b k v)) v := by
  -- all outsiders bid `c`, strictly between the two bids
  obtain ⟨c, hrc, hc1, hc2⟩ : ∃ c, r < c ∧ min z v < c ∧ c < max z v := by
    obtain ⟨c, h1, h2⟩ := exists_between
      (max_lt hr (min_lt_max.2 hne) : max r (min z v) < max z v)
    exact ⟨c, (max_lt_iff.1 h1).1, (max_lt_iff.1 h1).2, h2⟩
  refine ⟨fun _ => c, ?_⟩
  have hP : topOr r (Finset.univ \ C) (fun _ : ι => c) = c :=
    le_antisymm (topOr_le_iff.2 ⟨hrc.le, fun _ _ => le_rfl⟩)
      (le_topOr_of_mem (x := fun _ => c) (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩))
  rw [(claim_11_a_ring hk r (fun _ => c) (fun _ => c) (fun _ _ => rfl) v).2, ringPayoff_single hk,
    hP]
  have hbj : ringBids r C k (Function.update (fun _ => c) k z) j = c := by
    rw [ringBids_of_notMem hj, Function.update_of_ne fun e : j = k => hj (e ▸ hk)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le] at hc1
    rw [max_eq_right h.le] at hc2
    rw [winProb_of_lt (j := j) (by rw [hbj, ringBids_self, Function.update_self]; exact hc1),
      zero_mul]
    exact lt_max_of_lt_left (sub_pos.2 hc2)
  · rw [min_eq_right h.le] at hc1
    rw [max_eq_left h.le] at hc2
    rw [winProb_of_forall_lt (by rw [ringBids_self, Function.update_self]; linarith)
      fun i hi => ?_, one_mul, max_eq_right (by linarith)]
    · linarith
    · rw [ringBids_self, Function.update_self]
      by_cases hiC : i ∈ C
      · rw [ringBids_of_ne hiC hi]; linarith
      · rw [ringBids_of_notMem hiC, Function.update_of_ne hi]; exact hc2

/-! ### The agreement is self-enforcing -/

/-- **p. 161** (Krishna): in a second-price auction the agreement is self-enforcing. A member `i`
who does not represent the ring cannot gain by bidding any amount `z`: his price upon winning would
be at least the representative's bid `x_k ≥ x_i`. Whatever the outsiders bid, his profit is at most
zero, which is what the agreement gives him. -/
theorem claim_11_i_second_price [Nontrivial ι] {i k : ι} (hik : i ≠ k) (C : Finset ι) (r : ℝ)
    (b : ι → ℝ) {v : ℝ} (hv : v ≤ b k) (z : ℝ) :
    (secondPrice ι r).payoff (Function.update (ringBids r C k b) i z) i v ≤ 0 ∧
      v ≤ topOr r (Finset.univ.erase i) (Function.update (ringBids r C k b) i z) := by
  have h1 : v ≤ topOr r (Finset.univ.erase i) (Function.update (ringBids r C k b) i z) := by
    rw [topOr_update_of_notMem (by simp)]
    refine hv.trans ?_
    rw [← ringBids_self r C k b]
    exact le_topOr_of_mem (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)
  refine ⟨?_, h1⟩
  rw [secondPrice_payoff, max_highestRival_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) (sub_nonpos.2 h1)

/-- **p. 161** (Krishna): if his value is strictly below that of the representative and he wins, his
price exceeds his value, and he makes a loss. -/
theorem claim_11_i_price_exceeds [Nontrivial ι] {i k : ι} (hik : i ≠ k)
    {b : ι → ℝ} {v : ℝ} (hv : v < b k) {z : ℝ}
    (hw : 0 < winProb r (Function.update (ringBids r C k b) i z) i) :
    v < topOr r (Finset.univ.erase i) (Function.update (ringBids r C k b) i z) ∧
      (secondPrice ι r).payoff (Function.update (ringBids r C k b) i z) i v < 0 := by
  have h1 := lt_of_lt_of_le hv (claim_11_i_second_price hik C r b le_rfl z).2
  refine ⟨h1, ?_⟩
  rw [secondPrice_payoff, max_highestRival_eq]
  exact mul_neg_of_pos_of_neg hw (sub_neg.2 h1)

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The expected gains and losses from collusion

Krishna, *Auction Theory*, §11.1 (pp. 159-160). The values are independent, with a density
`f_i` on `[0, ω_i]` that may differ among the bidders; the reserve price is `r ≥ 0`.

* `ringGain`: the difference (11.1) of the expected payments `m_i(x_i)` without the ring and
  `m̂_i(x_i)` with the ring. `equation_11_1`: it is the expected fall in the price upon winning.
* `claim_11_j`: `m̂_i(x_i) < m_i(x_i)` for `x_i > r`. This needs another member with values above
  `r`.
* `claim_11_k`: the ring does not affect the outsiders.
* `spoils`: the total expected gains `t_I`; `claim_11_l`: they equal the seller's loss.
* `claim_11_m_*`: a larger ring gains more.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### Ties have probability zero -/

omit [DecidableEq ι] in
/-- Almost surely no other bidder has the value `z`. -/
theorem ae_ne_value (D : ι → ValueDist) (z : ℝ) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ j, y j ≠ z := by
  refine ae_all_iff.2 fun j => (Env.ofDists D).ae_prior (i := j) (p := fun t => t ≠ z) ?_
  have := (D j).noAtoms_law
  exact Measure.ae_ne (D j).law z

omit [DecidableEq ι] in
/-- Almost surely all values are positive and possible. -/
theorem ae_open_values (D : ι → ValueDist) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ j, y j ∈ openSupport (D j).ω :=
  ae_all_iff.2 fun j => (Env.ofDists D).ae_prior (i := j) (p := fun t => t ∈ openSupport (D j).ω)
    (D j).ae_mem_openSupport

omit [DecidableEq ι] in
/-- Almost surely no two values are equal. -/
theorem ae_no_ties (D : ι → ValueDist) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ i j, i ≠ j → y i ≠ y j := by
  classical
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have h2 : ∀ i, NullSingletonClass (D i).law := fun i => (D i).noAtoms_law
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun y hne => absurd h hne
  · exact (ae_ne_of_ne (fun i => (D i).law) h).mono fun y hy _ => hy

/-- A bidder with less than the reserve price, or with less than another bidder, does not get the
object and pays nothing, with or without the ring. -/
theorem collusive_of_beaten [Nontrivial ι] {x : ι → ℝ} {i : ι}
    (h : x i < r ∨ ∃ j, x i < x j) :
    (collusive C r).Q x i = 0 ∧ (collusive C r).M x i = 0 := by
  have key : ∀ k ∈ C, repChance C x k * winProb r (ringBids r C k x) i = 0 := fun k hk => by
    by_cases ht : k ∈ ringTop C x
    · obtain ⟨-, hkm⟩ := mem_ringTop.1 ht
      refine mul_eq_zero_of_right _ ?_
      by_cases hi : i ∈ C ∧ i ≠ k
      · exact winProb_of_lt_reserve (by rw [ringBids_of_ne hi.1 hi.2]; linarith)
      · have hxi : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
        rcases h with h | ⟨j, hj⟩
        · exact winProb_of_lt_reserve (by rwa [hxi])
        · by_cases hjC : j ∈ C
          · exact winProb_of_lt (j := k) (by
              rw [hxi, ringBids_self]; exact hj.trans_le (hkm j hjC))
          · exact winProb_of_lt (j := j) (by rwa [hxi, ringBids_of_notMem hjC])
    · rw [repChance_of_notMem ht, zero_mul]
  refine ⟨Finset.sum_eq_zero key, Finset.sum_eq_zero fun k hk => ?_⟩
  rw [secondPrice_payment, ← mul_assoc, key k hk, zero_mul]

/-- **p. 159** (Krishna): an outsider who has a higher value than all others gets the object and
pays `max {Y₁^{N∖j}, r}`, with and without the ring. -/
theorem collusive_outsider_wins [Nontrivial ι] (hC : C.Nonempty) {x : ι → ℝ} {j : ι} (hj : j ∉ C)
    (hr : r ≤ x j) (hx : ∀ i, i ≠ j → x i < x j) :
    (collusive C r).Q x j = 1 ∧
      (collusive C r).M x j = topOr r (Finset.univ.erase j) x := by
  have hw : ∀ k ∈ ringTop C x, winProb r (ringBids r C k x) j = 1 := fun k hk => by
    refine winProb_of_forall_lt (by rwa [ringBids_of_notMem hj]) fun i hi => ?_
    rw [ringBids_of_notMem hj]
    by_cases h : i ∈ C ∧ i ≠ k
    · rw [ringBids_of_ne h.1 h.2]; linarith
    · have : ringBids r C k x i = x i := by simp only [ringBids, h, ↓reduceIte]
      rw [this]; exact hx i hi
  refine ⟨sum_repChance_mul hC hw, sum_repChance_mul hC fun k hk => ?_⟩
  rw [secondPrice_payment, hw k hk, one_mul, max_highestRival_eq, claim_11_b_outsider hj hk]

/-- **p. 161** (Krishna): neglecting ties, the probability that bidder `i` gets the object is the
same with and without the ring. An outsider's payment is also the same. A member who wins pays
`P̂_I` instead of `P_i`. -/
theorem collusive_of_no_tie [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) {x : ι → ℝ} {i : ι}
    (hx : ∀ j, j ≠ i → x j ≠ x i) :
    (collusive C r).Q x i = (secondPriceDirect ι r).Q x i ∧
      (i ∉ C → (collusive C r).M x i = (secondPriceDirect ι r).M x i) ∧
      (i ∈ C → (collusive C r).M x i =
        if topOr r (Finset.univ.erase i) x ≤ x i then topOr r (Finset.univ \ C) x else 0) := by
  have h0 : secondPriceDirect ι r = collusive {i} r := (collusive_singleton i r).symm
  by_cases h : x i < r ∨ ∃ j, x i < x j
  · have h1 := collusive_of_beaten (C := C) h
    have h2 := collusive_of_beaten (C := {i}) h
    rw [h0, h1.1, h1.2, h2.1, h2.2]
    refine ⟨rfl, fun _ => rfl, fun _ => ?_⟩
    have h3 : ¬ topOr r (Finset.univ.erase i) x ≤ x i := by
      rw [topOr_le_iff]
      rintro ⟨h3, h4⟩
      rcases h with h | ⟨j, hj⟩
      · exact absurd h3 (not_le.2 h)
      · exact absurd (h4 j (Finset.mem_erase.2 ⟨fun e => by simp [e] at hj, Finset.mem_univ j⟩))
          (not_le.2 hj)
    simp only [h3, ↓reduceIte]
  · push Not at h
    have hlt : ∀ j, j ≠ i → x j < x i := fun j hj => lt_of_le_of_ne (h.2 j) (hx j hj)
    have h3 : topOr r (Finset.univ.erase i) x ≤ x i :=
      topOr_le_iff.2 ⟨h.1, fun j _ => h.2 j⟩
    have hw : winProb r x i = 1 := winProb_of_forall_lt h.1 hlt
    have hQ : (secondPriceDirect ι r).Q x i = 1 := hw
    have hM : (secondPriceDirect ι r).M x i = topOr r (Finset.univ.erase i) x := by
      rw [secondPriceDirect_M, hw, one_mul, max_highestRival_eq]
    simp only [h3, ↓reduceIte, hQ, hM]
    by_cases hi : i ∈ C
    · refine ⟨?_, fun h' => absurd hi h', fun _ => ?_⟩
      all_goals
        have hrep : repChance C x i = 1 := repChance_of_forall_lt hi fun j _ hne => hlt j hne
        have h0 : ∀ k ∈ C, k ≠ i → repChance C x k = 0 := fun k hk hne =>
          repChance_of_notMem fun h => absurd ((mem_ringTop.1 h).2 i hi) (not_le.2 (hlt k hne))
        have hw' : winProb r (ringBids r C i x) i = 1 := by
          refine winProb_of_forall_lt (by rw [ringBids_self]; exact h.1) fun j hj => ?_
          rw [ringBids_self]
          by_cases hjC : j ∈ C
          · rw [ringBids_of_ne hjC hj]; linarith [h.1]
          · rw [ringBids_of_notMem hjC]; exact hlt j hj
      · change ∑ k ∈ C, _ = _
        rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep,
          hw', one_mul]
      · change ∑ k ∈ C, _ = _
        rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep,
          secondPrice_payment, hw', max_highestRival_eq, claim_11_b_member hi, one_mul, one_mul]
    · have h4 := collusive_outsider_wins hC hi h.1 hlt
      exact ⟨h4.1, fun _ => h4.2, fun h' => absurd h' hi⟩

/-! ### Measurability and expectations -/

omit [Fintype ι] in
theorem measurable_repChance (C : Finset ι) (k : ι) :
    Measurable fun x : ι → ℝ => repChance C x k := by
  have hs : ∀ j : ι, MeasurableSet {x : ι → ℝ | j ∈ ringTop C x} := fun j => by
    have : {x : ι → ℝ | j ∈ ringTop C x} =
        {x | j ∈ C} ∩ ⋂ i ∈ C, {x : ι → ℝ | x i ≤ x j} := by
      ext x; simp [mem_ringTop]
    rw [this]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  have hc : Measurable fun x : ι → ℝ => ((ringTop C x).card : ℝ) := by
    have : (fun x : ι → ℝ => ((ringTop C x).card : ℝ)) =
        fun x => ∑ j ∈ C, if j ∈ ringTop C x then (1 : ℝ) else 0 := by
      funext x
      have : C ∩ ringTop C x = ringTop C x := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
      rw [Finset.sum_ite_mem, this]
      simp
    rw [this]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (hs j) measurable_const measurable_const
  exact Measurable.ite (hs k) hc.inv measurable_const

omit [Fintype ι] in
theorem measurable_ringBids (r : ℝ) (C : Finset ι) (k : ι) :
    Measurable fun x : ι → ℝ => ringBids r C k x := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ∈ C ∧ j ≠ k
  · have : (fun x : ι → ℝ => ringBids r C k x j) = fun _ => r - 1 :=
      funext fun x => ringBids_of_ne h.1 h.2 x
    rw [this]; exact measurable_const
  · simp only [ringBids, h, ↓reduceIte]; exact measurable_pi_apply j

theorem measurable_collusive (C : Finset ι) (r : ℝ) (i : ι) :
    (Measurable fun x => (collusive C r).Q x i) ∧ Measurable fun x => (collusive C r).M x i :=
  ⟨Finset.measurable_sum _ fun k _ => (measurable_repChance C k).mul
      ((measurable_winProb r i).comp (measurable_ringBids r C k)),
    Finset.measurable_sum _ fun k _ => (measurable_repChance C k).mul
      (((secondPrice_isMeasurable r).payment i).comp (measurable_ringBids r C k))⟩

/-- Probabilities and payments with a ring: nobody pays more than his value. -/
theorem collusive_bounds (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    0 ≤ (collusive C r).Q x i ∧ (collusive C r).Q x i ≤ 1 ∧ 0 ≤ (collusive C r).M x i ∧
      (collusive C r).M x i ≤ (collusive C r).Q x i * x i := by
  have h1 : ∀ k, 0 ≤ (secondPrice ι r).payment (ringBids r C k x) i ∧
      (secondPrice ι r).payment (ringBids r C k x) i ≤
        winProb r (ringBids r C k x) i * x i := fun k => by
    have h := secondPriceDirect_M_mem hr (ringBids r C k x) i
    refine ⟨h.1, h.2.trans ?_⟩
    by_cases hi : i ∈ C ∧ i ≠ k
    · rw [winProb_of_lt_reserve (by rw [ringBids_of_ne hi.1 hi.2]; linarith), zero_mul, zero_mul]
    · have : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
      rw [this]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (repChance_nonneg _ _ _) (winProb_nonneg _ _ _),
    ?_, Finset.sum_nonneg fun k _ => mul_nonneg (repChance_nonneg _ _ _) (h1 k).1, ?_⟩
  · rw [← sum_repChance hC x]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_right (repChance_nonneg _ _ _) (winProb_le_one _ _ _)
  · change _ ≤ (∑ k ∈ C, _) * _
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 k).2 (repChance_nonneg _ _ _)

theorem abs_collusive_M_le (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    |(collusive C r).M x i| ≤ |x i| := by
  obtain ⟨h1, h2, h3, h4⟩ := collusive_bounds hC hr x i
  rw [abs_of_nonneg h3]
  refine h4.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_left (abs_nonneg _) h2

theorem collusive_isRegular (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist) :
    (collusive C r).IsRegular (Env.ofDists D) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine ⟨fun i z _ => Integrable.of_bound (C := 1)
      ((measurable_collusive C r i).1.comp measurable_update_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_), fun i z _ => Integrable.of_bound (C := |z|)
      ((measurable_collusive C r i).2.comp measurable_update_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)⟩
  · have h := collusive_bounds hC hr (Function.update y i z) i
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.1
  · have h := abs_collusive_M_le hC hr (Function.update y i z) i
    rwa [Function.update_self] at h

theorem collusive_M_integrable (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable (fun x => (collusive C r).M x i) (Env.ofDists D).prior :=
  Integrable.mono' (Env.integrable_eval (E := Env.ofDists D) hD i).abs
    (measurable_collusive C r i).2.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => abs_collusive_M_le hC hr x i)

/-- **p. 161** (Krishna): the expected probability of winning is the same with and without the
ring. -/
theorem q_collusive [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) (i : ι) (z : ℝ) :
    (collusive C r).q (Env.ofDists D) i z =
      (secondPriceDirect ι r).q (Env.ofDists D) i z := by
  refine integral_congr_ae ((ae_ne_value D z).mono fun y hy => ?_)
  exact (collusive_of_no_tie hC r fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]; exact hy j).1

/-! ### The gains of a ring member -/

/-- **(11.1)** (Krishna, p. 159): `t_i(x_i) = m_i(x_i) - m̂_i(x_i)`, the fall in the expected
payment to the seller of bidder `i` with value `x_i` when the ring `C` operates. -/
noncomputable def ringGain (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (i : ι) (x : ℝ) : ℝ :=
  (secondPriceDirect ι r).m (Env.ofDists D) i x - (collusive C r).m (Env.ofDists D) i x

/-- The expected payment of a ring member with value `z`: he pays `P̂_I` if `z ≥ P_i`. -/
theorem m_collusive_member [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (D : ι → ValueDist)
    (z : ℝ) : (collusive C r).m (Env.ofDists D) i z =
      ∫ y, (if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0)
        ∂(Env.ofDists D).prior := by
  refine integral_congr_ae ((ae_ne_value D z).mono fun y hy => ?_)
  have h := (collusive_of_no_tie (C := C) (i := i) ⟨i, hi⟩ r (x := Function.update y i z)
    fun j hj => by rw [Function.update_self, Function.update_of_ne hj]; exact hy j).2.2 hi
  rwa [Function.update_self, topOr_update_of_notMem (by simp),
    topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hi] at h

/-- The integrand of `m_collusive_member` is integrable. -/
theorem integrable_memberPayment {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    Integrable (fun y : ι → ℝ => if topOr r (Finset.univ.erase i) y ≤ z then
      topOr r (Finset.univ \ C) y else 0) (Env.ofDists D).prior := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine Integrable.of_bound (C := |z|) (Measurable.ite (measurableSet_le
    (measurable_topOr _ _) measurable_const) (measurable_topOr _ _)
    measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  split_ifs with h
  · have h1 : topOr r (Finset.univ \ C) y ≤ topOr r (Finset.univ.erase i) y :=
      topOr_mono (fun j hj => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) y
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.trans (le_topOr _ _ _))]
    exact (h1.trans h).trans (le_abs_self z)
  · simp

/-- **(11.1)** (Krishna, p. 159): the gain `t_i(z)` is the expected fall `P_i - P̂_I` in the price
in the event `P_i ≤ z` that the member gets the object. -/
theorem equation_11_1 [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist)
    (z : ℝ) : ringGain D C r i z =
      ∫ y, (if topOr r (Finset.univ.erase i) y ≤ z then
        topOr r (Finset.univ.erase i) y - topOr r (Finset.univ \ C) y else 0)
          ∂(Env.ofDists D).prior := by
  have h0 : Finset.univ \ {i} = Finset.univ.erase i := by ext j; simp
  rw [ringGain, ← collusive_singleton i r, m_collusive_member (Finset.mem_singleton_self i),
    m_collusive_member hi, ← integral_sub (integrable_memberPayment (by simp) hr D z)
    (integrable_memberPayment hi hr D z), h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (if _ then _ else _) - (if _ then _ else _) = if _ then _ else _
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- An event that puts every value in a set of positive probability has positive probability. -/
theorem prior_box_ne_zero (D : ι → ValueDist) {s : ι → Set ℝ} (h : ∀ k, (D k).law (s k) ≠ 0) :
    (Env.ofDists D).prior (Set.univ.pi s) ≠ 0 := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  change Measure.pi (fun i => (D i).law) (Set.univ.pi s) ≠ 0
  rw [Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.2 fun k _ => h k

omit [Fintype ι] [DecidableEq ι] in
theorem law_Iio_ne_zero (D : ValueDist) {m : ℝ} (hm : 0 < m) : D.law (Set.Iio m) ≠ 0 := by
  have := D.isProbabilityMeasure_law
  intro h
  have h1 := D.law_real_Iio m
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  exact (D.F_pos hm).ne h1

omit [Fintype ι] [DecidableEq ι] in
theorem law_Ioc_ne_zero (D : ValueDist) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : (b : EReal) < D.ω) : D.law (Set.Ioc a b) ≠ 0 := by
  intro h
  have h1 := D.law_real_Ioc hab.le
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  have := D.F_strictMonoOn_of_lt ha (mem_openSupport.2 ⟨ha.trans_lt hab, hb⟩) hab
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Strict monotonicity of the integral. -/
theorem integral_lt_of_measure_ne_zero {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (h : μ {x | f x < g x} ≠ 0) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he => h ?_
  have h1 := (integral_eq_iff_of_ae_le hf hg hle).1 he
  exact measure_mono_null (fun x hx => ne_of_lt hx) h1

/-- **p. 160** (Krishna): a larger ring lowers the expected payment of each member of the original
ring, and strictly so for a value above the reserve price if a bidder whose value can exceed `r`
joins. -/
theorem claim_11_m_member [Nontrivial ι] {C' : Finset ι} (h : C ⊆ C') {i : ι} (hi : i ∈ C)
    (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive C' r).m (Env.ofDists D) i z ≤ (collusive C r).m (Env.ofDists D) i z ∧
      ((∃ j ∈ C' \ C, (r : EReal) < (D j).ω) → r < z →
        (collusive C' r).m (Env.ofDists D) i z < (collusive C r).m (Env.ofDists D) i z) := by
  have hle : ∀ y : ι → ℝ, (if topOr r (Finset.univ.erase i) y ≤ z then
        topOr r (Finset.univ \ C') y else 0) ≤
      if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0 :=
    fun y => by
      split_ifs
      · exact claim_11_f_price h r y
      · exact le_rfl
  have hI := integrable_memberPayment hi hr D z
  have hI' := integrable_memberPayment (h hi) hr D z
  rw [m_collusive_member hi, m_collusive_member (h hi)]
  refine ⟨integral_mono hI' hI hle, ?_⟩
  rintro ⟨j, hj, hjω⟩ hz
  obtain ⟨hj', hjC⟩ := Finset.mem_sdiff.1 hj
  have hji : j ≠ i := fun e => hjC (e ▸ hi)
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, r < c ∧ (c : EReal) < (D j).ω := exists_real_between hjω
  -- the event that `j` is second, above everybody else and above `r`
  obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hz hc1)
  obtain ⟨w, hw1, hw2⟩ := exists_between hm2
  have hm0 : 0 < m := hr.trans_lt hm1
  let s : ι → Set ℝ := fun k => if k = i then Set.univ else if k = j then Set.Ioc m w else Set.Iio m
  have hs : (Env.ofDists D).prior (Set.univ.pi s) ≠ 0 := prior_box_ne_zero D fun k => by
    have := (D i).isProbabilityMeasure_law
    by_cases hk : k = i
    · simp only [s, hk, ↓reduceIte, measure_univ]
      exact one_ne_zero
    · by_cases hkj : k = j
      · subst hkj
        simp only [s, hk, ↓reduceIte]
        exact law_Ioc_ne_zero _ hm0.le hw1
          (lt_trans (EReal.coe_lt_coe_iff.2 (hw2.trans_le (min_le_right _ _))) hc2)
      · simp only [s, hk, hkj, ↓reduceIte]
        exact law_Iio_ne_zero _ hm0
  refine integral_lt_of_measure_ne_zero hI' hI
    (Filter.Eventually.of_forall hle) fun h0 => hs (measure_mono_null (fun y hy => ?_) h0)
  have hyj : y j ∈ Set.Ioc m w := by
    have := hy j (Set.mem_univ j); simpa [s, hji] using this
  have hyk : ∀ k, k ≠ i → k ≠ j → y k < m := fun k h1 h2 => by
    have := hy k (Set.mem_univ k); simpa [s, h1, h2] using this
  have hwz : w ≤ z := (hw2.trans_le (min_le_left _ _)).le
  have h1 : topOr r (Finset.univ.erase i) y ≤ z := topOr_le_iff.2 ⟨hz.le, fun k hk => by
    by_cases e : k = j
    · rw [e]; exact hyj.2.trans hwz
    · exact ((hyk k (Finset.ne_of_mem_erase hk) e).le.trans hw1.le).trans hwz⟩
  change (if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C') y else 0) <
    if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0
  simp only [h1, ↓reduceIte]
  refine lt_of_le_of_lt (topOr_le_iff.2 ⟨hm1.le, fun k hk => ?_⟩)
    (hyj.1.trans_le (le_topOr_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjC⟩)))
  have hk' := (Finset.mem_sdiff.1 hk).2
  exact (hyk k (fun e => hk' (e ▸ h hi)) fun e => hk' (e ▸ hj')).le

/-- **p. 159** (Krishna): for all ring members `m̂_i(x_i) ≤ m_i(x_i)`, and `m̂_i(x_i) < m_i(x_i)`
for all `x_i > r`. The strict inequality needs a second member, whose value exceeds `r` with
positive probability; with a common interval of values this is the case for every `r < ω`. -/
theorem claim_11_j [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive C r).m (Env.ofDists D) i z ≤ (secondPriceDirect ι r).m (Env.ofDists D) i z ∧
      ((∃ j ∈ C, j ≠ i ∧ (r : EReal) < (D j).ω) → r < z →
        (collusive C r).m (Env.ofDists D) i z < (secondPriceDirect ι r).m (Env.ofDists D) i z) := by
  have h := claim_11_m_member (C := {i}) (C' := C) (Finset.singleton_subset_iff.2 hi)
    (Finset.mem_singleton_self i) hr D z
  rw [collusive_singleton] at h
  refine ⟨h.1, fun ⟨j, hj, hne, hω⟩ => h.2 ⟨j, Finset.mem_sdiff.2 ⟨hj, by simpa using hne⟩, hω⟩⟩

/-- The gain (11.1) is nonnegative; it is zero for `x_i ≤ r` and positive for `x_i > r`. In
particular it depends on the value. -/
theorem ringGain_sign [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist)
    (z : ℝ) : 0 ≤ ringGain D C r i z ∧ (z ≤ r → ringGain D C r i z = 0) ∧
      ((∃ j ∈ C, j ≠ i ∧ (r : EReal) < (D j).ω) → r < z → 0 < ringGain D C r i z) := by
  have h := claim_11_j hi hr D z
  refine ⟨sub_nonneg.2 h.1, fun hz => ?_, fun h1 h2 => sub_pos.2 (h.2 h1 h2)⟩
  rw [equation_11_1 hi hr]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  change (if _ then _ else _) = (0 : ℝ)
  split_ifs with h1
  · have h2 := le_topOr r (Finset.univ \ C) y
    have h3 : topOr r (Finset.univ \ C) y ≤ topOr r (Finset.univ.erase i) y :=
      topOr_mono (fun j hj => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) y
    linarith
  · rfl

/-! ### The outsiders -/

/-- **p. 159** (Krishna): for a bidder `j` outside the ring and for every value, neither the
probability of winning nor the expected payment is affected, `m̂_j(x_j) = m_j(x_j)`, and so his
expected profit from any report is unaffected too. -/
theorem claim_11_k [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) {j : ι}
    (hj : j ∉ C) (z : ℝ) :
    (collusive C r).q (Env.ofDists D) j z = (secondPriceDirect ι r).q (Env.ofDists D) j z ∧
      (collusive C r).m (Env.ofDists D) j z = (secondPriceDirect ι r).m (Env.ofDists D) j z ∧
      ∀ x, (collusive C r).interimPayoff (Env.ofDists D) j x z =
        (secondPriceDirect ι r).interimPayoff (Env.ofDists D) j x z := by
  have key := (ae_ne_value D z).mono fun y hy => collusive_of_no_tie (C := C) (i := j) hC r
    (x := Function.update y j z) fun i hi => by
      rw [Function.update_self, Function.update_of_ne hi]; exact hy i
  refine ⟨q_collusive hC r D j z, integral_congr_ae (key.mono fun y hy => hy.2.1 hj),
    fun x => integral_congr_ae (key.mono fun y hy => ?_)⟩
  change _ * x - _ = _ * x - _
  rw [hy.1, hy.2.1 hj]

/-! ### The spoils of collusion and the seller's loss -/

/-- **p. 159** (Krishna): the total ex ante expected profits of the ring,
`t_I = ∑_{i ∈ I} E[t_i(X_i)]`. -/
noncomputable def spoils (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : ℝ :=
  ∑ i ∈ C, ∫ x, ringGain D C r i x ∂(D i).law

theorem integrable_m_collusive (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable ((collusive C r).m (Env.ofDists D) i) (D i).law :=
  ((Env.ofDists D).integral_update i (collusive_M_integrable hC hr hD i)).1

theorem integrable_ringGain (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable (ringGain D C r i) (D i).law := by
  have h := integrable_m_collusive (C := {i}) (by simp) hr hD i
  rw [collusive_singleton] at h
  exact h.sub (integrable_m_collusive hC hr hD i)

/-- **p. 159** (Krishna): the expected gains accruing to the ring as a whole are equal to the
expected loss of the seller. -/
theorem claim_11_l [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r = (secondPriceDirect ι r).revenue (Env.ofDists D) -
      (collusive C r).revenue (Env.ofDists D) := by
  have h1 : spoils D C r = ∑ i, ∫ x, ringGain D C r i x ∂(D i).law := by
    refine Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    change _ - _ = (0 : ℝ)
    rw [(claim_11_k hC r D hi x).2.1, sub_self]
  rw [h1, DirectMechanism.revenue, DirectMechanism.revenue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := integrable_m_collusive (C := {i}) (by simp) hr hD i
  rw [collusive_singleton] at h
  exact integral_sub h (integrable_m_collusive hC hr hD i)

/-- **p. 160** (Krishna): the bidder `j` who joins the ring also pays less in expectation than
otherwise, and strictly less if his value is above `r` and some old member's value can exceed
`r`. -/
theorem claim_11_m_joiner [Nontrivial ι] (hC : C.Nonempty) {j : ι} (hj : j ∉ C)
    (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive (insert j C) r).m (Env.ofDists D) j z ≤ (collusive C r).m (Env.ofDists D) j z ∧
      ((∃ i ∈ C, (r : EReal) < (D i).ω) → r < z →
        (collusive (insert j C) r).m (Env.ofDists D) j z <
          (collusive C r).m (Env.ofDists D) j z) := by
  rw [(claim_11_k hC r D hj z).2.1]
  have h := claim_11_j (Finset.mem_insert_self j C) hr D z
  exact ⟨h.1, fun ⟨i, hi, hω⟩ => h.2 ⟨i, Finset.mem_insert_of_mem hi, fun e => hj (e ▸ hi), hω⟩⟩

/-- **p. 160** (Krishna): the expected profits of the ring increase with its membership, solely at
the expense of the seller, whose expected revenue falls by the same amount. The increase is strict
if the reserve price is below the highest possible value of some old and of some new member. -/
theorem claim_11_m_spoils [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    (hr : 0 ≤ r) {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r ≤ spoils D C' r ∧
      spoils D C' r - spoils D C r = (collusive C r).revenue (Env.ofDists D) -
        (collusive C' r).revenue (Env.ofDists D) ∧
      ((∃ i ∈ C, (r : EReal) < (D i).ω) → (∃ j ∈ C' \ C, (r : EReal) < (D j).ω) →
        spoils D C r < spoils D C' r) := by
  have hC' := hC.mono h
  have hle : ∀ i ∈ C, ∀ x, ringGain D C r i x ≤ ringGain D C' r i x := fun i hi x =>
    sub_le_sub_left (claim_11_m_member h hi hr D x).1 _
  have h0 : ∀ i ∈ C, ∫ x, ringGain D C r i x ∂(D i).law ≤ ∫ x, ringGain D C' r i x ∂(D i).law :=
    fun i hi => integral_mono (integrable_ringGain hC hr hD i) (integrable_ringGain hC' hr hD i)
      (hle i hi)
  have h1 : ∑ i ∈ C, ∫ x, ringGain D C' r i x ∂(D i).law ≤ spoils D C' r :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ =>
      integral_nonneg fun x => (ringGain_sign hi hr D x).1
  refine ⟨(Finset.sum_le_sum h0).trans h1, ?_, ?_⟩
  · rw [claim_11_l hC hr hD, claim_11_l hC' hr hD]; ring
  · rintro ⟨i, hi, hiω⟩ hj
    refine lt_of_lt_of_le (Finset.sum_lt_sum h0 ⟨i, hi, ?_⟩) h1
    refine integral_lt_of_measure_ne_zero
      (integrable_ringGain hC hr hD i) (integrable_ringGain hC' hr hD i)
      (Filter.Eventually.of_forall (hle i hi)) fun h2 => ?_
    obtain ⟨c, hc1, hc2⟩ := exists_real_between hiω
    refine law_Ioc_ne_zero (D i) hr hc1 hc2 (measure_mono_null (fun x hx => ?_) h2)
    exact sub_lt_sub_left ((claim_11_m_member h hi hr D x).2 hj hx.1) _

/-- **p. 160** (Krishna): the most effective ring is the one that includes all bidders. -/
theorem claim_11_m_all [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r ≤ spoils D Finset.univ r :=
  (claim_11_m_spoils hC (Finset.subset_univ C) hr hD).1

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient collusion: Proposition 11.1

Krishna, *Auction Theory*, §11.1.1 (pp. 160-161).

A ring that collects an internal payment `τ_i(x)` from its members and colludes efficiently is the
mechanism `withInternal C r τ`: the object goes to whom it goes in `collusive C r`, and member `i`
pays the seller and the ring's centre.

* `proposition_11_1`: if this mechanism is incentive compatible, then each member's expected *total*
  payment is lower than without the ring by a constant `t_i` that does not depend on his value;
  `t_j = 0` for the outsiders. `t_i ≥ 0` is equivalent to participation.
* `proposition_11_1_printed_false`: with the payments `m̂_i` of (11.1), those made to the seller,
  the difference (11.2) is *not* constant. With two bidders whose values are uniform on `[0, 1]`, no
  reserve price and both in the ring it is `x² / 2`.

The revenue equivalence principle compares incentive compatible mechanisms. If the members make no
internal payments, the ring's mechanism is not incentive compatible (`collusive_not_isIC`): with the
representative chosen by reports, everyone would exaggerate.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-- Krishna, p. 160: efficient collusion with an internal mechanism. The members' values are
reported to the centre, the member with the highest value represents the ring, and member `i` makes
the payment `τ x i` to the centre (it may be negative) in addition to what he pays the seller. -/
noncomputable def withInternal (C : Finset ι) (r : ℝ) (τ : (ι → ℝ) → ι → ℝ) :
    DirectMechanism ι where
  Q := (collusive C r).Q
  M x i := (collusive C r).M x i + τ x i

/-- **p. 161** (Krishna): the allocation rule `Q^r` is the same with and without the ring,
neglecting ties: bidder `i` gets the object iff `X_i > max {Y₁^{N∖i}, r}`. -/
theorem claim_11_same_allocation [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) :
    ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ≠ r →
      (collusive C r).Q x i = (secondPriceDirect ι r).Q x i ∧
      (secondPriceDirect ι r).Q x i =
        if topOr r (Finset.univ.erase i) x < x i then 1 else 0 := by
  refine (ae_no_ties D).mono fun x hx i hir =>
    ⟨(collusive_of_no_tie hC r fun j hj => hx j i hj).1, ?_⟩
  change winProb r x i = _
  split_ifs with h
  · exact winProb_of_forall_lt (topOr_lt_iff.1 h).1.le fun j hj =>
      (topOr_lt_iff.1 h).2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  · refine winProb_of_notMem fun hw => h (topOr_lt_iff.2 ?_)
    obtain ⟨h1, h2⟩ := mem_winners.1 hw
    exact ⟨lt_of_le_of_ne h1 hir.symm, fun j hj =>
      lt_of_le_of_ne (h2 j) (hx j i (Finset.ne_of_mem_erase hj))⟩

/-- The profit of a bidder with value `0` in the noncollusive auction is `0`. -/
theorem noncollusive_payoff_zero (hr : 0 ≤ r) (D : ι → ValueDist) (i : ι) :
    (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 = 0 := by
  rw [DirectMechanism.payoff_eq (x := 0) (secondPriceDirect_admissible D hr).regular
    ((Env.ofDists D).lo_mem i), secondPriceDirect_m_zero _ hr]
  simp

/-- **(11.2)** and **Proposition 11.1** (Krishna, p. 161), for the total payments. Let the ring `C`
collude efficiently in a second-price auction with reserve price `r ≥ 0`, with internal payments `τ`
such that the whole mechanism is incentive compatible, and let the outsiders make no internal
payments. Then there are constants `t_i` such that for *every* value `x_i`

* the expected total payment is `m_i(x_i) - t_i`, and the expected profit `U_i(x_i) + t_i`;
* `t_j = 0` for `j ∉ I`: the ring does not affect any bidder outside the ring;
* every bidder is, at every value, at least as well off as without the ring iff `t_i ≥ 0` for all
  members, and this is also equivalent to individual rationality.

So the expected gains of a member depend on his identity but not on his value. -/
theorem proposition_11_1 [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    {τ : (ι → ℝ) → ι → ℝ} (hτ : ∀ j, j ∉ C → ∀ x, τ x j = 0)
    (hreg : (withInternal C r τ).IsRegular (Env.ofDists D))
    (hIC : (withInternal C r τ).IsIC (Env.ofDists D)) :
    ∃ t : ι → ℝ, (∀ i, ∀ x ∈ closedSupport (D i).ω,
        (secondPriceDirect ι r).m (Env.ofDists D) i x -
          (withInternal C r τ).m (Env.ofDists D) i x = t i ∧
        (withInternal C r τ).payoff (Env.ofDists D) i x =
          (secondPriceDirect ι r).payoff (Env.ofDists D) i x + t i) ∧
      (∀ j, j ∉ C → t j = 0) ∧
      ((∀ i, ∀ x ∈ closedSupport (D i).ω, (secondPriceDirect ι r).payoff (Env.ofDists D) i x ≤
          (withInternal C r τ).payoff (Env.ofDists D) i x) ↔ ∀ i ∈ C, 0 ≤ t i) ∧
      ((withInternal C r τ).IsIR (Env.ofDists D) ↔ ∀ i ∈ C, 0 ≤ t i) := by
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have h1 := fun i => DirectMechanism.payoff_equivalence hadm.regular hreg hadm.ic hIC (i := i)
    fun z _ => (q_collusive hC r D i z).symm
  choose t ht using h1
  have h0 : ∀ i, (0 : ℝ) ∈ closedSupport (D i).ω := fun i => (Env.ofDists D).lo_mem i
  have hout : ∀ j, j ∉ C → t j = 0 := fun j hj => by
    have h2 := (ht j 0 (h0 j)).2
    have h3 : (withInternal C r τ).m (Env.ofDists D) j 0 =
        (collusive C r).m (Env.ofDists D) j 0 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change _ + _ = _
      rw [hτ j hj, add_zero]
    rw [h3, (claim_11_k hC r D hj 0).2.1] at h2
    linarith
  refine ⟨t, fun i x hx => ⟨by linarith [(ht i x hx).2], (ht i x hx).1⟩, hout, ⟨fun h i _ => ?_,
    fun h i x hx => ?_⟩, ⟨fun h i _ => ?_, fun h i x hx => ?_⟩⟩
  · have := h i 0 (h0 i)
    rw [(ht i 0 (h0 i)).1] at this
    linarith
  · rw [(ht i x hx).1]
    by_cases hi : i ∈ C
    · linarith [h i hi]
    · rw [hout i hi, add_zero]
  · have := h i 0 (h0 i)
    rw [(ht i 0 (h0 i)).1, noncollusive_payoff_zero hr, zero_add] at this
    exact this
  · rw [(ht i x hx).1]
    have h2 := hadm.ir i x hx
    by_cases hi : i ∈ C
    · linarith [h i hi]
    · rw [hout i hi, add_zero]; exact h2

/-- If the internal payments of an incentive compatible ring mechanism add up to zero in
expectation, the constant gains `t_i` of the members add up to the spoils of collusion
`t_I = ∑ E[m_i(X_i) - m̂_i(X_i)]`. -/
theorem proposition_11_1_sum [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {τ : (ι → ℝ) → ι → ℝ}
    (hτi : ∀ i, Integrable (fun x => τ x i) (Env.ofDists D).prior) {t : ι → ℝ}
    (ht : ∀ i ∈ C, ∀ x ∈ closedSupport (D i).ω, (secondPriceDirect ι r).m (Env.ofDists D) i x -
      (withInternal C r τ).m (Env.ofDists D) i x = t i)
    (hreg : (withInternal C r τ).IsRegular (Env.ofDists D)) :
    ∑ i ∈ C, t i = spoils D C r - ∫ x, ∑ i ∈ C, τ x i ∂(Env.ofDists D).prior := by
  have := fun i => (D i).isProbabilityMeasure_law
  rw [integral_finsetSum _ fun i _ => hτi i, spoils, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := (Env.ofDists D).integral_update i (hτi i)
  rw [h2]
  change t i = ∫ x, ringGain D C r i x ∂(D i).law - ∫ z, _ ∂(D i).law
  rw [← integral_sub (integrable_ringGain hC hr hD i) h1]
  have h3 : ∀ᵐ x ∂(D i).law, ringGain D C r i x -
      ∫ y, τ (Function.update y i x) i ∂(Env.ofDists D).prior = t i := by
    refine ((Env.ofDists D).carried i).mono fun x hx => ?_
    rw [← ht i hi x hx, ringGain, sub_sub]
    congr 1
    have h4 := (collusive_isRegular (C := C) hC hr D).payInt i x hx
    have h5 : Integrable (fun y => τ (Function.update y i x) i) (Env.ofDists D).prior :=
      ((hreg.payInt i x hx).sub h4).congr (Filter.Eventually.of_forall fun y => by
        change (collusive C r).M (Function.update y i x) i + τ (Function.update y i x) i -
          (collusive C r).M (Function.update y i x) i = τ (Function.update y i x) i
        ring)
    exact (integral_add h4 h5).symm
  rw [integral_congr_ae h3]
  simp

/-! ### The statement as printed -/

/-- Two bidders with values uniform on `[0, 1]` who both belong to the ring, without a reserve
price: the difference (11.1) of the expected payments is `x² / 2`. (Without the ring the expected
payment is `x² / 2`, and with it nothing is ever paid to the seller.) -/
theorem ringGain_uniformPair (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ringGain (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ 0 i x =
      x ^ 2 / 2 := by
  have hna := (ValueDist.uniformDist 1 one_pos).noAtoms_law
  rw [equation_11_1 (Finset.mem_univ i) le_rfl]
  have h1 : ∀ᵐ y ∂(Env.ofDists fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos).prior,
      (if topOr 0 (Finset.univ.erase i) y ≤ x then
        topOr 0 (Finset.univ.erase i) y - topOr 0 (Finset.univ \ Finset.univ) y else 0) =
      if y i.rev < x then 0 + 1 * y i.rev else 0 + 0 * y i.rev := by
    filter_upwards [ae_ne_value (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) x,
      ae_open_values fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos] with y hy h0
    have h2 : topOr 0 (Finset.univ.erase i) y = y i.rev := by
      rw [erase_two]
      refine le_antisymm (topOr_le_iff.2 ⟨(h0 _).1.le, by simp⟩) (le_topOr_of_mem (by simp))
    rw [h2, Finset.sdiff_self, topOr_empty]
    by_cases h : y i.rev < x
    · simp only [h, h.le, ↓reduceIte]; ring
    · have h3 : ¬ y i.rev ≤ x := fun h' => h (lt_of_le_of_ne h' (hy _))
      simp only [h, h3, ↓reduceIte]; ring
  rw [integral_congr_ae h1]
  have h3 := integral_uniformPair i.rev (g := fun t => if t < x then 0 + 1 * t else 0 + 0 * t)
    (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)).aestronglyMeasurable
  refine h3.trans ((integral_two_pieces hx 0 1 0 0).trans ?_)
  ring

/-- **(11.2)** and **Proposition 11.1** (Krishna, p. 161), as printed, are false. By (11.1)
`m̂_i(x)` is the expected payment in the auction when there is a ring. With this meaning there is no
constant `t_i` with `m_i(x) - m̂_i(x) = t_i` for all `x`: the expected gains from efficient
collusion do depend on the member's value. Example: two bidders, uniform values, both in the ring,
`r = 0`. -/
theorem proposition_11_1_printed_false :
    ¬ ∃ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (secondPriceDirect (Fin 2) 0).m
          (Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos) 0 x -
        (collusive (Finset.univ : Finset (Fin 2)) 0).m
          (Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos) 0 x = t := by
  rintro ⟨t, ht⟩
  have h0 := ht 0 (by simp)
  have h1 := ht 1 (by simp)
  have e0 := ringGain_uniformPair 0 (x := 0) (by simp)
  have e1 := ringGain_uniformPair 0 (x := 1) (by simp)
  rw [ringGain] at e0 e1
  rw [e0] at h0
  rw [e1] at h1
  norm_num at h0 h1
  linarith

/-- The same for every ring: whenever another member's value can exceed the reserve price, the gain
(11.1) is zero for `x ≤ r` and positive for `x > r`. -/
theorem ringGain_not_constant [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i)
    (hr : 0 ≤ r) (D : ι → ValueDist) (hω : (r : EReal) < (D j).ω) (hωi : (r : EReal) < (D i).ω) :
    ¬ ∃ t : ℝ, ∀ x ∈ closedSupport (D i).ω, ringGain D C r i x = t := by
  rintro ⟨t, ht⟩
  obtain ⟨c, hc1, hc2⟩ := exists_real_between hωi
  have h0 := ht 0 ((Env.ofDists D).lo_mem i)
  have h1 := ht c (mem_closedSupport.2 ⟨hr.trans hc1.le, hc2.le⟩)
  have h2 := (ringGain_sign hi hr D c).2.2 ⟨j, hj, hij, hω⟩ hc1
  rw [(ringGain_sign hi hr D 0).2.1 hr] at h0
  linarith

/-- Without internal payments efficient collusion is not incentive compatible: a member gains from
exaggerating his value to the centre. -/
theorem collusive_not_isIC [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i)
    (hr : 0 ≤ r) (D : ι → ValueDist) (hω : (r : EReal) < (D j).ω) (hωi : (r : EReal) < (D i).ω) :
    ¬ (collusive C r).IsIC (Env.ofDists D) := by
  intro hIC
  have h0 : withInternal C r (fun _ _ => 0) = collusive C r := by simp [withInternal]
  obtain ⟨t, ht, -⟩ := proposition_11_1 ⟨i, hi⟩ hr D (τ := fun _ _ => 0) (fun _ _ _ => rfl)
    (h0 ▸ collusive_isRegular ⟨i, hi⟩ hr D) (h0 ▸ hIC)
  rw [h0] at ht
  exact ringGain_not_constant hi hj hij hr D hω hωi ⟨t i, fun x hx => (ht i x hx).1⟩

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-price preauction knockout (PAKT)

Krishna, *Auction Theory*, §11.1.1 (pp. 162-163).

Every member reports a value to the centre. The member with the highest report represents the ring
at the auction. If he wins there, he pays the centre `τ_i = P_i - P̂_I`, computed from the reports:
the difference between the price that he would have paid without the ring and the price that he
pays. The centre makes a lump-sum transfer `t_i` to every member.

* `paktPayoff`: a member's payoff as a function of all reports and bids. A strategy is a report to
  the centre together with the bid to make when chosen as the representative.
* `claim_11_n`: reporting one's value (and bidding it) is weakly dominant.
* `pakt`: the resulting direct mechanism; it is incentive compatible, it raises the profit of every
  member by `t_i` at every profile of values (`claim_11_o`), and it is individually rational.
* `claim_11_p`: the centre's budget is balanced in expectation iff the transfers add up to the
  spoils of collusion. This is so for `t_i = E[τ_i]` (`fairShare`).
* `claim_11_q`: the budget is not balanced ex post. Deficits and surpluses both have positive
  probability.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The game -/

omit [Fintype ι] in
/-- What the centre takes to be the values of all bidders: the reports `z` of the members and the
bids `b` of the outsiders. -/
def reported (C : Finset ι) (z b : ι → ℝ) : ι → ℝ := fun j => if j ∈ C then z j else b j

/-- Krishna, p. 162: the payment `τ_i = P_i - P̂_I` of the winning representative `i` to the centre,
with `P_i = max {Y₁^{N∖i}, r}` computed from the reports of the other members and the bids of the
outsiders, and `P̂_I = max {Y₁^{N∖I}, r}`. -/
noncomputable def paktFee (C : Finset ι) (r : ℝ) (z b : ι → ℝ) (i : ι) : ℝ :=
  topOr r (Finset.univ.erase i) (reported C z b) - topOr r (Finset.univ \ C) b

/-- Krishna, p. 162: the payoff of member `i` with value `v` in the second-price PAKT followed by
the second-price auction. The members report `z`; `b j` is the bid of outsider `j`, and for a member
`j` the bid that he makes if he is chosen to represent the ring; `t i` is the lump-sum transfer. -/
noncomputable def paktPayoff (C : Finset ι) (r : ℝ) (t : ι → ℝ) (z b : ι → ℝ) (i : ι) (v : ℝ) :
    ℝ :=
  ∑ k ∈ C, repChance C z k * ((secondPrice ι r).payoff (ringBids r C k b) i v -
    if i = k then winProb r (ringBids r C k b) i * paktFee C r z b i else 0) + t i

/-- If the representative wins, his total payment is `P_i`: the second-highest of *all* values. -/
theorem paktPayoff_eq [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (t z b : ι → ℝ) (v : ℝ) :
    paktPayoff C r t z b i v = repChance C z i * (winProb r (ringBids r C i b) i *
      (v - topOr r (Finset.univ.erase i) (reported C z b))) + t i := by
  rw [paktPayoff, Finset.sum_eq_single_of_mem i hi fun k _ hne => ?_]
  · simp only [↓reduceIte]
    rw [secondPrice_payoff, max_highestRival_eq, claim_11_b_member hi, paktFee]
    ring
  · simp only [hne.symm, ↓reduceIte]
    rw [payoff_of_lt_reserve (by rw [ringBids_of_ne hi hne.symm]; linarith)]
    ring

/-- The payoff from reporting and bidding one's value is `max {v - P_i, 0} + t_i`. -/
theorem paktPayoff_truthful [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (t z b : ι → ℝ) (v : ℝ) :
    paktPayoff C r t (Function.update z i v) (Function.update b i v) i v =
      max (v - topOr r (Finset.univ.erase i) (reported C z b)) 0 + t i := by
  have h0 : topOr r (Finset.univ.erase i)
      (reported C (Function.update z i v) (Function.update b i v)) =
      topOr r (Finset.univ.erase i) (reported C z b) := topOr_congr fun j hj => by
    have := Finset.ne_of_mem_erase hj
    simp only [reported, Function.update_of_ne this]
  rw [paktPayoff_eq hi, h0]
  congr 1
  set P := topOr r (Finset.univ.erase i) (reported C z b) with hP
  rcases lt_trichotomy v P with h | h | h
  · rw [max_eq_right (by linarith)]
    rcases lt_topOr_iff.1 h with h1 | ⟨j, hj, h1⟩
    · rw [winProb_of_lt_reserve (by rwa [ringBids_self, Function.update_self]), zero_mul, mul_zero]
    · have hji := Finset.ne_of_mem_erase hj
      by_cases hjC : j ∈ C
      · rw [repChance_of_notMem fun h2 => ?_, zero_mul]
        have h3 := (mem_ringTop.1 h2).2 j hjC
        rw [Function.update_self, Function.update_of_ne hji] at h3
        simp only [reported, hjC, ↓reduceIte] at h1
        linarith
      · rw [winProb_of_lt (j := j), zero_mul, mul_zero]
        rw [ringBids_self, Function.update_self, ringBids_of_notMem hjC, Function.update_of_ne hji]
        simpa only [reported, hjC, ↓reduceIte] using h1
  · rw [← h]; simp
  · obtain ⟨h1, h2⟩ := topOr_lt_iff.1 h
    have h3 : ∀ j, j ≠ i → reported C z b j < v := fun j hj =>
      h2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    rw [max_eq_left (by linarith), repChance_of_forall_lt hi fun j hj hne => ?_, one_mul,
      winProb_of_forall_lt (by rw [ringBids_self, Function.update_self]; exact h1.le)
        fun j hj => ?_, one_mul]
    · rw [ringBids_self, Function.update_self]
      by_cases hjC : j ∈ C
      · rw [ringBids_of_ne hjC hj]; linarith
      · rw [ringBids_of_notMem hjC, Function.update_of_ne hj]
        simpa only [reported, hjC, ↓reduceIte] using h3 j hj
    · rw [Function.update_self, Function.update_of_ne hne]
      simpa only [reported, hj, ↓reduceIte] using h3 j hne

/-- **p. 162** (Krishna): in the PAKT it is a weakly dominant strategy for every ring member to
report truthfully (and to bid his value when he represents the ring). Whatever the other members
report, whatever the outsiders bid and whatever the transfers are, no report `z'` combined with any
bid `b'` gives more. -/
theorem claim_11_n [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (t z b : ι → ℝ) (v z' b' : ℝ) :
    paktPayoff C r t (Function.update z i z') (Function.update b i b') i v ≤
      paktPayoff C r t (Function.update z i v) (Function.update b i v) i v := by
  have h0 : topOr r (Finset.univ.erase i)
      (reported C (Function.update z i z') (Function.update b i b')) =
      topOr r (Finset.univ.erase i) (reported C z b) := topOr_congr fun j hj => by
    have := Finset.ne_of_mem_erase hj
    simp only [reported, Function.update_of_ne this]
  rw [paktPayoff_truthful hi, paktPayoff_eq hi, h0]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc]
  set p := repChance C (Function.update z i z') i *
    winProb r (ringBids r C i (Function.update b i b')) i
  have hp0 : 0 ≤ p := mul_nonneg (repChance_nonneg _ _ _) (winProb_nonneg _ _ _)
  have hp1 : p ≤ 1 := (mul_le_of_le_one_left (winProb_nonneg _ _ _)
    (repChance_le_one ⟨i, hi⟩ _ _)).trans (winProb_le_one _ _ _)
  calc p * _ ≤ p * max (v - topOr r (Finset.univ.erase i) (reported C z b)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hp0
    _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) hp1

/-- **p. 162** (Krishna), *weakly* dominant: a member who bids what he reported and whose report
`z'` differs from his value `v` does strictly worse than with the truth for some reports of the
others, unless both `z'` and `v` are at most the reserve price. -/
theorem claim_11_n_strict [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i)
    (t : ι → ℝ) {v z' : ℝ} (hne : z' ≠ v) (hr : r < max z' v) : ∃ z b : ι → ℝ,
      paktPayoff C r t (Function.update z i z') (Function.update b i z') i v <
        paktPayoff C r t (Function.update z i v) (Function.update b i v) i v := by
  obtain ⟨c, hrc, hc1, hc2⟩ : ∃ c, r < c ∧ min z' v < c ∧ c < max z' v := by
    obtain ⟨c, h1, h2⟩ := exists_between
      (max_lt hr (min_lt_max.2 hne) : max r (min z' v) < max z' v)
    exact ⟨c, (max_lt_iff.1 h1).1, (max_lt_iff.1 h1).2, h2⟩
  refine ⟨fun _ => c, fun _ => r - 1, ?_⟩
  have hP : ∀ a a' : ℝ, topOr r (Finset.univ.erase i) (reported C
      (Function.update (fun _ => c) i a) (Function.update (fun _ => r - 1) i a')) = c :=
    fun a a' => by
      refine le_antisymm (topOr_le_iff.2 ⟨hrc.le, fun k hk => ?_⟩) ?_
      · have hk' := Finset.ne_of_mem_erase hk
        simp only [reported, Function.update_of_ne hk']
        split_ifs <;> linarith
      · have h : reported C (Function.update (fun _ => c) i a)
            (Function.update (fun _ => r - 1) i a') j = c := by
          simp only [reported, hj, Function.update_of_ne hij, ↓reduceIte]
        exact h.ge.trans (le_topOr_of_mem (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩))
  have hP' : topOr r (Finset.univ.erase i) (reported C (fun _ => c) fun _ : ι => r - 1) = c := by
    have := hP c (r - 1)
    rwa [Function.update_eq_self i (fun _ : ι => c),
      Function.update_eq_self i (fun _ : ι => r - 1)] at this
  rw [paktPayoff_truthful hi, paktPayoff_eq hi, hP, hP']
  refine add_lt_add_left ?_ _
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le] at hc1
    rw [max_eq_right h.le] at hc2
    rw [repChance_of_notMem fun h2 => ?_, zero_mul]
    · exact lt_max_of_lt_left (sub_pos.2 hc2)
    · have h3 := (mem_ringTop.1 h2).2 j hj
      rw [Function.update_self, Function.update_of_ne hij] at h3
      linarith
  · rw [min_eq_right h.le] at hc1
    rw [max_eq_left h.le] at hc2
    rw [repChance_of_forall_lt hi fun k _ hk => by
        rwa [Function.update_self, Function.update_of_ne hk], one_mul,
      winProb_of_forall_lt (by rw [ringBids_self, Function.update_self]; linarith)
        fun k hk => ?_, one_mul, max_eq_right (by linarith)]
    · linarith
    · rw [ringBids_self, Function.update_self]
      by_cases hkC : k ∈ C
      · rw [ringBids_of_ne hkC hk]; linarith
      · rw [ringBids_of_notMem hkC, Function.update_of_ne hk]; linarith

/-! ### The direct mechanism -/

/-- The payment of member `i` to the centre at the values `x` when all report truthfully; the
lump-sum transfer is not included. -/
noncomputable def paktReceipt (C : Finset ι) (r : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ C then repChance C x i * (winProb r (ringBids r C i x) i * paktFee C r x x i) else 0

/-- The PAKT with transfers `t` as a direct mechanism: efficient collusion with the internal payment
`τ_i - t_i` of each member to the centre. -/
noncomputable def pakt (C : Finset ι) (r : ℝ) (t : ι → ℝ) : DirectMechanism ι :=
  withInternal C r fun x i => paktReceipt C r x i - if i ∈ C then t i else 0

omit [Fintype ι] in
theorem reported_self (C : Finset ι) (x : ι → ℝ) : reported C x x = x := by
  funext j; simp [reported]

/-- With truthful reports and bids the profit of a member in the game is the profit in the direct
mechanism. -/
theorem profitAt_pakt_eq_paktPayoff [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (t x : ι → ℝ) :
    profitAt (pakt C r t) x i = paktPayoff C r t x x i (x i) := by
  have h1 : profitAt (pakt C r t) x i = profitAt (collusive C r) x i -
      (paktReceipt C r x i - if i ∈ C then t i else 0) := by
    simp only [profitAt, pakt, withInternal]; ring
  have h2 : profitAt (collusive C r) x i = repChance C x i *
      (winProb r (ringBids r C i x) i * (x i - topOr r (Finset.univ \ C) x)) := by
    rw [profitAt_collusive_member hi]
    have h := payoff_truthful r (ringBids r C i x) i
    rw [ringBids_self, claim_11_b_member hi, secondPrice_payoff, max_highestRival_eq,
      claim_11_b_member hi] at h
    rw [h]
  rw [h1, h2, paktPayoff_eq hi, reported_self]
  simp only [paktReceipt, hi, ↓reduceIte, paktFee, reported_self]
  ring

/-- **p. 162** (Krishna): from each member's perspective the situation is the same as in an ordinary
second-price auction. At every profile of values the profit of member `i` is his profit without the
ring plus `t_i`, and the profit of an outsider is unchanged. -/
theorem claim_11_o [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (t x : ι → ℝ) (i : ι) :
    profitAt (pakt C r t) x i =
      profitAt (secondPriceDirect ι r) x i + if i ∈ C then t i else 0 := by
  by_cases hi : i ∈ C
  · rw [profitAt_pakt_eq_paktPayoff hi]
    have h := paktPayoff_truthful hi r t x x (x i)
    rw [Function.update_eq_self, reported_self] at h
    rw [h, profitAt_secondPriceDirect]
    simp [hi]
  · have h1 : profitAt (pakt C r t) x i = profitAt (collusive C r) x i -
        (paktReceipt C r x i - if i ∈ C then t i else 0) := by
      simp only [profitAt, pakt, withInternal]; ring
    rw [h1, claim_11_c_profit hC hi]
    simp [paktReceipt, hi]

/-- What the centre receives from member `i` is the member's gain from collusion, at every
profile. -/
theorem paktReceipt_eq [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (x : ι → ℝ) :
    paktReceipt C r x i =
      profitAt (collusive C r) x i - profitAt (secondPriceDirect ι r) x i := by
  have h := claim_11_o ⟨i, hi⟩ r 0 x i
  have h1 : profitAt (pakt C r 0) x i = profitAt (collusive C r) x i - paktReceipt C r x i := by
    simp only [profitAt, pakt, withInternal, Pi.zero_apply, ite_self]; ring
  simp only [Pi.zero_apply, ite_self, add_zero] at h
  linarith

/-- The receipts of the centre are equal to the seller's loss at every profile of values. -/
theorem sum_paktReceipt [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (x : ι → ℝ) :
    ∑ i ∈ C, paktReceipt C r x i =
      revenueAt (secondPriceDirect ι r) x - revenueAt (collusive C r) x := by
  rw [← claim_11_e hC, Finset.sum_congr rfl fun i hi => paktReceipt_eq hi r x]

theorem paktReceipt_nonneg [Nontrivial ι] (C : Finset ι) (r : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ paktReceipt C r x i := by
  by_cases hi : i ∈ C
  · rw [paktReceipt_eq hi]; linarith [claim_11_d_member_le hi r x]
  · simp [paktReceipt, hi]

/-- The internal payment is bounded by the member's value. -/
theorem paktReceipt_le [Nontrivial ι] (C : Finset ι) (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    paktReceipt C r x i ≤ max (x i) 0 := by
  by_cases hi : i ∈ C
  · rw [paktReceipt_eq hi, profitAt_collusive_member hi, profitAt_secondPriceDirect]
    have h1 : 0 ≤ max (x i - topOr r (Finset.univ.erase i) x) 0 := le_max_right _ _
    have h2 : repChance C x i * max (x i - topOr r (Finset.univ \ C) x) 0 ≤
        max (x i - topOr r (Finset.univ \ C) x) 0 :=
      mul_le_of_le_one_left (le_max_right _ _) (repChance_le_one ⟨i, hi⟩ _ _)
    have h3 : max (x i - topOr r (Finset.univ \ C) x) 0 ≤ max (x i) 0 :=
      max_le_max (by linarith [le_topOr r (Finset.univ \ C) x]) le_rfl
    linarith
  · simp [paktReceipt, hi]

theorem measurable_paktReceipt (C : Finset ι) (r : ℝ) (i : ι) :
    Measurable fun x => paktReceipt C r x i := by
  by_cases hi : i ∈ C
  · simp only [paktReceipt, hi, ↓reduceIte, paktFee, reported_self]
    exact (measurable_repChance C i).mul (((measurable_winProb r i).comp
      (measurable_ringBids r C i)).mul ((measurable_topOr _ _).sub (measurable_topOr _ _)))
  · simp only [paktReceipt, hi, ↓reduceIte]; exact measurable_const

theorem paktReceipt_integrable [Nontrivial ι] (C : Finset ι) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable (fun x => paktReceipt C r x i) (Env.ofDists D).prior :=
  Integrable.mono' (Env.integrable_eval (E := Env.ofDists D) hD i).abs
    (measurable_paktReceipt C r i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (paktReceipt_nonneg C r x i)]
      exact (paktReceipt_le C hr x i).trans (max_le (le_abs_self _) (abs_nonneg _)))

theorem pakt_isRegular [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    (t : ι → ℝ) : (pakt C r t).IsRegular (Env.ofDists D) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h := collusive_isRegular hC hr D
  refine ⟨h.allocInt, fun i z hz => (h.payInt i z hz).add (Integrable.sub ?_
    (integrable_const _))⟩
  refine Integrable.of_bound (C := max z 0)
    ((measurable_paktReceipt C r i).comp measurable_update_left).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h1 := paktReceipt_le C hr (Function.update y i z) i
  rw [Function.update_self] at h1
  change ‖paktReceipt C r (Function.update y i z) i‖ ≤ _
  rwa [Real.norm_eq_abs, abs_of_nonneg (paktReceipt_nonneg _ _ _ _)]

/-- **pp. 161-162** (Krishna): in the PAKT the expected probability of winning is as without the
ring, the expected total payment is lower by `t_i`, and the expected profit is higher by `t_i`, at
every value. -/
theorem claim_11_o_interim [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    (t : ι → ℝ) (i : ι) {x : ℝ} (hx : x ∈ closedSupport (D i).ω) :
    (pakt C r t).payoff (Env.ofDists D) i x = (secondPriceDirect ι r).payoff (Env.ofDists D) i x +
        (if i ∈ C then t i else 0) ∧
      (pakt C r t).m (Env.ofDists D) i x = (secondPriceDirect ι r).m (Env.ofDists D) i x -
        if i ∈ C then t i else 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hreg := pakt_isRegular hC hr D t
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have h1 : (pakt C r t).payoff (Env.ofDists D) i x =
      (secondPriceDirect ι r).payoff (Env.ofDists D) i x + (if i ∈ C then t i else 0) := by
    have h2 : ∀ (K : DirectMechanism ι) (y : ι → ℝ), K.Q (Function.update y i x) i * x -
        K.M (Function.update y i x) i = profitAt K (Function.update y i x) i := fun K y => by
      rw [profitAt, Function.update_self]
    have h3 : Integrable (fun y => profitAt (secondPriceDirect ι r) (Function.update y i x) i)
        (Env.ofDists D).prior := by
      simp only [← h2]
      exact ((hadm.regular.allocInt i x hx).mul_const x).sub (hadm.regular.payInt i x hx)
    rw [DirectMechanism.payoff, DirectMechanism.payoff, DirectMechanism.interimPayoff,
      DirectMechanism.interimPayoff]
    simp only [h2, claim_11_o hC]
    rw [integral_add h3 (integrable_const _)]
    simp
  refine ⟨h1, ?_⟩
  have hx' : x ∈ (Env.ofDists D).X i := hx
  rw [DirectMechanism.payoff_eq hreg hx', DirectMechanism.payoff_eq hadm.regular hx'] at h1
  have h4 : (pakt C r t).q (Env.ofDists D) i x = (secondPriceDirect ι r).q (Env.ofDists D) i x :=
    q_collusive hC r D i x
  rw [h4] at h1
  linarith

/-- **p. 162** (Krishna): the PAKT is incentive compatible, for all transfers. -/
theorem claim_11_n_isIC [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    (t : ι → ℝ) : (pakt C r t).IsIC (Env.ofDists D) := by
  have hreg := pakt_isRegular hC hr D t
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have hq : ∀ i z, (pakt C r t).q (Env.ofDists D) i z =
      (secondPriceDirect ι r).q (Env.ofDists D) i z := q_collusive hC r D
  have h5 := (DirectMechanism.equation_5_4 hadm.regular).1 hadm.ic
  refine (DirectMechanism.equation_5_4 hreg).2 fun i x hx z hz => ?_
  rw [hq, hq, (claim_11_o_interim hC hr D t i hx).2, (claim_11_o_interim hC hr D t i hz).2]
  linarith [h5 i x hx z hz]

/-- **p. 163** (Krishna): the PAKT is individually rational. If `t_i ≥ 0`, no member can do better,
at any value, by not participating (which gives him the noncollusive profit); if `t_i > 0` the gain
from participating is positive at every value. -/
theorem claim_11_n_isIR [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    {t : ι → ℝ} (ht : ∀ i ∈ C, 0 ≤ t i) :
    (pakt C r t).IsIR (Env.ofDists D) ∧ ∀ i ∈ C, ∀ x ∈ closedSupport (D i).ω,
      (secondPriceDirect ι r).payoff (Env.ofDists D) i x ≤ (pakt C r t).payoff (Env.ofDists D) i x ∧
      (0 < t i → (secondPriceDirect ι r).payoff (Env.ofDists D) i x <
        (pakt C r t).payoff (Env.ofDists D) i x) := by
  refine ⟨fun i x hx => ?_, fun i hi x hx => ?_⟩
  · rw [(claim_11_o_interim hC hr D t i hx).1]
    refine add_nonneg ((secondPriceDirect_admissible D hr).ir i x hx) ?_
    split_ifs with h
    · exact ht i h
    · exact le_rfl
  · rw [(claim_11_o_interim hC hr D t i hx).1]
    simp only [hi, ↓reduceIte]
    exact ⟨by linarith [ht i hi], fun h => by linarith⟩

/-! ### The budget of the centre -/

/-- What is left to the centre at the values `x`: its receipts less the lump-sum transfers. -/
noncomputable def centreBudget (C : Finset ι) (r : ℝ) (t x : ι → ℝ) : ℝ :=
  ∑ i ∈ C, (paktReceipt C r x i - t i)

theorem centreBudget_eq [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (t x : ι → ℝ) :
    centreBudget C r t x = revenueAt (secondPriceDirect ι r) x - revenueAt (collusive C r) x -
      ∑ i ∈ C, t i := by
  rw [centreBudget, Finset.sum_sub_distrib, sum_paktReceipt hC]

theorem centreBudget_integrable [Nontrivial ι] (C : Finset ι) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (t : ι → ℝ) :
    Integrable (centreBudget C r t) (Env.ofDists D).prior := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  exact integrable_finsetSum _ fun i _ =>
    (paktReceipt_integrable C hr hD i).sub (integrable_const _)

/-- The expected payment of member `i` to the centre is his expected gain, `E[τ_i] = E[t_i(X_i)]`
with `t_i(x) = m_i(x) - m̂_i(x)` as in (11.1). -/
theorem integral_paktReceipt [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∫ x, paktReceipt C r x i ∂(Env.ofDists D).prior = ∫ x, ringGain D C r i x ∂(D i).law := by
  have hC : C.Nonempty := ⟨i, hi⟩
  rw [((Env.ofDists D).integral_update i (paktReceipt_integrable C hr hD i)).2]
  refine integral_congr_ae (((Env.ofDists D).carried i).mono fun x hx => ?_)
  -- the total payment without transfers is the noncollusive one
  have h1 := (claim_11_o_interim hC hr D 0 i hx).2
  simp only [Pi.zero_apply, ite_self, sub_zero] at h1
  have h4 := (collusive_isRegular (C := C) hC hr D).payInt i x hx
  have h5 : Integrable (fun y => paktReceipt C r (Function.update y i x) i)
      (Env.ofDists D).prior :=
    (((pakt_isRegular hC hr D 0).payInt i x hx).sub h4).congr
      (Filter.Eventually.of_forall fun y => by
        change (collusive C r).M (Function.update y i x) i +
          (paktReceipt C r (Function.update y i x) i - if i ∈ C then (0 : ι → ℝ) i else 0) -
          (collusive C r).M (Function.update y i x) i = paktReceipt C r (Function.update y i x) i
        simp)
  have h2 : (pakt C r 0).m (Env.ofDists D) i x = (collusive C r).m (Env.ofDists D) i x +
      ∫ y, paktReceipt C r (Function.update y i x) i ∂(Env.ofDists D).prior := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
      (integral_add h4 h5)
    change (collusive C r).M (Function.update y i x) i +
      (paktReceipt C r (Function.update y i x) i - if i ∈ C then (0 : ι → ℝ) i else 0) = _
    simp
  change ∫ y, paktReceipt C r (Function.update y i x) i ∂(Env.ofDists D).prior = _ - _
  linarith

/-- **p. 162** (Krishna): the centre's budget is balanced in expected terms iff the lump-sum
transfers add up to the spoils of collusion `t_I`. -/
theorem claim_11_p [Nontrivial ι] (C : Finset ι) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (t : ι → ℝ) :
    ∫ x, centreBudget C r t x ∂(Env.ofDists D).prior = spoils D C r - ∑ i ∈ C, t i ∧
      (∫ x, centreBudget C r t x ∂(Env.ofDists D).prior = 0 ↔ ∑ i ∈ C, t i = spoils D C r) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h1 : ∫ x, centreBudget C r t x ∂(Env.ofDists D).prior = spoils D C r - ∑ i ∈ C, t i := by
    have h2 : ∀ i ∈ C, ∫ x, (paktReceipt C r x i - t i) ∂(Env.ofDists D).prior =
        ∫ x, ringGain D C r i x ∂(D i).law - t i := fun i hi => by
      rw [integral_sub (paktReceipt_integrable C hr hD i) (integrable_const _),
        integral_paktReceipt hi hr hD]
      simp
    simp only [centreBudget]
    have h3 : ∀ i ∈ C, Integrable (fun x => paktReceipt C r x i - t i) (Env.ofDists D).prior :=
      fun i _ => (paktReceipt_integrable C hr hD i).sub (integrable_const _)
    rw [integral_finsetSum _ h3, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, spoils]
  exact ⟨h1, by rw [h1, sub_eq_zero, eq_comm]⟩

/-- The transfer that gives every member his own ex ante contribution to the spoils of collusion,
`t_i = E[m_i(X_i) - m̂_i(X_i)]`. -/
noncomputable def fairShare (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (i : ι) : ℝ :=
  ∫ x, ringGain D C r i x ∂(D i).law

/-- **p. 162** (Krishna): with these transfers the budget is balanced in expected terms, for each
member separately and in total. They are nonnegative, and positive when both the member's value and
that of another member can exceed the reserve price, so that the PAKT is individually rational. -/
theorem claim_11_p_fairShare [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    (∀ i ∈ C, ∫ x, paktReceipt C r x i ∂(Env.ofDists D).prior = fairShare D C r i) ∧
      ∫ x, centreBudget C r (fairShare D C r) x ∂(Env.ofDists D).prior = 0 ∧
      (∀ i ∈ C, 0 ≤ fairShare D C r i ∧ ((∃ j ∈ C, j ≠ i ∧ (r : EReal) < (D j).ω) →
        (r : EReal) < (D i).ω → 0 < fairShare D C r i)) ∧
      (pakt C r (fairShare D C r)).IsIR (Env.ofDists D) := by
  have h0 : ∀ i ∈ C, 0 ≤ fairShare D C r i := fun i hi =>
    integral_nonneg fun x => (ringGain_sign hi hr D x).1
  refine ⟨fun i hi => integral_paktReceipt hi hr hD, (claim_11_p C hr hD _).2.2 rfl,
    fun i hi => ⟨h0 i hi, fun hj hω => ?_⟩, (claim_11_n_isIR hC hr D h0).1⟩
  have h1 : ∫ _, (0 : ℝ) ∂(D i).law < fairShare D C r i := by
    refine integral_lt_of_measure_ne_zero (integrable_zero _ _ _) (integrable_ringGain hC hr hD i)
      (Filter.Eventually.of_forall fun x => (ringGain_sign hi hr D x).1) fun h2 => ?_
    obtain ⟨c, hc1, hc2⟩ := exists_real_between hω
    exact law_Ioc_ne_zero (D i) hr hc1 hc2 (measure_mono_null
      (fun x hx => (ringGain_sign hi hr D x).2.2 hj hx.1) h2)
  simpa using h1

/-- **p. 162** (Krishna): if the ring does not obtain the object, the centre receives nothing while
the transfers still have to be made. -/
theorem claim_11_q_no_receipts [Nontrivial ι] (r : ℝ) (t : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i ∈ C, (collusive C r).Q x i = 0) : centreBudget C r t x = -∑ i ∈ C, t i := by
  have h : ∀ i ∈ C, paktReceipt C r x i = 0 := fun i hi => by
    have h1 : repChance C x i * winProb r (ringBids r C i x) i = 0 := by
      have h2 := hx i hi
      change ∑ k ∈ C, _ = (0 : ℝ) at h2
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (repChance_nonneg _ _ _) (winProb_nonneg _ _ _)).1 h2 i hi
    simp only [paktReceipt, hi, ↓reduceIte]
    rw [← mul_assoc, h1, zero_mul]
  rw [centreBudget, Finset.sum_sub_distrib, Finset.sum_eq_zero h, zero_sub]

/-- **pp. 162-163** (Krishna): the PAKT is not an ex post balanced budget mechanism. When the budget
is balanced in expectation and the spoils of collusion are positive, the centre runs a deficit with
positive probability and a surplus with positive probability. -/
theorem claim_11_q [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {t : ι → ℝ} (ht : ∑ i ∈ C, t i = spoils D C r)
    (hpos : 0 < spoils D C r) :
    (Env.ofDists D).prior {x | centreBudget C r t x < 0} ≠ 0 ∧
      (Env.ofDists D).prior {x | 0 < centreBudget C r t x} ≠ 0 := by
  have hdef : (Env.ofDists D).prior {x | centreBudget C r t x < 0} ≠ 0 := by
    -- all values are below the sum of the transfers
    have h1 := prior_box_ne_zero D (s := fun _ => Set.Iio (spoils D C r))
      fun k => law_Iio_ne_zero (D k) hpos
    refine fun h => h1 (measure_mono_null (fun x hx => ?_) h)
    have hx' : ∀ i, x i < spoils D C r := fun i => hx i (Set.mem_univ i)
    have h2 : ∑ i ∈ C, paktReceipt C r x i < spoils D C r := by
      have h3 : ∑ i ∈ C, paktReceipt C r x i ≤ ∑ i ∈ C, profitAt (collusive C r) x i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [paktReceipt_eq hi, profitAt_secondPriceDirect]
        linarith [le_max_right (x i - topOr r (Finset.univ.erase i) x) 0]
      refine h3.trans_lt ?_
      rw [claim_11_d_ring_profit hC]
      obtain ⟨k, hk⟩ := ringTop_nonempty hC x
      rw [topOr_ring hk]
      have h4 := le_topOr r (Finset.univ \ C) x
      refine max_lt ?_ hpos
      rcases max_cases (x k) r with h | h <;> linarith [hx' k]
    change centreBudget C r t x < 0
    rw [centreBudget, Finset.sum_sub_distrib, ht]
    linarith
  refine ⟨hdef, fun h => hdef ?_⟩
  have h1 : ∀ᵐ x ∂(Env.ofDists D).prior, centreBudget C r t x ≤ 0 :=
    measure_mono_null (fun x (hx : ¬ centreBudget C r t x ≤ 0) => not_le.1 hx) h
  have h2 := (claim_11_p C hr hD t).2.2 ht
  have h3 := (integral_eq_zero_iff_of_nonneg_ae
    (h1.mono fun x hx => neg_nonneg.2 hx : 0 ≤ᵐ[_] fun x => -centreBudget C r t x)
    (centreBudget_integrable C hr hD t).neg).1 (by rw [integral_neg, h2, neg_zero])
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h3)
  have hx' : centreBudget C r t x < 0 := hx
  change ¬ -centreBudget C r t x = 0
  exact (neg_pos.2 hx').ne'

/-- The hypothesis of positive spoils: it holds as soon as two members' values can exceed the
reserve price. -/
theorem spoils_pos [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i) (hr : 0 ≤ r)
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hωi : (r : EReal) < (D i).ω) (hωj : (r : EReal) < (D j).ω) : 0 < spoils D C r := by
  have h := (claim_11_p_fairShare ⟨i, hi⟩ hr hD).2.2.1
  exact Finset.sum_pos' (fun k hk => (h k hk).1) ⟨i, hi, (h i hi).2 ⟨j, hj, hij, hωj⟩ hωi⟩

/-- An example: two bidders with uniform values, both in the ring, no reserve price. The balanced
transfers are `t_1 = t_2 = 1/6`. The centre receives the lower of the two values, so that it has a
deficit when both values are low and a surplus when both are high. -/
theorem claim_11_q_example :
    (∀ i, fairShare (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ 0 i = 1 / 6) ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ x 1 → x 1 < x 0 →
        centreBudget Finset.univ 0 (fun _ => 1 / 6) x = x 1 - 1 / 3) ∧
      centreBudget Finset.univ 0 (fun _ => 1 / 6) ![1 / 5, 1 / 10] < 0 ∧
      0 < centreBudget Finset.univ 0 (fun _ => 1 / 6) ![3 / 5, 1 / 2] := by
  have key : ∀ x : Fin 2 → ℝ, 0 ≤ x 1 → x 1 < x 0 →
      centreBudget Finset.univ 0 (fun _ => 1 / 6) x = x 1 - 1 / 3 := fun x h1 h0 => by
    have hx : ∀ j : Fin 2, j ≠ 0 → x j < x 0 := fun j hj => by
      have : j = 1 := by omega
      rw [this]; exact h0
    obtain ⟨-, h2, -, h3, -⟩ := claim_11_d_gain (C := Finset.univ) (r := 0)
      (Finset.mem_univ (0 : Fin 2)) (h1.trans_lt h0) hx
    have h4 : topOr 0 (Finset.univ.erase 0) x = x 1 :=
      le_antisymm (topOr_le_iff.2 ⟨h1, fun j hj => by
        have : j = 1 := by have := Finset.ne_of_mem_erase hj; omega
        rw [this]⟩) (le_topOr_of_mem (by simp))
    rw [centreBudget_eq Finset.univ_nonempty, revenueAt, revenueAt, Fin.sum_univ_two,
      Fin.sum_univ_two, h2, h3, h4, Finset.sdiff_self, topOr_empty,
      ← collusive_singleton (1 : Fin 2), (collusive_of_beaten (Or.inr ⟨0, h0⟩)).2,
      (collusive_of_beaten (Or.inr ⟨0, h0⟩)).2]
    simp
    norm_num
  refine ⟨fun i => ?_, key, ?_, ?_⟩
  · rw [fairShare, integral_uniform, div_one, intervalIntegral.integral_congr
      (g := fun x => x ^ 2 / 2) fun x hx => ringGain_uniformPair i (by
        rwa [Set.uIcc_of_le zero_le_one] at hx)]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  · rw [key _ (by simp) (by simp; norm_num)]
    simp; norm_num
  · rw [key _ (by simp) (by simp; norm_num)]
    simp; norm_num

/-- The PAKT satisfies the hypotheses of Proposition 11.1, and its constants are the transfers. -/
theorem pakt_proposition_11_1 [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    (t : ι → ℝ) :
    ∃ τ : (ι → ℝ) → ι → ℝ, pakt C r t = withInternal C r τ ∧ (∀ j, j ∉ C → ∀ x, τ x j = 0) ∧
      (withInternal C r τ).IsRegular (Env.ofDists D) ∧ (withInternal C r τ).IsIC (Env.ofDists D) :=
  ⟨_, rfl, fun j hj x => by simp [paktReceipt, hj], pakt_isRegular hC hr D t,
    claim_11_n_isIC hC hr D t⟩

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A ring mechanism that balances the budget

Krishna, *Auction Theory*, §11.1.1 (p. 163).

The ring allocates the *ticket*, the right to represent it at the auction. The ticket is worth the
expected profit at the auction, `v(x) = E[max {x - P̂_I, 0}]`, to a member with value `x`
(`ticketValue`). The function `v` is zero for `x ≤ r` and strictly increasing above `r`, so that the
imputed values have an atom at zero if `r > 0`. Proposition 5.6 is stated in project 05 for
arbitrary laws and applies to the imputed values (`ticketEnv`).

* `claim_11_r_surplus`: selling the ticket by a second-price auction never gives a deficit.
* `claim_11_r`: there is a rule for the ticket and for payments among the members such that the
  payments add up to zero at every profile, the ticket goes to the member with the highest value, it
  is optimal to report truthfully and to bid one's value at the auction when one has the ticket, and
  every member is at every value at least as well off as without the ring.
* `claim_11_s`: truth-telling is not a dominant strategy in the mechanism that the proof of
  Proposition 5.6 constructs.

Proposition 5.6 yields `U_i ≥ 0`. That a member does not prefer the noncollusive auction needs an
additional argument, by the revenue equivalence principle.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The imputed value of the ticket -/

/-- Krishna, p. 163: the imputed value of the ticket for a member with value `x`: his expected
profit from participating in the main auction as the ring's representative. -/
noncomputable def ticketValue (D : ι → ValueDist) (C : Finset ι) (r x : ℝ) : ℝ :=
  ∫ y, max (x - topOr r (Finset.univ \ C) y) 0 ∂(Env.ofDists D).prior

theorem ticket_integrand_bounds (r x : ℝ) (hr : 0 ≤ r) (C : Finset ι) (y : ι → ℝ) :
    0 ≤ max (x - topOr r (Finset.univ \ C) y) 0 ∧
      max (x - topOr r (Finset.univ \ C) y) 0 ≤ max x 0 :=
  ⟨le_max_right _ _, max_le_max (by linarith [le_topOr r (Finset.univ \ C) y]) le_rfl⟩

theorem ticket_integrand_integrable (D : ι → ValueDist) (hr : 0 ≤ r) (C : Finset ι) (x : ℝ) :
    Integrable (fun y => max (x - topOr r (Finset.univ \ C) y) 0) (Env.ofDists D).prior := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine Integrable.of_bound (C := max x 0) ((measurable_const.sub
    (measurable_topOr _ _)).max measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h := ticket_integrand_bounds r x hr C y
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem ticketValue_nonneg (D : ι → ValueDist) (C : Finset ι) (r x : ℝ) :
    0 ≤ ticketValue D C r x := integral_nonneg fun _ => le_max_right _ _

theorem ticketValue_mono (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) :
    Monotone (ticketValue D C r) := fun x x' h =>
  integral_mono (ticket_integrand_integrable D hr C x) (ticket_integrand_integrable D hr C x')
    fun _ => max_le_max (by linarith) le_rfl

theorem ticketValue_le (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) (x : ℝ) :
    ticketValue D C r x ≤ max x 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine (integral_mono (ticket_integrand_integrable D hr C x) (integrable_const _)
    fun y => (ticket_integrand_bounds r x hr C y).2).trans ?_
  simp

/-- The ticket is worthless to a member with a value of at most `r`. -/
theorem ticketValue_eq_zero (D : ι → ValueDist) (C : Finset ι) {x : ℝ} (hx : x ≤ r) :
    ticketValue D C r x = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  exact max_eq_right (by linarith [le_topOr r (Finset.univ \ C) y])

/-- Above the reserve price the imputed value is strictly increasing in the value. -/
theorem ticketValue_strictMono (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) {x x' : ℝ}
    (hx' : r < x') (h : x < x') : ticketValue D C r x < ticketValue D C r x' := by
  refine integral_lt_of_measure_ne_zero (ticket_integrand_integrable D hr C x)
    (ticket_integrand_integrable D hr C x')
    (Filter.Eventually.of_forall fun _ => max_le_max (by linarith) le_rfl) fun h0 => ?_
  refine prior_box_ne_zero D (s := fun _ => Set.Iio x')
    (fun k => law_Iio_ne_zero (D k) (hr.trans_lt hx')) (measure_mono_null (fun y hy => ?_) h0)
  have h1 : topOr r (Finset.univ \ C) y < x' :=
    topOr_lt_iff.2 ⟨hx', fun k _ => hy k (Set.mem_univ k)⟩
  have h2 : max (x - topOr r (Finset.univ \ C) y) 0 < x' - topOr r (Finset.univ \ C) y :=
    max_lt (by linarith) (by linarith)
  exact h2.trans_le (le_max_left _ _)

/-- **p. 163** (Krishna): the ticket has a positive imputed value for a member with a value above
the reserve price. (For a value of at most `r` it is `0`, so the text's "each ring member" is not
quite right.) -/
theorem ticketValue_pos_iff (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) {x : ℝ} :
    0 < ticketValue D C r x ↔ r < x := by
  refine ⟨fun h => not_le.1 fun h' => h.ne' (ticketValue_eq_zero D C h'), fun h => ?_⟩
  rw [← ticketValue_eq_zero D C (le_refl r)]
  exact ticketValue_strictMono D C hr h h

/-- In an all-inclusive ring the ticket is worth `max {x - r, 0}`. -/
theorem ticketValue_univ (D : ι → ValueDist) (r x : ℝ) :
    ticketValue D Finset.univ r x = max (x - r) 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  simp [ticketValue, topOr_empty]

/-! ### Independence of members and outsiders -/

/-- The members' values and the outsiders' values are independent draws. -/
theorem measurePreserving_split (D : ι → ValueDist) (C : Finset ι) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ C))
      (Env.ofDists D).prior ((Measure.pi fun k : {k // k ∈ C} => (D k).law).prod
        (Measure.pi fun k : {k // k ∉ C} => (D k).law)) := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  convert measurePreserving_piEquivPiSubtypeProd (fun i => (D i).law) (· ∈ C)
  rfl

omit [DecidableEq ι] in
/-- A function of the members' values and a function of the outsiders' values are independent. -/
theorem integral_members_outsiders (D : ι → ValueDist) (C : Finset ι) {f g : (ι → ℝ) → ℝ}
    (hf : ∀ y y' : ι → ℝ, (∀ k ∈ C, y k = y' k) → f y = f y')
    (hg : ∀ y y' : ι → ℝ, (∀ k, k ∉ C → y k = y' k) → g y = g y') :
    ∫ y, f y * g y ∂(Env.ofDists D).prior =
      (∫ y, f y ∂(Env.ofDists D).prior) * ∫ y, g y ∂(Env.ofDists D).prior := by
  classical
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ C)
  have he := measurePreserving_split D C
  let f' : ({k // k ∈ C} → ℝ) → ℝ := fun a => f fun k => if h : k ∈ C then a ⟨k, h⟩ else 0
  let g' : ({k // k ∉ C} → ℝ) → ℝ := fun a => g fun k => if h : k ∈ C then 0 else a ⟨k, h⟩
  have hf' : ∀ y, f y = f' (e y).1 := fun y => hf _ _ fun k hk => by
    simp only [hk, ↓reduceDIte]; rfl
  have hg' : ∀ y, g y = g' (e y).2 := fun y => hg _ _ fun k hk => by
    simp only [hk, ↓reduceDIte]; rfl
  have key : ∀ (F : ({k // k ∈ C} → ℝ) → ℝ) (G : ({k // k ∉ C} → ℝ) → ℝ),
      ∫ y, F (e y).1 * G (e y).2 ∂(Env.ofDists D).prior =
        (∫ a, F a ∂(Measure.pi fun k : {k // k ∈ C} => (D k).law)) *
          ∫ a, G a ∂(Measure.pi fun k : {k // k ∉ C} => (D k).law) := fun F G => by
    rw [← integral_prod_mul]
    exact he.integral_comp' (g := fun p => F p.1 * G p.2)
  have h2 := key f' g'
  have h3 := key f' fun _ => 1
  have h4 := key (fun _ => 1) g'
  simp only [mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at h3 h4
  simp only [hf', hg']
  rw [h2, h3, h4]

/-! ### The market for the ticket -/

/-- The environment in which the ticket is allocated: the members' imputed values, with the laws
that they inherit from the values. Every nonnegative number is admitted as a type. -/
noncomputable def ticketEnv (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (hr : 0 ≤ r) :
    Env {k // k ∈ C} where
  lo _ := 0
  X _ := Set.Ici 0
  μ k := (D k).law.map (ticketValue D C r)
  prob k := by
    have := (D k).isProbabilityMeasure_law
    exact (Measure.isProbabilityMeasure_map_iff
      (ticketValue_mono D C hr).measurable.aemeasurable).2 inferInstance
  ordConnected _ := Set.ordConnected_Ici
  isLeast _ := isLeast_Ici
  carried k := (ae_map_iff (ticketValue_mono D C hr).measurable.aemeasurable
    measurableSet_Ici).2 (Filter.Eventually.of_forall fun x => ticketValue_nonneg D C r x)

/-- The members' imputed values at the values `y`. -/
noncomputable def imputed (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (y : ι → ℝ) :
    {k // k ∈ C} → ℝ := fun k => ticketValue D C r (y k)

theorem imputed_isProfile (D : ι → ValueDist) (hr : 0 ≤ r) (y : ι → ℝ) :
    (ticketEnv D C r hr).IsProfile (imputed D C r y) := fun k => ticketValue_nonneg D C r (y k)

theorem imputed_update (D : ι → ValueDist) (y : ι → ℝ) (i : {k // k ∈ C}) (z : ℝ) :
    imputed D C r (Function.update y i z) =
      Function.update (imputed D C r y) i (ticketValue D C r z) := by
  funext k
  by_cases h : k = i
  · subst h; simp [imputed]
  · have h' : (k : ι) ≠ i := fun e => h (Subtype.ext e)
    simp only [imputed, Function.update_of_ne h, Function.update_of_ne h']

theorem measurePreserving_imputed (D : ι → ValueDist) (hr : 0 ≤ r) :
    MeasurePreserving (imputed D C r) (Env.ofDists D).prior (ticketEnv D C r hr).prior := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have := (ticketEnv D C r hr).prob
  have he := measurePreserving_split D C
  have h2 := measurePreserving_fst.comp he
  have h3 := measurePreserving_pi (fun k : {k // k ∈ C} => (D k).law) (ticketEnv D C r hr).μ
    (f := fun _ => ticketValue D C r) fun k =>
      ⟨(ticketValue_mono D C hr).measurable, rfl⟩
  exact h3.comp h2

theorem ticketEnv_finiteMeans {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (C : Finset ι) (hr : 0 ≤ r) : (ticketEnv D C r hr).FiniteMeans := fun k => by
  refine (integrable_map_measure aestronglyMeasurable_id
    (ticketValue_mono D C hr).measurable.aemeasurable).2 ?_
  refine Integrable.mono' (hD k).abs (ticketValue_mono D C hr).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖ticketValue D C r x‖ ≤ |x|
  rw [Real.norm_eq_abs, abs_of_nonneg (ticketValue_nonneg D C r x)]
  exact (ticketValue_le D C hr x).trans (max_le (le_abs_self _) (abs_nonneg _))

/-- **p. 163** (Krishna): if the centre sells the ticket by a second-price auction, the member with
the highest imputed value pays the second-highest imputed value, and the centre never has a
deficit. (The surplus is positive iff two members have values above `r`.) -/
theorem claim_11_r_surplus (D : ι → ValueDist) (hr : 0 ≤ r) (h2 : ∃ i ∈ C, ∃ j ∈ C, i ≠ j)
    (y : ι → ℝ) :
    revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) =
        orderStat 2 (imputed D C r y) ∧
      0 ≤ revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) ∧
      ((∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ r < y i ∧ r < y j) ↔
        0 < revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y)) := by
  obtain ⟨i, hi, j, hj, hij⟩ := h2
  have : Nontrivial {k // k ∈ C} := ⟨⟨i, hi⟩, ⟨j, hj⟩, fun e => hij (congrArg Subtype.val e)⟩
  have hc : 2 ≤ Fintype.card {k // k ∈ C} := Fintype.one_lt_card
  have h1 : revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) =
      orderStat 2 (imputed D C r y) :=
    secondPrice_revenueAt _ fun k => ticketValue_nonneg D C r (y k)
  have h3 : 0 ≤ orderStat 2 (imputed D C r y) := by
    obtain ⟨k, hk⟩ := exists_orderStat_eq (k := 2) (by norm_num) hc (imputed D C r y)
    rw [hk]; exact ticketValue_nonneg D C r (y k)
  refine ⟨h1, h1 ▸ h3, ?_⟩
  rw [h1, ← not_le, orderStat_le_iff (by norm_num) hc, not_lt, Nat.succ_le_iff,
    Finset.one_lt_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, imputed, ticketValue_pos_iff D C hr]
  constructor
  · rintro ⟨a, ha, b, hb, hab, h4, h5⟩
    exact ⟨⟨a, ha⟩, h4, ⟨b, hb⟩, h5, fun e => hab (congrArg Subtype.val e)⟩
  · rintro ⟨a, h4, b, h5, hab⟩
    exact ⟨a, a.2, b, b.2, fun e => hab (Subtype.ext e), h4, h5⟩

/-! ### The game with the ticket -/

/-- The expected payoff of member `i` with value `x` who reports `z` to the centre and bids `b` at
the auction if he gets the ticket, when the other members report truthfully and the outsiders bid
their values. The ticket goes to member `i` with probability `K.Q w i` and he pays `K.M w i` to the
other members, where `w` are the imputed values of the reports. -/
noncomputable def ticketPayoff (D : ι → ValueDist) (C : Finset ι) (r : ℝ)
    (K : DirectMechanism {k // k ∈ C}) (i : {k // k ∈ C}) (x z b : ℝ) : ℝ :=
  ∫ y, (K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x -
    K.M (imputed D C r (Function.update y i z)) i) ∂(Env.ofDists D).prior

theorem expected_auction_payoff [Nontrivial ι] (D : ι → ValueDist) {i : ι}
    (hi : i ∈ C) (x b : ℝ) :
    Integrable (fun y => (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x)
        (Env.ofDists D).prior ∧
      ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x
        ∂(Env.ofDists D).prior ≤ ticketValue D C r x ∧
      ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x
        ∂(Env.ofDists D).prior = ticketValue D C r x := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hI : ∀ b, Integrable (fun y => (secondPrice ι r).payoff
      (ringBids r C i (Function.update y i b)) i x) (Env.ofDists D).prior := fun b => by
    refine Integrable.of_bound (C := |x| + (|r| + |b|)) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (((secondPrice_isMeasurable r).payoff i).comp (((measurable_ringBids r C i).comp
        measurable_update_left).prodMk measurable_const)).aestronglyMeasurable
    · have h := abs_secondPrice_payoff_le r (ringBids r C i (Function.update y i b)) i x
      rwa [ringBids_self, Function.update_self] at h
  have h1 : ∀ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x =
      max (x - topOr r (Finset.univ \ C) y) 0 := fun y => by
    have h := payoff_truthful r (ringBids r C i (Function.update y i x)) i
    rwa [ringBids_self, Function.update_self, claim_11_b_member hi,
      topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hi] at h
  have h2 : ∀ (y : ι → ℝ) (b : ℝ), ringBids r C i (Function.update y i b) =
      Function.update (ringBids r C i y) i b := fun y b => by
    funext j
    by_cases hj : j = i
    · subst hj; simp [ringBids]
    · simp only [ringBids, Function.update_of_ne hj]
  refine ⟨hI b, ?_, integral_congr_ae (Filter.Eventually.of_forall h1)⟩
  rw [ticketValue]
  simp only [← h1]
  refine integral_mono (hI b) (hI x) fun y => ?_
  change (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x ≤
    (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x
  rw [h2, h2]
  exact secondPrice_payoff_le_self r _ i x b

/-- The payoff in the game with the ticket is the payoff in the market for the ticket, with the
expected profit from the bid `b` in place of the imputed value. -/
theorem ticketPayoff_eq [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hK : K.IsRegular (ticketEnv D C r hr))
    (i : {k // k ∈ C}) (x z b : ℝ) :
    ticketPayoff D C r K i x z b = K.q (ticketEnv D C r hr) i (ticketValue D C r z) *
        ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x
          ∂(Env.ofDists D).prior - K.m (ticketEnv D C r hr) i (ticketValue D C r z) := by
  have hp := measurePreserving_imputed (C := C) D hr
  have hz : ticketValue D C r z ∈ (ticketEnv D C r hr).X i := ticketValue_nonneg D C r z
  have h1 := hp.integrable_comp_of_integrable (hK.allocInt i _ hz)
  have h2 := hp.integrable_comp_of_integrable (hK.payInt i _ hz)
  have h3 : ∫ y, K.Q (imputed D C r (Function.update y i z)) i ∂(Env.ofDists D).prior =
      K.q (ticketEnv D C r hr) i (ticketValue D C r z) := by
    simp only [imputed_update]
    have h := integral_map (μ := (Env.ofDists D).prior) hp.measurable.aemeasurable
      (f := fun w => K.Q (Function.update w i (ticketValue D C r z)) i)
      (by rw [hp.map_eq]; exact (hK.allocInt i _ hz).aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have h4 : ∫ y, K.M (imputed D C r (Function.update y i z)) i ∂(Env.ofDists D).prior =
      K.m (ticketEnv D C r hr) i (ticketValue D C r z) := by
    simp only [imputed_update]
    have h := integral_map (μ := (Env.ofDists D).prior) hp.measurable.aemeasurable
      (f := fun w => K.M (Function.update w i (ticketValue D C r z)) i)
      (by rw [hp.map_eq]; exact (hK.payInt i _ hz).aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have hf : ∀ y y' : ι → ℝ, (∀ k ∈ C, y k = y' k) →
      K.Q (imputed D C r (Function.update y i z)) i =
        K.Q (imputed D C r (Function.update y' i z)) i := fun y y' h => by
    have : imputed D C r y = imputed D C r y' := funext fun k => by
      simp only [imputed, h k k.2]
    rw [imputed_update, imputed_update, this]
  have hg : ∀ y y' : ι → ℝ, (∀ k, k ∉ C → y k = y' k) →
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x =
        (secondPrice ι r).payoff (ringBids r C i (Function.update y' i b)) i x :=
    fun y y' h => by
      have : ringBids r C i (Function.update y i b) = ringBids r C i (Function.update y' i b) := by
        funext j
        by_cases hj : j ∈ C
        · by_cases hji : j = i
          · rw [hji]; simp [ringBids]
          · rw [ringBids_of_ne hj hji, ringBids_of_ne hj hji]
        · have hji : j ≠ i := fun e => hj (e ▸ i.2)
          rw [ringBids_of_notMem hj, ringBids_of_notMem hj, Function.update_of_ne hji,
            Function.update_of_ne hji, h j hj]
      rw [this]
  have h5 := integral_members_outsiders D C hf hg
  have hA := (expected_auction_payoff (r := r) D i.2 x b).1
  have h6 : Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x)
      (Env.ofDists D).prior := by
    simp only [imputed_update]
    -- the auction profit is bounded
    refine h1.mul_bdd (c := |x| + (|r| + |b|)) hA.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have h := abs_secondPrice_payoff_le r (ringBids r C i (Function.update y i b)) i x
    rwa [ringBids_self, Function.update_self] at h
  rw [ticketPayoff, integral_sub h6 (by simp only [imputed_update]; exact h2), h5, h3, h4]

/-- When a member's value is above `r` and above the values of all other members, an efficient rule
gives him the ticket. -/
theorem ticket_to_highest (D : ι → ValueDist) (hr : 0 ≤ r) {Q : ({k // k ∈ C} → ℝ) → _ → ℝ}
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) Q) {y : ι → ℝ}
    {m : {k // k ∈ C}} (hm : r < y m) (hmax : ∀ k ∈ C, k ≠ m → y k < y m) :
    Q (imputed D C r y) m = 1 ∧ ∀ k, k ≠ m → Q (imputed D C r y) k = 0 :=
  claim_5_efficient_unique hQ (imputed_isProfile D hr y) ((ticketValue_pos_iff D C hr).2 hm)
    fun k hk => ticketValue_strictMono D C hr hm (hmax k k.2 fun e => hk (Subtype.ext e))

/-- With an efficient rule for the ticket the members' probabilities of getting the object are those
of the noncollusive auction, except perhaps at the value `r`. -/
theorem ticket_q_eq [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}}
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K.Q)
    (i : {k // k ∈ C}) {z : ℝ} (hz : z ≠ r) :
    ∀ᵐ y ∂(Env.ofDists D).prior, K.Q (imputed D C r (Function.update y i z)) i *
        winProb r (ringBids r C i (Function.update y i z)) i =
      (secondPriceDirect ι r).Q (Function.update y i z) i := by
  filter_upwards [ae_ne_value D z, ae_no_ties D] with y hy hy'
  set x := Function.update y i z with hx
  have hxi : x i = z := by simp [hx]
  have hne : ∀ j k, j ≠ k → x j ≠ x k := fun j k hjk => by
    by_cases hj : j = i
    · subst hj; rw [hxi, hx, Function.update_of_ne hjk.symm]; exact (hy k).symm
    · by_cases hk : k = i
      · subst hk; rw [hxi, hx, Function.update_of_ne hj]; exact hy j
      · rw [hx, Function.update_of_ne hj, Function.update_of_ne hk]; exact hy' j k hjk
  have hcoll := (collusive_of_no_tie (C := C) ⟨i, i.2⟩ r fun j hj => hne j i hj).1
  rw [← hcoll]
  change _ = ∑ k ∈ C, repChance C x k * winProb r (ringBids r C k x) i
  rw [Finset.sum_eq_single_of_mem (i : ι) i.2 fun k _ hk => by
    rw [winProb_of_lt_reserve (by rw [ringBids_of_ne i.2 hk.symm]; linarith), mul_zero]]
  by_cases hzr : z < r
  · rw [winProb_of_lt_reserve (by rwa [ringBids_self, hxi]), mul_zero, mul_zero]
  have hzr' : r < z := lt_of_le_of_ne (not_lt.1 hzr) hz.symm
  congr 1
  obtain ⟨m, hm⟩ := ringTop_nonempty ⟨(i : ι), i.2⟩ x
  obtain ⟨hmC, hmm⟩ := mem_ringTop.1 hm
  have hmax : ∀ k ∈ C, k ≠ m → x k < x m := fun k hk hkm => lt_of_le_of_ne (hmm k hk) (hne k m hkm)
  have hmr : r < x m := hzr'.trans_le (hxi ▸ hmm i i.2)
  have h1 := ticket_to_highest D hr hQ (m := ⟨m, hmC⟩) hmr hmax
  by_cases him : (i : ι) = m
  · have him' : i = ⟨m, hmC⟩ := Subtype.ext him
    rw [him', h1.1]
    exact (repChance_of_forall_lt hmC hmax).symm
  · rw [h1.2 i fun e => him (congrArg Subtype.val e), repChance_of_notMem fun h2 => ?_]
    exact absurd ((mem_ringTop.1 h2).2 m hmC) (not_le.2 (hmax i i.2 him))

/-- The payment in a second-price auction is at most the bid. -/
theorem abs_secondPrice_payment_le (hr : 0 ≤ r) (b : ι → ℝ) (i : ι) :
    |(secondPrice ι r).payment b i| ≤ |b i| := by
  have h : 0 ≤ (secondPrice ι r).payment b i ∧
      (secondPrice ι r).payment b i ≤ winProb r b i * b i := secondPriceDirect_M_mem hr b i
  rw [abs_of_nonneg h.1]
  refine h.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)

/-- The expected quantities of a member who reports and bids `z` exist. -/
theorem ticket_integrable [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hreg : K.IsRegular (ticketEnv D C r hr))
    (i : {k // k ∈ C}) (z : ℝ) :
    Integrable (fun y => K.M (imputed D C r (Function.update y i z)) i) (Env.ofDists D).prior ∧
      Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
        winProb r (ringBids r C i (Function.update y i z)) i) (Env.ofDists D).prior ∧
      Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
        (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i)
        (Env.ofDists D).prior := by
  have hp := measurePreserving_imputed (C := C) D hr
  have hz : ticketValue D C r z ∈ (ticketEnv D C r hr).X i := ticketValue_nonneg D C r z
  have h1 := hp.integrable_comp_of_integrable (hreg.allocInt i _ hz)
  have h2 := hp.integrable_comp_of_integrable (hreg.payInt i _ hz)
  have hmeas : Measurable fun y : ι → ℝ => ringBids r C i (Function.update y i z) :=
    (measurable_ringBids r C i).comp measurable_update_left
  have h3 : Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i)
      (Env.ofDists D).prior := by simp only [imputed_update]; exact h1
  have h4 : Measurable fun y : ι → ℝ => winProb r (ringBids r C i (Function.update y i z)) i := by
    have h := (measurable_winProb r (i : ι)).comp hmeas
    exact h
  have h5 : Measurable fun y : ι → ℝ =>
      (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i :=
    ((secondPrice_isMeasurable r).payment (i : ι)).comp hmeas
  have h6 : ∀ y : ι → ℝ, ‖winProb r (ringBids r C i (Function.update y i z)) i‖ ≤ 1 :=
    fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _
  have h7 : ∀ y : ι → ℝ,
      ‖(secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i‖ ≤ |z| := fun y => by
    have h := abs_secondPrice_payment_le hr (ringBids r C i (Function.update y i z)) i
    rwa [ringBids_self, Function.update_self] at h
  refine ⟨by simp only [imputed_update]; exact h2,
    h3.mul_bdd h4.aestronglyMeasurable (Filter.Eventually.of_forall h6),
    h3.mul_bdd h5.aestronglyMeasurable (Filter.Eventually.of_forall h7)⟩

/-- The payoff from the report `z` followed by the bid `z` is linear in the value, with the same
slope as in the noncollusive auction, except perhaps for `z = r`. -/
theorem ticketPayoff_linear [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hreg : K.IsRegular (ticketEnv D C r hr))
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K.Q)
    (i : {k // k ∈ C}) : ∃ q m : ℝ → ℝ,
      (∀ x z, ticketPayoff D C r K i x z z = q z * x - m z) ∧
      ∀ z, z ≠ r → q z = (secondPriceDirect ι r).q (Env.ofDists D) i z := by
  refine ⟨fun z => ∫ y, K.Q (imputed D C r (Function.update y i z)) i *
      winProb r (ringBids r C i (Function.update y i z)) i ∂(Env.ofDists D).prior,
    fun z => ∫ y, (K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i +
        K.M (imputed D C r (Function.update y i z)) i) ∂(Env.ofDists D).prior,
    fun x z => ?_, fun z hz => integral_congr_ae (ticket_q_eq D hr hQ i hz)⟩
  obtain ⟨hM, hq, hm⟩ := ticket_integrable D hr hreg i z
  have hres : (secondPrice ι r).reserve = r := rfl
  have h2 := integral_sub (hq.mul_const x) (hm.add hM)
  rw [integral_mul_const] at h2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h2
  simp only [Format.payoff_eq, hres, Pi.add_apply]
  ring

/-- **p. 163** (Krishna): efficient collusion without outside financing. For every ring `C`, with
asymmetric values that have finite means and any reserve price `r ≥ 0`, there are a rule for the
ticket and payments among the members, depending on the reported values through the imputed values,
such that

* *balanced budget*: the payments add up to zero at every profile of reports;
* *efficient*: if the highest value in the ring is above `r` and unique, that member gets the
  ticket;
* *incentive compatible*: for a member with value `x`, reporting `x` and bidding `x` at the auction
  is optimal among all reports `z` and bids `b`;
* *individually rational*: the expected payoff is nonnegative and at least the noncollusive one, at
  every value.

Proposition 5.6 is applied to the imputed values. -/
theorem claim_11_r [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ K : DirectMechanism {k // k ∈ C},
      IsBalancedMechanism (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K ∧
      (∀ y, ∑ i, K.M (imputed D C r y) i = 0) ∧
      (∀ (y : ι → ℝ) (m : {k // k ∈ C}), r < y m → (∀ k ∈ C, k ≠ m → y k < y m) →
        K.Q (imputed D C r y) m = 1) ∧
      (∀ (i : {k // k ∈ C}) (x z b : ℝ),
        ticketPayoff D C r K i x z b ≤ ticketPayoff D C r K i x x x) ∧
      ∀ i : {k // k ∈ C}, ∀ x ∈ closedSupport (D i).ω, 0 ≤ ticketPayoff D C r K i x x x ∧
        (secondPriceDirect ι r).payoff (Env.ofDists D) i x ≤ ticketPayoff D C r K i x x x := by
  have : Nonempty {k // k ∈ C} := hC.to_subtype
  obtain ⟨K, hK⟩ := claim_5_auction_balanced (E := ticketEnv D C r hr)
    (ticketEnv_finiteMeans hD C hr) fun _ => rfl
  have hreg := hK.regular
  have hv : ∀ x, ticketValue D C r x ∈ Set.Ici (0 : ℝ) := ticketValue_nonneg D C r
  -- the payoff of an honest member is his payoff in the market for the ticket
  have hU : ∀ i x, ticketPayoff D C r K i x x x =
      K.payoff (ticketEnv D C r hr) i (ticketValue D C r x) := fun i x => by
    rw [ticketPayoff_eq D hr hreg, (expected_auction_payoff (r := r) D i.2 x x).2.2,
      DirectMechanism.payoff_eq hreg (hv x)]
  have hIC : ∀ i x z b, ticketPayoff D C r K i x z b ≤ ticketPayoff D C r K i x x x :=
    fun i x z b => by
      have h1 := hK.ic i _ (hv x) _ (hv z)
      rw [DirectMechanism.equation_5_3 hreg _ (hv z)] at h1
      rw [hU, ticketPayoff_eq D hr hreg]
      have h2 : 0 ≤ K.q (ticketEnv D C r hr) i (ticketValue D C r z) :=
        DirectMechanism.q_nonneg (fun w hw => (hK.efficient.mem w hw).1 i) (hv z)
      have h3 := mul_le_mul_of_nonneg_left (expected_auction_payoff (r := r) D i.2 x b).2.1 h2
      linarith
  refine ⟨K, hK, fun y => hK.balanced _ (imputed_isProfile D hr y),
    fun y m hm hmax => (ticket_to_highest D hr hK.efficient hm hmax).1, hIC, fun i x hx => ?_⟩
  have h0 : ∀ x, 0 ≤ ticketPayoff D C r K i x x x := fun x => by
    rw [hU]; exact hK.ir i _ (hv x)
  refine ⟨h0 x, ?_⟩
  -- comparison with the noncollusive auction by the payoff formula (5.7)
  obtain ⟨q, m, hW, hqq⟩ := ticketPayoff_linear D hr hreg hK.efficient i
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have hxE : x ∈ (Env.ofDists D).X i := hx
  have h0E : (0 : ℝ) ∈ (Env.ofDists D).X i := (Env.ofDists D).lo_mem i
  have hsub := (Env.ofDists D).Icc_subset h0E hxE
  have hlin : MWG.MechanismDesign.LinearIC q (fun z => -m z) 0 x := fun a _ z _ => by
    have h1 := hIC i a z z
    rw [hW, hW] at h1
    linarith
  have h1 := (MWG.MechanismDesign.linearIC_iff.1 hlin).2 x ⟨hx.1, le_rfl⟩
  have h2 := DirectMechanism.equation_5_7 hadm.regular hadm.ic hxE
  have h3 : ∫ t in (0 : ℝ)..x, q t =
      ∫ t in (0 : ℝ)..x, (secondPriceDirect ι r).q (Env.ofDists D) i t := by
    refine intervalIntegral.integral_congr_ae ?_
    exact (Measure.ae_ne volume r).mono fun t ht _ => hqq t ht
  have h4 : (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 = 0 :=
    noncollusive_payoff_zero hr D i
  change _ = (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 + ∫ t in (0 : ℝ)..x, _ at h2
  have h5 := h0 0
  rw [hW] at h5 ⊢
  rw [h2, h4, ← h3]
  linarith

/-! ### Truth-telling is not dominant -/

/-- **p. 163** (Krishna): the balanced budget mechanism of Proposition 5.6 is incentive compatible,
but truth-telling is not a dominant strategy. The mechanism that the proof constructs has the AGV
payments (5.23) minus constants `d_i`. Take two bidders with values uniform on `[0, 1]`, both in the
ring, and no reserve price, so that the imputed value of the ticket is the value itself. If the
second member reports `1`, a member with value `1/2` does better by reporting `0` than by telling
the truth. -/
theorem claim_11_s (d : Fin 2 → ℝ) :
    (∀ x, 0 ≤ x → ticketValue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ 0 x =
        x) ∧
      (winProb 0 (Function.update ![0, 1] 0 (1 / 2)) (0 : Fin 2)) * (1 / 2) -
          ((agv uniformPair fun x i => winProb 0 x i).M
            (Function.update ![0, 1] 0 (1 / 2)) 0 - d 0) <
        (winProb 0 (Function.update ![0, 1] 0 0) (0 : Fin 2)) * (1 / 2) -
          ((agv uniformPair fun x i => winProb 0 x i).M (Function.update ![0, 1] 0 0) 0 - d 0) := by
  refine ⟨fun x hx => by rw [ticketValue_univ, sub_zero, max_eq_left hx], ?_⟩
  -- the expected welfare of the other member
  have hex : ∀ z ∈ Set.Ico (0 : ℝ) 1, expOthers uniformPair (fun x i => winProb 0 x i) 0 z =
      (1 - z ^ 2) / 2 := fun z hz => by
    have h1 := (integral_pick (0 : Fin 2) (z := z) (w := z) ⟨hz.1, hz.2.le⟩
      (fun t _ => Iff.rfl) 0 0 0 1).2
    have h2 : expOthers uniformPair (fun x i => winProb 0 x i) 0 z =
        ∫ y, (pick (Function.update y (0 : Fin 2) z) 0 * (0 + 0 * y (Fin.rev 0)) +
          (1 - pick (Function.update y (0 : Fin 2) z) 0) * (0 + 1 * y (Fin.rev 0)))
          ∂uniformPair.prior := by
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_value (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) z,
        ae_open_values fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos] with y hy h0
      have hrev : (Fin.rev 0 : Fin 2) = 1 := rfl
      have h3 : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
      have h4 : Function.update y 0 z 1 = y 1 := Function.update_of_ne (by simp) _ _
      simp only [welfareOthers, h3, Finset.sum_singleton, h4, pick, hrev, Function.update_self]
      rcases lt_or_gt_of_ne (hy 1) with h | h
      · rw [winProb_of_lt (j := 0) (by rw [h4, Function.update_self]; exact h)]
        simp only [h, ↓reduceIte]; ring
      · rw [winProb_of_forall_lt (by rw [h4]; exact (h0 1).1.le) fun j hj => by
          have : j = 0 := by omega
          rw [this, h4, Function.update_self]; exact h]
        simp only [h, not_lt.2 h.le, ↓reduceIte]; ring
    rw [h2, h1]; ring
  have hw : ∀ z : ℝ, z < 1 → winProb 0 (Function.update ![0, 1] 0 z) (0 : Fin 2) = 0 :=
    fun z hz => winProb_of_lt (j := 1) (by simpa using hz)
  rw [hw _ (by norm_num), hw _ (by norm_num), agv_M_update, agv_M_update,
    hex _ (by norm_num), hex _ (by norm_num)]
  norm_num

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The seller's revenue when there is a ring

Krishna, *Auction Theory*, §11.1.2 (pp. 163-165).

* `ringPrice`: the second-highest `Z^I` of `Y_1^I` and the outsiders' values, (11.3).
  `claim_11_t`: if the highest value is at least `r`, the seller gets `max {Z^I, r}`.
* `ringPriceCdf`: the distribution function `H^I` in closed form; `topCdf`: `G = ∏ F_j`.
* `claim_11_u`: the expected selling price `r (H^I(r) - G(r)) + ∫_r z dH^I(z)`, and
  `ringRevenue_eq`, a second form without a Stieltjes integral. `claim_11_u_density` has the density
  `h^I`, which exists unless the ring is all-inclusive.
* `equation_11_4`: the first-order condition.
* `claim_11_v`: with no ring and symmetric bidders the seller's problem is that of Chapter 2.
* `claim_11_w`: the comparison of `Z^J` and `Z^I` after (11.5).
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The price -/

/-- **(11.3)** (Krishna, p. 164): `Z^I`, the second-highest of the ring's highest value `Y_1^I` and
the values of the outsiders. In an all-inclusive ring there is only one number, and then `Z^I = 0`.
-/
noncomputable def ringPrice (C : Finset ι) (x : ι → ℝ) : ℝ :=
  orderStat 2 fun o : Option {j // j ∉ C} => o.elim (topOr 0 C x) fun j => x j

theorem measurable_ringPrice (C : Finset ι) : Measurable (ringPrice C) := by
  refine (measurable_orderStat 2).comp (measurable_pi_iff.2 fun o => ?_)
  cases o with
  | none => exact measurable_topOr 0 C
  | some j => exact measurable_pi_apply _

theorem ringPrice_univ (x : ι → ℝ) : ringPrice Finset.univ x = 0 := by
  have : IsEmpty {j : ι // j ∉ Finset.univ} := ⟨fun j => j.2 (Finset.mem_univ _)⟩
  have h : ∀ y : ℝ, (Finset.univ.filter fun o : Option {j : ι // j ∉ Finset.univ} =>
      y < o.elim (topOr 0 Finset.univ x) fun j => x j).card < 2 := fun y =>
    (Finset.card_le_univ _).trans_lt (by simp)
  simp only [ringPrice, orderStat, h, Set.ofPred_true, Real.sInf_univ]

/-- `Z^I ≤ t` iff no outsider's value exceeds `t`, or only one bidder's value does, an
outsider's. -/
theorem ringPrice_le_iff {x : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ringPrice C x ≤ t ↔ (∀ j, j ∉ C → x j ≤ t) ∨ ∃ j, j ∉ C ∧ ∀ k, k ≠ j → x k ≤ t := by
  by_cases hC : ∃ j, j ∉ C
  · obtain ⟨j₀, hj₀⟩ := hC
    have hc : 2 ≤ Fintype.card (Option {j // j ∉ C}) := by
      rw [Fintype.card_option]
      have : 0 < Fintype.card {j // j ∉ C} := Fintype.card_pos_iff.2 ⟨⟨j₀, hj₀⟩⟩
      omega
    rw [ringPrice, orderStat_le_iff (by norm_num) hc, Nat.lt_succ_iff, Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨⟨j, hj, hjt⟩, h2⟩ := hn
      obtain ⟨k, hkj, hkt⟩ := h2 j hj
      by_cases hk : k ∈ C
      · have := h none (hkt.trans_le (le_topOr_of_mem hk)) (some ⟨j, hj⟩) hjt
        cases this
      · have := h (some ⟨k, hk⟩) hkt (some ⟨j, hj⟩) hjt
        exact hkj (congrArg Subtype.val (Option.some.inj this))
    · rintro (h | ⟨j, hj, h⟩)
      · have h1 : ∀ o : Option {j // j ∉ C}, (t < o.elim (topOr 0 C x) fun j => x j) →
            o = none := fun o ho => by
          cases o with
          | none => rfl
          | some j => exact absurd ho (not_lt.2 (h j j.2))
        exact fun a ha b hb => (h1 a ha).trans (h1 b hb).symm
      · have h1 : ∀ o : Option {j // j ∉ C}, (t < o.elim (topOr 0 C x) fun j => x j) →
            o = some ⟨j, hj⟩ := fun o ho => by
          cases o with
          | none =>
            exact absurd ho (not_lt.2 (topOr_le_iff.2 ⟨ht, fun k hk => h k fun e => hj (e ▸ hk)⟩))
          | some k =>
            by_cases hkj : (k : ι) = j
            · exact congrArg some (Subtype.ext hkj)
            · exact absurd ho (not_lt.2 (h k hkj))
        exact fun a ha b hb => (h1 a ha).trans (h1 b hb).symm
  · push Not at hC
    have : C = Finset.univ := Finset.eq_univ_iff_forall.2 hC
    subst this
    rw [ringPrice_univ]
    simp [ht]

/-- `Z^I` is one of the bidders' values, unless the ring is all-inclusive. -/
theorem exists_ringPrice_eq (hC : C.Nonempty) (hU : ∃ j, j ∉ C) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ i, ringPrice C x = x i := by
  obtain ⟨j₀, hj₀⟩ := hU
  have hc : 2 ≤ Fintype.card (Option {j // j ∉ C}) := by
    rw [Fintype.card_option]
    have : 0 < Fintype.card {j // j ∉ C} := Fintype.card_pos_iff.2 ⟨⟨j₀, hj₀⟩⟩
    omega
  obtain ⟨o, ho⟩ := exists_orderStat_eq (k := 2) (by norm_num) hc
    fun o : Option {j // j ∉ C} => o.elim (topOr 0 C x) fun j => x j
  change ringPrice C x = _ at ho
  cases o with
  | none =>
    obtain ⟨k, hk⟩ := ringTop_nonempty hC x
    exact ⟨k, by rw [ho]; change topOr 0 C x = _; rw [topOr_ring hk, max_eq_left (hx k)]⟩
  | some j => exact ⟨j, ho⟩

theorem ringPrice_nonneg (hC : C.Nonempty) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ringPrice C x := by
  by_cases hU : ∃ j, j ∉ C
  · obtain ⟨i, hi⟩ := exists_ringPrice_eq hC hU hx
    rw [hi]; exact hx i
  · push Not at hU
    rw [Finset.eq_univ_iff_forall.2 hU, ringPrice_univ]

/-- **p. 164** (Krishna): the object is sold iff the highest value `Y_1^N` is at least `r`, and then
the seller receives `max {Z^I, r}`. This holds at every profile of nonnegative values, ties
included. -/
theorem claim_11_t [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) :
    revenueAt (collusive C r) x = if ∃ i, r ≤ x i then max r (ringPrice C x) else 0 := by
  have hw : ∑ i, (collusive C r).Q x i * x i = if ∃ i, r ≤ x i then orderStat 1 x else 0 :=
    (welfare_collusive hC r x).trans (welfare_secondPriceDirect r x)
  have hp : ∑ i, profitAt (collusive C r) x i =
      max (topOr r C x - topOr r (Finset.univ \ C) x) 0 +
        ∑ j ∈ Finset.univ \ C, max (x j - topOr r (Finset.univ.erase j) x) 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C), claim_11_d_ring_profit hC, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [claim_11_c_profit hC (Finset.mem_sdiff.1 hj).2, profitAt_secondPriceDirect]
  rw [revenueAt_eq, hw, hp]
  set A := topOr r C x with hA
  set B := topOr r (Finset.univ \ C) x with hB
  split_ifs with h
  · obtain ⟨m, hm⟩ := ringTop_nonempty (Finset.univ_nonempty (α := ι)) x
    have hmax : ∀ k, x k ≤ x m := fun k => (mem_ringTop.1 hm).2 k (Finset.mem_univ k)
    have hmr : r ≤ x m := by obtain ⟨i, hi⟩ := h; exact hi.trans (hmax i)
    rw [orderStat_one_eq_of_forall_le hmax]
    have h0 : 0 ≤ max r (ringPrice C x) := hr.trans (le_max_left _ _)
    have hAm : A ≤ x m := topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
    have hBm : B ≤ x m := topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
    by_cases hAB : B ≤ A
    · -- the ring has the highest value
      have h1 : ∀ j ∈ Finset.univ \ C, max (x j - topOr r (Finset.univ.erase j) x) 0 = 0 :=
        fun j hj => max_eq_right (by
          have h2 : x j ≤ B := le_topOr_of_mem hj
          have h3 : A ≤ topOr r (Finset.univ.erase j) x := topOr_mono (fun k hk =>
            Finset.mem_erase.2 ⟨fun e : k = j => (Finset.mem_sdiff.1 hj).2 (e ▸ hk),
              Finset.mem_univ k⟩) x
          linarith)
      have h4 : A = x m := by
        refine le_antisymm hAm ?_
        by_cases hmC : m ∈ C
        · exact le_topOr_of_mem hmC
        · exact (le_topOr_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ m, hmC⟩)).trans hAB
      rw [Finset.sum_eq_zero h1, max_eq_left (by linarith), h4]
      have h5 : B = max r (ringPrice C x) := by
        refine eq_of_forall_ge_iff fun t => ?_
        by_cases ht : r ≤ t
        · rw [hB, topOr_le_iff, max_le_iff, ringPrice_le_iff (hr.trans ht)]
          refine and_congr_right fun _ => ⟨fun h => Or.inl fun j hj =>
            h j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩), ?_⟩
          rintro (h | ⟨j, hj, h⟩)
          · exact fun j hj => h j (Finset.mem_sdiff.1 hj).2
          · have h6 : A ≤ t := topOr_le_iff.2 ⟨ht, fun k hk => h k fun e => hj (e ▸ hk)⟩
            exact fun k hk => (le_topOr_of_mem hk).trans (hAB.trans h6)
        · exact ⟨fun h => absurd ((le_topOr r _ x).trans h) ht,
            fun h => absurd ((le_max_left _ _).trans h) ht⟩
      linarith
    · -- an outsider has the highest value
      push Not at hAB
      have hmC : m ∉ C := fun hmC => absurd (hBm.trans (le_topOr_of_mem hmC)) (not_le.2 hAB)
      have h1 : ∀ j ∈ Finset.univ \ C, j ≠ m →
          max (x j - topOr r (Finset.univ.erase j) x) 0 = 0 := fun j _ hj =>
        max_eq_right (by
          have h2 : x m ≤ topOr r (Finset.univ.erase j) x :=
            le_topOr_of_mem (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ m⟩)
          linarith [hmax j])
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_sdiff.2 ⟨Finset.mem_univ m, hmC⟩) h1,
        max_eq_right (by linarith)]
      have h3 : topOr r (Finset.univ.erase m) x ≤ x m :=
        topOr_le_iff.2 ⟨hmr, fun k _ => hmax k⟩
      rw [max_eq_left (by linarith)]
      have h5 : topOr r (Finset.univ.erase m) x = max r (ringPrice C x) := by
        refine eq_of_forall_ge_iff fun t => ?_
        by_cases ht : r ≤ t
        · rw [topOr_le_iff, max_le_iff, ringPrice_le_iff (hr.trans ht)]
          refine and_congr_right fun _ => ⟨fun h => Or.inr ⟨m, hmC, fun k hk =>
            h k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)⟩, ?_⟩
          rintro (h | ⟨j, hj, h⟩) k hk
          · exact (hmax k).trans (h m hmC)
          · by_cases hjm : j = m
            · exact h k (hjm ▸ (Finset.mem_erase.1 hk).1)
            · exact (hmax k).trans (h m fun e => hjm e.symm)
        · exact ⟨fun h => absurd ((le_topOr r _ x).trans h) ht,
            fun h => absurd ((le_max_left _ _).trans h) ht⟩
      linarith
  · push Not at h
    have h1 : A = r := le_antisymm (topOr_le_iff.2 ⟨le_rfl, fun k _ => (h k).le⟩) (le_topOr _ _ _)
    have h2 : r ≤ B := le_topOr _ _ _
    rw [h1, max_eq_right (by linarith), Finset.sum_eq_zero fun j _ => max_eq_right (by
      linarith [h j, le_topOr r (Finset.univ.erase j) x])]
    ring

/-! ### The distribution functions -/

/-- Krishna, p. 164: `G(y) = ∏_j F_j(y)`, the distribution function of the highest value `Y_1^N`. -/
noncomputable def topCdf (D : ι → ValueDist) (t : ℝ) : ℝ := ∏ j, (D j).F t

/-- The distribution function `H^I` of `Z^I` (Krishna, p. 164), for `t ≥ 0`: either no outsider's
value exceeds `t`, or exactly one bidder's value does, and that bidder is an outsider. -/
noncomputable def ringPriceCdf (D : ι → ValueDist) (C : Finset ι) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ \ C, (D j).F t +
    ∑ j ∈ Finset.univ \ C, (1 - (D j).F t) * ∏ k ∈ Finset.univ.erase j, (D k).F t

omit [DecidableEq ι] in
/-- The probability of a box. -/
theorem prior_real_box (D : ι → ValueDist) (s : ι → Set ℝ) :
    (Env.ofDists D).prior.real (Set.univ.pi s) = ∏ i, (D i).law.real (s i) := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  change (Measure.pi fun i => (D i).law).real _ = _
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

omit [DecidableEq ι] in
theorem topCdf_eq (D : ι → ValueDist) (t : ℝ) :
    (Env.ofDists D).prior.real {x | ∀ i, x i ≤ t} = topCdf D t := by
  have h : {x : ι → ℝ | ∀ i, x i ≤ t} = Set.univ.pi fun _ => Set.Iic t := by
    ext x; simp only [Set.mem_univ_pi]; rfl
  rw [h, prior_real_box, topCdf]
  exact Finset.prod_congr rfl fun i _ => ((D i).F_eq_measureReal t).symm

/-- `H^I` is the distribution function of `Z^I`. -/
theorem ringPriceCdf_eq (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Env.ofDists D).prior.real {x | ringPrice C x ≤ t} = ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  let S : ι → Set (ι → ℝ) := fun j =>
    Set.univ.pi (Function.update (fun _ => Set.Iic t) j (Set.Ioi t))
  let T : Set (ι → ℝ) := Set.univ.pi fun j => if j ∈ C then Set.univ else Set.Iic t
  have hS : ∀ j x, x ∈ S j ↔ t < x j ∧ ∀ k, k ≠ j → x k ≤ t := fun j x => by
    simp only [S, Set.mem_univ_pi]
    refine ⟨fun h => ⟨by simpa using h j, fun k hk => by simpa [hk] using h k⟩, fun h k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using h.1
    · simpa [hk] using h.2 k hk
  have hT : ∀ x, x ∈ T ↔ ∀ j, j ∉ C → x j ≤ t := fun x => by
    simp only [T, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ C <;> simp [hj]
  have h1 : {x | ringPrice C x ≤ t} = T ∪ ⋃ j ∈ Finset.univ \ C, S j := by
    ext x
    change ringPrice C x ≤ t ↔ _
    rw [ringPrice_le_iff ht, Set.mem_union, hT]
    simp only [Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, hS, exists_prop]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inl h
      · by_cases hjt : x j ≤ t
        · exact Or.inl fun k _ => if e : k = j then e ▸ hjt else h k e
        · exact Or.inr ⟨j, hj, not_le.1 hjt, h⟩
    · rintro (h | ⟨j, hj, -, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩
  have hSm : ∀ j, MeasurableSet (S j) := fun j => MeasurableSet.univ_pi fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h2 : Disjoint T (⋃ j ∈ Finset.univ \ C, S j) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_iUnion, exists_prop] at hx'
    obtain ⟨j, hj, hxj⟩ := hx'
    exact absurd ((hT x).1 hx j (Finset.mem_sdiff.1 hj).2) (not_le.2 ((hS j x).1 hxj).1)
  have h3 : (↑(Finset.univ \ C) : Set ι).PairwiseDisjoint S := fun i _ j _ hij => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact absurd (((hS j x).1 hx').2 i hij) (not_le.2 ((hS i x).1 hx).1)
  rw [h1, measureReal_union h2 (Finset.measurableSet_biUnion _ fun j _ => hSm j)
    (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset h3 (fun j _ => hSm j) fun j _ => measure_ne_top _ _, ringPriceCdf]
  congr 1
  · rw [prior_real_box, ← Finset.prod_sdiff (Finset.subset_univ C)]
    rw [Finset.prod_eq_one (s := C) fun j hj => ?_, mul_one]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [(Finset.mem_sdiff.1 hj).2, ↓reduceIte, (D j).F_eq_measureReal]
    · have := (D j).isProbabilityMeasure_law
      simp [hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [prior_real_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [(D j).law_real_Ioi]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hk).1, (D k).F_eq_measureReal]

omit [DecidableEq ι] in
theorem topCdf_nonneg (D : ι → ValueDist) (t : ℝ) : 0 ≤ topCdf D t :=
  Finset.prod_nonneg fun j _ => (D j).F_nonneg t

omit [DecidableEq ι] in
theorem topCdf_le_one (D : ι → ValueDist) (t : ℝ) : topCdf D t ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => (D j).F_nonneg t) fun j _ => (D j).F_le_one t

omit [DecidableEq ι] in
theorem topCdf_continuous (D : ι → ValueDist) : Continuous (topCdf D) :=
  continuous_finsetProd _ fun j _ => (D j).F_continuous

theorem ringPriceCdf_continuous (D : ι → ValueDist) (C : Finset ι) :
    Continuous (ringPriceCdf D C) :=
  (continuous_finsetProd _ fun j _ => (D j).F_continuous).add
    (continuous_finsetSum _ fun j _ => (continuous_const.sub (D j).F_continuous).mul
      (continuous_finsetProd _ fun k _ => (D k).F_continuous))

theorem ringPriceCdf_le_one (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf D C t ≤ 1 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  rw [← ringPriceCdf_eq D C ht]
  exact measureReal_le_one

theorem topCdf_le_ringPriceCdf (D : ι → ValueDist) (C : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    topCdf D t ≤ ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  rw [← ringPriceCdf_eq D C ht, ← topCdf_eq]
  exact measureReal_mono fun x hx => (ringPrice_le_iff ht).2 (Or.inl fun j _ => hx j)

/-- With an all-inclusive ring `Z^I = 0`, so that `H^I = 1`. -/
theorem ringPriceCdf_univ (D : ι → ValueDist) (t : ℝ) : ringPriceCdf D Finset.univ t = 1 := by
  simp [ringPriceCdf]

/-! ### The expected selling price -/

/-- The seller's expected revenue as a function of the reserve price when there is a ring `C`. -/
noncomputable def ringRevenue (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : ℝ :=
  (collusive C r).revenue (Env.ofDists D)

theorem ringRevenue_eq_integral (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = ∫ x, revenueAt (collusive C r) x ∂(Env.ofDists D).prior ∧
      Integrable (revenueAt (collusive C r)) (Env.ofDists D).prior :=
  ⟨DirectMechanism.revenue_eq_integral_sum fun i => collusive_M_integrable hC hr hD i,
    integrable_finsetSum _ fun i _ => collusive_M_integrable hC hr hD i⟩

theorem ringPrice_integrable (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Integrable (ringPrice C) (Env.ofDists D).prior := by
  have h1 : ∀ i, Integrable (fun x : ι → ℝ => |x i|) (Env.ofDists D).prior := fun i => by
    have := (Env.ofDists D).prob
    exact ((measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable (hD i)).abs
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => h1 i)
    (measurable_ringPrice C).aestronglyMeasurable ?_
  filter_upwards [ae_open_values D] with x hx
  have h0 : ∀ i, 0 ≤ x i := fun i => (hx i).1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (ringPrice_nonneg hC h0)]
  refine (ringPrice_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 (Or.inl fun j _ => ?_)
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

/-- **p. 164** (Krishna): the expected selling price is `r (H^I(r) - G(r)) + ∫_r^ω z dH^I(z)`. The
first term comes from the sales at the reserve price, the second one from the sales at a price above
it. The integral is here with respect to the law of `Z^I`. -/
theorem claim_11_u [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = r * (ringPriceCdf D C r - topCdf D r) +
      ∫ z in Set.Ioi r, z ∂((Env.ofDists D).prior.map (ringPrice C)) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  have hA : MeasurableSet {x : ι → ℝ | ringPrice C x ≤ r} := hm measurableSet_Iic
  have hB : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ r} := by
    have h : {x : ι → ℝ | ∀ i, x i ≤ r} = Set.univ.pi fun _ => Set.Iic r := by
      ext x; simp only [Set.mem_univ_pi]; rfl
    rw [h]; exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have hE : MeasurableSet {x : ι → ℝ | r < ringPrice C x} := hm measurableSet_Ioi
  have h1 : revenueAt (collusive C r) =ᵐ[(Env.ofDists D).prior] fun x =>
      {x : ι → ℝ | ringPrice C x ≤ r}.indicator (fun _ => r) x -
        {x : ι → ℝ | ∀ i, x i ≤ r}.indicator (fun _ => r) x +
          {x : ι → ℝ | r < ringPrice C x}.indicator (ringPrice C) x := by
    filter_upwards [ae_ne_value D r] with x hx
    rw [claim_11_t hC hr]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have h2 : (∃ i, r ≤ x i) ↔ ¬ ∀ i, x i ≤ r := by
      push Not
      exact exists_congr fun i => ⟨fun h => lt_of_le_of_ne h (hx i).symm, le_of_lt⟩
    have h3 : (∀ i, x i ≤ r) → ringPrice C x ≤ r := fun h =>
      (ringPrice_le_iff hr).2 (Or.inl fun j _ => h j)
    by_cases h4 : ∀ i, x i ≤ r
    · have h5 := h3 h4
      simp only [h2, h4, h5, not_lt.2 h5, implies_true, not_true_eq_false, ↓reduceIte]
      ring
    · by_cases h5 : ringPrice C x ≤ r
      · simp only [h2, h4, h5, not_lt.2 h5, not_false_eq_true, ↓reduceIte, max_eq_left h5]
        ring
      · simp only [h2, h4, h5, not_le.1 h5, not_false_eq_true, ↓reduceIte,
          max_eq_right (not_le.1 h5).le]
        ring
  have i1 := (integrable_const (μ := (Env.ofDists D).prior) r).indicator hA
  have i2 := (integrable_const (μ := (Env.ofDists D).prior) r).indicator hB
  have i3 := (ringPrice_integrable hC hD).indicator hE
  have j1 := integral_add (i1.sub i2) i3
  simp only [Pi.sub_apply] at j1
  rw [(ringRevenue_eq_integral hC hr hD).1, integral_congr_ae h1, j1,
    integral_sub i1 i2, integral_indicator hA, integral_indicator hB, integral_indicator hE,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, topCdf_eq,
    ringPriceCdf_eq D C hr, setIntegral_map (f := fun z => z) measurableSet_Ioi
      aestronglyMeasurable_id hm.aemeasurable]
  change _ = _ + ∫ x in {x : ι → ℝ | r < ringPrice C x}, ringPrice C x ∂(Env.ofDists D).prior
  ring

/-- Unless the ring is all-inclusive, `Z^I` has a density. -/
theorem ringPrice_law_absolutelyContinuous (hC : C.Nonempty) (hU : ∃ j, j ∉ C)
    (D : ι → ValueDist) : (Env.ofDists D).prior.map (ringPrice C) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_ringPrice C) hs]
  have h1 : ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ∉ s := ae_all_iff.2 fun i =>
    (Env.ofDists D).ae_prior (i := i) (p := fun t => t ∉ s)
      (measure_eq_zero_iff_ae_notMem.1 ((D i).law_absolutelyContinuous h0))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, ae_open_values D] with x hx hx'
  obtain ⟨i, hi⟩ := exists_ringPrice_eq hC hU fun i => (hx' i).1.le
  change ringPrice C x ∉ s
  rw [hi]
  exact hx i

/-- With an all-inclusive ring the law of `Z^I` is an atom at zero, and there is no density `h^I`.
-/
theorem ringPrice_law_univ (D : ι → ValueDist) :
    (Env.ofDists D).prior.map (ringPrice (Finset.univ : Finset ι)) = Measure.dirac 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h : ringPrice (Finset.univ : Finset ι) = fun _ => 0 := funext ringPrice_univ
  rw [h, Measure.map_const, measure_univ, one_smul]

/-- **p. 164** (Krishna): the expected selling price with the density `h^I` of `Z^I`, for a ring
that is not all-inclusive. -/
theorem claim_11_u_density [Nontrivial ι] (hC : C.Nonempty) (hU : ∃ j, j ∉ C) (hr : 0 ≤ r)
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ h : ℝ → ℝ, (∀ z, 0 ≤ h z) ∧
      (∀ t, 0 ≤ t → ringPriceCdf D C t = ∫ z in Set.Iic t, h z) ∧
      ringRevenue D C r = r * (ringPriceCdf D C r - topCdf D r) + ∫ z in Set.Ioi r, z * h z := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  set ν := (Env.ofDists D).prior.map (ringPrice C) with hν
  have hP : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this
  have hac : ν ≪ volume := ringPrice_law_absolutelyContinuous hC hU D
  refine ⟨fun z => (ν.rnDeriv volume z).toReal, fun z => ENNReal.toReal_nonneg, fun t ht => ?_, ?_⟩
  · rw [Measure.setIntegral_toReal_rnDeriv hac, ← ringPriceCdf_eq D C ht, hν,
      map_measureReal_apply hm measurableSet_Iic]
    rfl
  · rw [claim_11_u hC hr hD, ← setIntegral_rnDeriv_smul hac measurableSet_Ioi]
    simp only [smul_eq_mul, mul_comm]

/-- The expected selling price in a form without a Stieltjes integral:
`r (1 - G(r)) + ∫_r^∞ (1 - H^I(t)) dt`. -/
theorem ringRevenue_eq [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ringRevenue D C r = r * (1 - topCdf D r) + ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t) ∧
      IntegrableOn (fun t => 1 - ringPriceCdf D C t) (Set.Ioi 0) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hm := measurable_ringPrice C
  have hZ : ∀ t, 0 ≤ t → (Env.ofDists D).prior.real {x | t < ringPrice C x} =
      1 - ringPriceCdf D C t := fun t ht => by
    have h : {x : ι → ℝ | t < ringPrice C x} = {x | ringPrice C x ≤ t}ᶜ := by ext; simp
    have h' : MeasurableSet {x : ι → ℝ | ringPrice C x ≤ t} := hm measurableSet_Iic
    rw [h, probReal_compl_eq_one_sub h', ringPriceCdf_eq D C ht]
  have hG : (Env.ofDists D).prior.real {x | ∃ i, r ≤ x i} = 1 - topCdf D r := by
    have h : (Env.ofDists D).prior.real {x | ∃ i, r ≤ x i} =
        (Env.ofDists D).prior.real {x | ∀ i, x i ≤ r}ᶜ := by
      refine measureReal_congr ?_
      filter_upwards [ae_ne_value D r] with x hx
      refine propext ?_
      change (∃ i, r ≤ x i) ↔ ¬ ∀ i, x i ≤ r
      push Not
      exact exists_congr fun i => ⟨fun h => lt_of_le_of_ne h (hx i).symm, le_of_lt⟩
    have hB : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ r} := by
      have h : {x : ι → ℝ | ∀ i, x i ≤ r} = Set.univ.pi fun _ => Set.Iic r := by
        ext x; simp only [Set.mem_univ_pi]; rfl
      rw [h]; exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
    rw [h, probReal_compl_eq_one_sub hB, topCdf_eq]
  obtain ⟨h1, h2⟩ := ringRevenue_eq_integral hC hr hD
  have hnn : ∀ x, 0 ≤ revenueAt (collusive C r) x := fun x =>
    Finset.sum_nonneg fun i _ => (collusive_bounds hC hr x i).2.2.1
  have hInt : IntegrableOn (fun t => 1 - ringPriceCdf D C t) (Set.Ioi 0) := by
    have h3 := (ringPrice_integrable hC hD)
    have h4 : 0 ≤ᵐ[(Env.ofDists D).prior] ringPrice C := by
      filter_upwards [ae_open_values D] with x hx
      exact ringPrice_nonneg hC fun i => (hx i).1.le
    have h5 := lintegral_eq_lintegral_meas_lt _ h4 h3.aemeasurable
    refine ⟨(continuous_const.sub (ringPriceCdf_continuous D C)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      sub_nonneg.2 (ringPriceCdf_le_one D C (le_of_lt ht)))]
    refine lt_of_le_of_lt (le_of_eq ?_) (h5 ▸ h3.lintegral_lt_top)
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← hZ t (le_of_lt ht), ofReal_measureReal]
  refine ⟨?_, hInt⟩
  rw [h1, h2.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hnn)]
  have h3 : ∀ t ∈ Set.Ioo 0 r, (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x} = 1 - topCdf D r := fun t ht => by
    rw [← hG]
    congr 1
    ext x
    change t < revenueAt (collusive C r) x ↔ ∃ i, r ≤ x i
    rw [claim_11_t hC hr]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => ht.2.trans_le (le_max_left _ _)⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 ht.1.le), fun h' => absurd h' h⟩
  have h4 : ∀ t ∈ Set.Ioi r, (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x} = 1 - ringPriceCdf D C t := fun t ht => by
    have ht' : r < t := ht
    rw [← hZ t (hr.trans ht'.le)]
    congr 1
    ext x
    change t < revenueAt (collusive C r) x ↔ t < ringPrice C x
    rw [claim_11_t hC hr]
    split_ifs with h
    · rw [lt_max_iff]
      exact ⟨fun h' => h'.resolve_left ht'.not_gt, Or.inr⟩
    · push Not at h
      have h5 : ringPrice C x ≤ t := (ringPrice_le_iff (hr.trans ht'.le)).2
        (Or.inl fun j _ => ((h j).trans ht').le)
      exact ⟨fun h' => absurd h' (not_lt.2 (hr.trans ht'.le)), fun h' => absurd h' (not_lt.2 h5)⟩
  have i1 : IntegrableOn (fun t => (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x}) (Set.Ioc 0 r) := by
    have hanti : Antitone fun t => (Env.ofDists D).prior.real
        {x | t < revenueAt (collusive C r) x} := fun s t hst =>
      measureReal_mono fun x hx => lt_of_le_of_lt hst hx
    exact hanti.locallyIntegrable.integrableOn_isCompact isCompact_Icc |>.mono_set
      Set.Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun t => (Env.ofDists D).prior.real
      {x | t < revenueAt (collusive C r) x}) (Set.Ioi r) :=
    (hInt.mono_set (Set.Ioi_subset_Ioi hr)).congr_fun (fun t ht => (h4 t ht).symm)
      measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi i1 i2, setIntegral_congr_fun measurableSet_Ioi h4,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h3, setIntegral_const,
    Real.volume_real_Ioo_of_le hr, sub_zero, smul_eq_mul]

/-- **p. 164** (Krishna): the derivative of the expected selling price in the reserve price is
`H^I(r) - G(r) - r g(r)`, where `g` is the density of the highest value. -/
theorem hasDerivAt_ringRevenue [Nontrivial ι] (hC : C.Nonempty) (hr : 0 < r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {g : ℝ} (hg : HasDerivAt (topCdf D) g r) :
    HasDerivAt (ringRevenue D C) (ringPriceCdf D C r - topCdf D r - r * g) r := by
  have hc : Continuous fun t => 1 - ringPriceCdf D C t :=
    continuous_const.sub (ringPriceCdf_continuous D C)
  have hInt := (ringRevenue_eq hC le_rfl hD).2
  have h1 : (fun s => s * (1 - topCdf D s) + ((∫ t in Set.Ioi 0, (1 - ringPriceCdf D C t)) -
      ∫ t in (0 : ℝ)..s, (1 - ringPriceCdf D C t))) =ᶠ[nhds r] ringRevenue D C := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [(ringRevenue_eq hC (le_of_lt hs) hD).1,
      ← intervalIntegral.integral_Ioi_sub_Ioi hInt (le_of_lt hs)]
    ring
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h3 := ((hasDerivAt_id r).mul (hg.const_sub 1)).add (h2.const_sub
    (∫ t in Set.Ioi 0, (1 - ringPriceCdf D C t)))
  refine (h3.congr_of_eventuallyEq h1.symm).congr_deriv ?_
  simp only [id_eq]
  ring

/-- The density `g(r) = ∑_i f_i(r) ∏_{k ≠ i} F_k(r)` of the highest value `Y_1^N` (Krishna,
p. 164). -/
noncomputable def topPdf (D : ι → ValueDist) (t : ℝ) : ℝ :=
  ∑ i, (∏ k ∈ Finset.univ.erase i, (D k).F t) * (D i).f t

/-- `g` is the derivative of `G`, except perhaps at the upper ends `ω_i` of the supports. -/
theorem hasDerivAt_topCdf (D : ι → ValueDist) (hr : 0 < r) (hne : ∀ i, (r : EReal) ≠ (D i).ω) :
    HasDerivAt (topCdf D) (topPdf D r) r :=
  HasDerivAt.fun_finsetProd fun i _ => (D i).hasDerivAt_F_of_ne hr (hne i)

/-- `r` is an optimal reserve price for a seller who faces the ring `C`. -/
def IsRingOptimal (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ s, 0 ≤ s → ringRevenue D C s ≤ ringRevenue D C r

/-- **(11.4)** (Krishna, p. 164): a positive optimal reserve price `r*` satisfies
`H^I(r*) - G(r*) - r* g(r*) = 0`. If the supports differ, `r*` should not be the upper end of one of
them. -/
theorem equation_11_4 [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hopt : IsRingOptimal D C r) (hr : 0 < r)
    (hne : ∀ i, (r : EReal) ≠ (D i).ω) :
    ringPriceCdf D C r - topCdf D r - r * topPdf D r = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero ?_
    (hasDerivAt_ringRevenue hC hr hD (hasDerivAt_topCdf D hr hne))
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact hopt.2 s (le_of_lt hs)

/-- **p. 164** (Krishna): when there is no ring and the bidders are symmetric, the seller's expected
revenue is that of Chapter 2 with `x₀ = 0`, and so the optimal reserve prices are the same. -/
theorem claim_11_v [Nontrivial ι] (k : ι) {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hF : HasFiniteRevenue D (Fintype.card ι)) :
    (∀ r, 0 ≤ r → ringRevenue (fun _ : ι => D) {k} r = sellerProfit D (Fintype.card ι) 0 r) ∧
      ∀ r, IsRingOptimal (fun _ : ι => D) {k} r ↔ IsOptimalReserve D (Fintype.card ι) 0 r := by
  have h1 : ∀ r, 0 ≤ r → ringRevenue (fun _ : ι => D) {k} r =
      sellerProfit D (Fintype.card ι) 0 r := fun r hr => by
    rw [(ringRevenue_eq_integral (Finset.singleton_nonempty k) hr fun _ => hD).1,
      ← (sellerPayoff_reserve hF 0 hr).2, collusive_singleton]
    simp only [Format.sellerPayoff, mul_zero, add_zero]
    rfl
  refine ⟨h1, fun r => and_congr_right fun hr => ?_⟩
  rw [isMaxOn_iff]
  exact forall_congr' fun s => ⟨fun h hs => by rw [← h1 s hs, ← h1 r hr]; exact h hs,
    fun h hs => by rw [h1 s hs, h1 r hr]; exact h hs⟩

/-! ### Enlarging the ring -/

/-- **p. 165** (Krishna): `Z^J ≤ Z^I` if the ring grows from `I` to `J`. -/
theorem ringPrice_anti (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C') {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ringPrice C' x ≤ ringPrice C x := by
  have h0 := ringPrice_nonneg hC hx
  refine (ringPrice_le_iff h0).2 ?_
  rcases (ringPrice_le_iff h0).1 le_rfl with h1 | ⟨j, hj, h1⟩
  · exact Or.inl fun j hj => h1 j fun e => hj (h e)
  · by_cases hj' : j ∈ C'
    · exact Or.inl fun k hk => h1 k fun e => hk (e ▸ hj')
    · exact Or.inr ⟨j, hj', h1⟩

/-- **p. 165** (Krishna), after (11.5): the bidder `i` joins the ring `I`, and `J = I ∪ {i}`. Let
`B = Y_1^{N∖J}` be the highest value of the bidders who stay outside.

* If the smaller of `Y_1^I` and `X_i` exceeds `B`, then `Z^I` is that smaller value, `Z^J = B`, and
  so `Z^J < Z^I`.
* In all other circumstances `Z^J = Z^I`.

Hence `Z^J` and `Z^I` can only differ if (i) `Z^I = X_i > B` or (ii) `Z^I = Y_1^I ≤ X_i` and
`Y_1^I > B`. -/
theorem claim_11_w (hC : C.Nonempty) {i : ι} (hi : i ∉ C) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (topOr 0 (Finset.univ \ insert i C) x < min (topOr 0 C x) (x i) →
      ringPrice C x = min (topOr 0 C x) (x i) ∧
        ringPrice (insert i C) x = topOr 0 (Finset.univ \ insert i C) x) ∧
      (min (topOr 0 C x) (x i) ≤ topOr 0 (Finset.univ \ insert i C) x →
        ringPrice (insert i C) x = ringPrice C x) := by
  have h0 := ringPrice_nonneg hC hx
  have h0' := ringPrice_nonneg (Finset.insert_nonempty i C) hx
  set B := topOr 0 (Finset.univ \ insert i C) x with hB
  have hBt : ∀ t, 0 ≤ t → (B ≤ t ↔ ∀ j, j ∉ insert i C → x j ≤ t) := fun t ht => by
    rw [hB, topOr_le_iff]
    exact ⟨fun h j hj => h.2 j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩),
      fun h => ⟨ht, fun j hj => h j (Finset.mem_sdiff.1 hj).2⟩⟩
  have hAt : ∀ t, 0 ≤ t → (topOr 0 C x ≤ t ↔ ∀ j ∈ C, x j ≤ t) := fun t ht => by
    rw [topOr_le_iff]; exact and_iff_right ht
  have hB0 : 0 ≤ B := le_topOr _ _ _
  have hm0 : 0 ≤ min (topOr 0 C x) (x i) := le_min (le_topOr _ _ _) (hx i)
  have ext : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (∀ t, 0 ≤ t → (a ≤ t ↔ b ≤ t)) → a = b :=
    fun ha hb h => le_antisymm ((h _ hb).2 le_rfl) ((h _ ha).1 le_rfl)
  refine ⟨fun hlt => ⟨ext h0 hm0 fun t ht => ?_, ext h0' hB0 fun t ht => ?_⟩, fun hle =>
    ext h0' h0 fun t ht => ⟨fun h => ?_, fun h =>
      (ringPrice_anti hC (Finset.subset_insert i C) hx).trans h⟩⟩
  · rw [ringPrice_le_iff ht]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact min_le_of_right_le (h i hi)
      · by_cases hji : i = j
        · exact min_le_of_left_le ((hAt t ht).2 fun k hk => h k fun e => hj (e ▸ hk))
        · exact min_le_of_right_le (h i hji)
    · intro h
      have hBt' := (hBt t ht).1 (hlt.le.trans h)
      rcases min_le_iff.1 h with h1 | h1
      · refine Or.inr ⟨i, hi, fun k hk => ?_⟩
        by_cases hkC : k ∈ C
        · exact (hAt t ht).1 h1 k hkC
        · exact hBt' k (by simp [hk, hkC])
      · refine Or.inl fun k hk => ?_
        by_cases hki : k = i
        · exact hki ▸ h1
        · exact hBt' k (by simp [hk, hki])
  · rw [ringPrice_le_iff ht, hBt t ht]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨j, hj, h⟩)
    · exact h
    · have hiC : i ≠ j := fun e => hj (e ▸ Finset.mem_insert_self i C)
      have h1 : min (topOr 0 C x) (x i) ≤ t := min_le_of_right_le (h i hiC)
      exact (hBt t ht).1 (hlt.le.trans h1)
  · refine (ringPrice_le_iff ht).2 ?_
    rcases (ringPrice_le_iff ht).1 h with h | ⟨j, hj, h⟩
    · rcases min_le_iff.1 (hle.trans ((hBt t ht).2 h)) with h1 | h1
      · refine Or.inr ⟨i, hi, fun k hk => ?_⟩
        by_cases hkC : k ∈ C
        · exact (hAt t ht).1 h1 k hkC
        · exact h k (by simp [hk, hkC])
      · refine Or.inl fun k hk => ?_
        by_cases hki : k = i
        · exact hki ▸ h1
        · exact h k (by simp [hk, hki])
    · exact Or.inr ⟨j, fun e => hj (Finset.mem_insert_of_mem e), h⟩

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A larger ring raises the optimal reserve price

Krishna, *Auction Theory*, §11.1.2 (pp. 164-166).

* `claim_11_exclusion`: the optimal reserve price of a seller who faces a ring is positive, for
  asymmetric bidders and every ring, and `exists_ringOptimal`: there is one. The book assumes both.
* `claim_11_dominance`: `H^I ≤ H^J` if `I ⊆ J`, with strict inequality on `(0, ω)` if `I ⊂ J`.
* `proposition_11_2`: if the values have the same support, every optimal reserve price in the face
  of the larger ring exceeds every optimal reserve price in the face of the smaller ring. The proof
  in the text only shows that the expected selling price does not fall at `r*`. The argument here is
  global: the difference of the two expected revenues is increasing in the reserve price.
* `claim_11_x`: with different supports the inequality is weak, and
  `proposition_11_2_different_supports`: it need not be strict.
* `example_11_1`: two bidders with uniform values.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The distributions -/

/-- **p. 165** (Krishna): since `Z^J ≤ Z^I`, the distribution `H^I` stochastically dominates `H^J`
for `I ⊆ J`. If `t > 0` can be exceeded by the value of some member of `I` and by that of some new
member, then `H^I(t) < H^J(t)`. -/
theorem claim_11_dominance (D : ι → ValueDist) (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf D C t ≤ ringPriceCdf D C' t ∧
      (0 < t → (∃ i ∈ C, (t : EReal) < (D i).ω) → (∃ j ∈ C' \ C, (t : EReal) < (D j).ω) →
        ringPriceCdf D C t < ringPriceCdf D C' t) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h0 : ∀ᵐ x ∂(Env.ofDists D).prior, ringPrice C x ≤ t → ringPrice C' x ≤ t := by
    filter_upwards [ae_open_values D] with x hx hle
    exact (ringPrice_anti hC h fun i => (hx i).1.le).trans hle
  rw [← ringPriceCdf_eq D C ht, ← ringPriceCdf_eq D C' ht]
  refine ⟨?_, fun h1 ⟨i, hi, hiω⟩ ⟨j, hj, hjω⟩ => ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h0)
  -- the values of `i` and `j` exceed `t` and the others do not
  let s : ι → Set ℝ := fun k => if k = i ∨ k = j then Set.Ioi t else Set.Iic t
  have hs : (Env.ofDists D).prior.real (Set.univ.pi s) ≠ 0 := by
    rw [prior_real_box]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    by_cases hk : k = i ∨ k = j
    · simp only [s, hk, ↓reduceIte, (D k).law_real_Ioi]
      rcases hk with rfl | rfl
      · exact ((D _).one_sub_F_pos hiω).ne'
      · exact ((D _).one_sub_F_pos hjω).ne'
    · simp only [s, hk, ↓reduceIte, ← (D k).F_eq_measureReal]
      exact ((D k).F_pos h1).ne'
  have hjC : j ∉ C := (Finset.mem_sdiff.1 hj).2
  have hjC' : j ∈ C' := (Finset.mem_sdiff.1 hj).1
  have hij : i ≠ j := fun e => hjC (e ▸ hi)
  have hsm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi fun k => by
    by_cases hk : k = i ∨ k = j
    · simp only [s, hk, ↓reduceIte, measurableSet_Ioi]
    · simp only [s, hk, ↓reduceIte, measurableSet_Iic]
  have hmem : ∀ x ∈ Set.univ.pi s, t < x i ∧ t < x j ∧ ∀ k, k ≠ i → k ≠ j → x k ≤ t :=
    fun x hx => by
      refine ⟨?_, ?_, fun k hki hkj => ?_⟩
      · simpa [s] using hx i (Set.mem_univ i)
      · simpa [s] using hx j (Set.mem_univ j)
      · simpa [s, hki, hkj] using hx k (Set.mem_univ k)
  have hdis : Disjoint {x : ι → ℝ | ringPrice C x ≤ t} (Set.univ.pi s) := by
    rw [Set.disjoint_left]
    intro x hx hxs
    obtain ⟨h2, h3, -⟩ := hmem x hxs
    rcases (ringPrice_le_iff ht).1 hx with h4 | ⟨k, hk, h4⟩
    · exact absurd (h4 j hjC) (not_le.2 h3)
    · exact absurd (h4 i fun e => hk (e ▸ hi)) (not_le.2 h2)
  have hsub : ∀ᵐ x ∂(Env.ofDists D).prior,
      x ∈ {x : ι → ℝ | ringPrice C x ≤ t} ∪ Set.univ.pi s → x ∈ {x | ringPrice C' x ≤ t} := by
    filter_upwards [h0] with x hx hxu
    rcases hxu with h2 | h2
    · exact hx h2
    · refine (ringPrice_le_iff ht).2 (Or.inl fun k hk => (hmem x h2).2.2 k ?_ ?_)
      · exact fun e => hk (e ▸ h hi)
      · exact fun e => hk (e ▸ hjC')
  have h5 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have h6 : (Env.ofDists D).prior.real ({x : ι → ℝ | ringPrice C x ≤ t} ∪ Set.univ.pi s) =
      (Env.ofDists D).prior.real {x | ringPrice C x ≤ t} +
        (Env.ofDists D).prior.real (Set.univ.pi s) := measureReal_union hdis hsm
  have h7 : 0 < (Env.ofDists D).prior.real (Set.univ.pi s) :=
    lt_of_le_of_ne measureReal_nonneg hs.symm
  change (Env.ofDists D).prior.real _ ≤ (Env.ofDists D).prior.real _ at h5
  linarith

/-- The change of the distribution when the bidder `i` joins the ring `I`, so that `J = I ∪ {i}`:
`H^J - H^I = (1 - F_i) (∏_{j ∉ J} F_j) (1 - ∏_{k ∈ I} F_k)`. -/
theorem ringPriceCdf_insert (D : ι → ValueDist) {i : ι} (hi : i ∉ C) (t : ℝ) :
    ringPriceCdf D (insert i C) t - ringPriceCdf D C t =
      (1 - (D i).F t) * (∏ j ∈ Finset.univ \ insert i C, (D j).F t) *
        (1 - ∏ k ∈ C, (D k).F t) := by
  have h1 : Finset.univ \ C = insert i (Finset.univ \ insert i C) := by
    ext k; by_cases hk : k = i <;> simp [hk, hi]
  have h2 : i ∉ Finset.univ \ insert i C := by simp
  have h3 : ∏ k ∈ Finset.univ.erase i, (D k).F t =
      (∏ j ∈ Finset.univ \ insert i C, (D j).F t) * ∏ k ∈ C, (D k).F t := by
    have h4 : C ⊆ Finset.univ.erase i := fun k hk =>
      Finset.mem_erase.2 ⟨fun e => hi (e ▸ hk), Finset.mem_univ k⟩
    rw [← Finset.prod_sdiff h4]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext k; simp
  simp only [ringPriceCdf]
  rw [h1, Finset.prod_insert h2, Finset.sum_insert h2, h3]
  ring

/-! ### The seller's problem -/

/-- With a larger ring the seller loses less from collusion when the reserve price is higher: the
difference of the expected revenues with `J` and with `I` is the integral of `H^J - H^I`. -/
theorem ringRevenue_diff [Nontrivial ι] {C' : Finset ι} (hC : C.Nonempty) (hC' : C'.Nonempty)
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    (ringRevenue D C' t - ringRevenue D C t) - (ringRevenue D C' s - ringRevenue D C s) =
      ∫ u in s..t, (ringPriceCdf D C' u - ringPriceCdf D C u) := by
  have h1 := ringRevenue_eq hC hs hD
  have h2 := ringRevenue_eq hC (hs.trans hst) hD
  have h3 := ringRevenue_eq hC' hs hD
  have h4 := ringRevenue_eq hC' (hs.trans hst) hD
  have h5 := intervalIntegral.integral_Ioi_sub_Ioi
    (h1.2.mono_set (Set.Ioi_subset_Ioi hs)) hst
  have h6 := intervalIntegral.integral_Ioi_sub_Ioi
    (h3.2.mono_set (Set.Ioi_subset_Ioi hs)) hst
  have hc : ∀ C, Continuous fun u => 1 - ringPriceCdf D C u := fun C =>
    continuous_const.sub (ringPriceCdf_continuous D C)
  have h7 := intervalIntegral.integral_sub ((hc C).intervalIntegrable (μ := volume) s t)
    ((hc C').intervalIntegrable (μ := volume) s t)
  have h8 : ∫ u in s..t, (ringPriceCdf D C' u - ringPriceCdf D C u) =
      ∫ u in s..t, ((1 - ringPriceCdf D C u) - (1 - ringPriceCdf D C' u)) :=
    intervalIntegral.integral_congr fun u _ => by ring
  rw [h8, h7, ← h5, ← h6, h1.1, h2.1, h3.1, h4.1]
  ring

/-- The change of the expected revenue when the seller introduces the reserve price `r`:
`∫_0^r H^I - r G(r)`. -/
theorem ringRevenue_sub_zero [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    ringRevenue D C r - ringRevenue D C 0 =
      (∫ t in (0 : ℝ)..r, ringPriceCdf D C t) - r * topCdf D r := by
  have h1 := ringRevenue_eq hC le_rfl hD
  have h2 := ringRevenue_eq hC hr hD
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi h1.2 hr
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((ringPriceCdf_continuous D C).intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero] at h3
  rw [h1.1, h2.1]
  linarith

theorem ringRevenue_continuousOn [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ContinuousOn (ringRevenue D C) (Set.Ici 0) := by
  have h1 : Continuous fun r => ringRevenue D C 0 +
      ((∫ t in (0 : ℝ)..r, ringPriceCdf D C t) - r * topCdf D r) :=
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => (ringPriceCdf_continuous D C).intervalIntegrable a b) 0).sub
        (continuous_id.mul (topCdf_continuous D)))
  refine h1.continuousOn.congr fun r hr => ?_
  linarith [ringRevenue_sub_zero hC hD hr]

/-- If the object is sold, it is sold at a price of at least `r`. -/
theorem ringRevenue_ge [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    r * (1 - topCdf D r) ≤ ringRevenue D C r := by
  rw [(ringRevenue_eq hC hr hD).1]
  have : 0 ≤ ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      sub_nonneg.2 (ringPriceCdf_le_one D C (hr.trans (le_of_lt ht)))
  linarith

omit [DecidableEq ι] in
theorem topCdf_pos (D : ι → ValueDist) (hr : 0 < r) : 0 < topCdf D r :=
  Finset.prod_pos fun i _ => (D i).F_pos hr

omit [DecidableEq ι] in
theorem topCdf_lt_one (D : ι → ValueDist) {i : ι} (hi : (r : EReal) < (D i).ω) :
    topCdf D r < 1 := by
  classical
  rw [topCdf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right ((D i).F_nonneg r) (Finset.prod_le_one₀
    (fun k _ => (D k).F_nonneg r) fun k _ => (D k).F_le_one r)).trans_lt ((D i).F_lt_one hi)

/-- `H^I ≥ G^{(N-1)/N}`: a second-highest value below `t` is much more likely than a highest value
below `t` if `t` is small. -/
theorem topCdf_rpow_le (D : ι → ValueDist) (hC : C.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    topCdf D t ^ (1 - 1 / (Fintype.card ι : ℝ)) ≤ ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  obtain ⟨k₀, -⟩ := hC
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => (D k).F t)
    ⟨k₀, Finset.mem_univ k₀⟩
  set Q := ∏ k ∈ Finset.univ.erase i, (D k).F t with hQ
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨k₀⟩
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun k _ => (D k).F_nonneg t
  have h1 : Q ≤ ringPriceCdf D C t := by
    have h2 : Q = (Env.ofDists D).prior.real
        (Set.univ.pi fun k => if k = i then Set.univ else Set.Iic t) := by
      rw [prior_real_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hQ]
      have := (D i).isProbabilityMeasure_law
      simp only [↓reduceIte, probReal_univ, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [(Finset.mem_erase.1 hk).1, ↓reduceIte, (D k).F_eq_measureReal]
    rw [h2, ← ringPriceCdf_eq D C ht]
    refine measureReal_mono fun x hx => (ringPrice_le_iff ht).2 ?_
    have h3 : ∀ k, k ≠ i → x k ≤ t := fun k hk => by
      simpa [hk] using hx k (Set.mem_univ k)
    by_cases hiC : i ∈ C
    · exact Or.inl fun j hj => h3 j fun e => hj (e ▸ hiC)
    · exact Or.inr ⟨i, hiC, h3⟩
  refine le_trans ?_ h1
  have h2 : (D i).F t ^ (Fintype.card ι - 1) ≤ Q := by
    have h3 : ∏ _k ∈ Finset.univ.erase i, (D i).F t ≤ Q :=
      Finset.prod_le_prod₀ (fun _ _ => (D i).F_nonneg t) fun k _ => hi k (Finset.mem_univ k)
    rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h3
  have hG : topCdf D t = (D i).F t * Q := by
    rw [topCdf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have h4 : topCdf D t ^ (Fintype.card ι - 1) ≤ Q ^ Fintype.card ι := by
    rw [hG, mul_pow]
    calc (D i).F t ^ (Fintype.card ι - 1) * Q ^ (Fintype.card ι - 1)
        ≤ Q * Q ^ (Fintype.card ι - 1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ0 _)
      _ = Q ^ Fintype.card ι := by rw [← pow_succ', Nat.sub_add_cancel hN]
  have h5 : (1 - 1 / (Fintype.card ι : ℝ)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
    rw [Nat.cast_sub hN]; field_simp; simp
  rw [h5, Real.rpow_mul (topCdf_nonneg D t), Real.rpow_natCast]
  calc (topCdf D t ^ (Fintype.card ι - 1)) ^ (Fintype.card ι : ℝ)⁻¹
      ≤ (Q ^ Fintype.card ι) ^ (Fintype.card ι : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (topCdf_nonneg D t) _) h4 (inv_nonneg.2 hN0.le)
    _ = Q := Real.pow_rpow_inv_natCast hQ0 (by omega)

/-- The exclusion principle with a ring and asymmetric bidders: some positive reserve price yields
the seller more than no reserve price. No assumption on the hazard rates is needed. So the optimal
reserve price is positive, which the text assumes before (11.4). -/
theorem claim_11_exclusion [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ r, 0 < r ∧ ringRevenue D C 0 < ringRevenue D C r := by
  by_contra hcon
  push Not at hcon
  set p : ℝ := 1 - 1 / (Fintype.card ι : ℝ) with hp
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have hq : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  have hq1 : 1 / (Fintype.card ι : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp1 : 0 < 1 - p := by rw [hp]; linarith
  have hc : Continuous fun t => topCdf D t ^ p :=
    (topCdf_continuous D).rpow_const fun _ => Or.inr hp0.le
  set J : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, topCdf D t ^ p with hJ
  -- without a gain, `∫_0^r G^p ≤ r G(r)`
  have h1 : ∀ r, 0 < r → J r ≤ r * topCdf D r := fun r hr => by
    have h2 := ringRevenue_sub_zero hC hD hr.le
    have h3 := hcon r hr
    have h4 : J r ≤ ∫ t in (0 : ℝ)..r, ringPriceCdf D C t :=
      intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _)
        ((ringPriceCdf_continuous D C).intervalIntegrable _ _) fun t ht =>
          topCdf_rpow_le D hC ht.1
    linarith
  have hJpos : ∀ r, 0 < r → 0 < J r := fun r hr =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun t ht => Real.rpow_pos_of_pos (topCdf_pos D ht.1) _) hr
  have hJ0 : J 0 = 0 := intervalIntegral.integral_same
  have hJd : ∀ r, HasDerivAt J (topCdf D r ^ p) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun r => (hJd r).continuousAt
  -- `J^{1-p} - r^{1-p}` is nondecreasing
  have hmono : MonotoneOn (fun r => J r ^ (1 - p) - r ^ (1 - p)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ((hJc.rpow_const fun _ => Or.inr hp1.le).sub
      (continuous_id.rpow_const fun _ => Or.inr hp1.le)).continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun r hr => (((hJd r).rpow_const (Or.inl (hJpos r hr).ne')).sub
        ((hasDerivAt_id r).rpow_const
          (Or.inl (ne_of_gt hr)))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      have hr' : 0 < r := hr
      have h2 := ((hJd r).rpow_const (p := 1 - p) (Or.inl (hJpos r hr).ne')).sub
        ((hasDerivAt_id r).rpow_const (p := 1 - p) (Or.inl hr'.ne'))
      have h3 : deriv (fun r => J r ^ (1 - p) - r ^ (1 - p)) r = _ := h2.deriv
      rw [h3]
      have h4 : 1 - p - 1 = -p := by ring
      simp only [id_eq, h4, one_mul]
      have h5 : r ^ (-p) ≤ topCdf D r ^ p * J r ^ (-p) := by
        rw [Real.rpow_neg hr'.le, Real.rpow_neg (hJpos r hr).le, ← div_eq_mul_inv,
          ← Real.div_rpow (topCdf_nonneg D r) (hJpos r hr).le, ← Real.inv_rpow hr'.le]
        refine Real.rpow_le_rpow (inv_nonneg.2 hr'.le) ?_ hp0.le
        rw [inv_eq_one_div, div_le_div_iff₀ hr' (hJpos r hr)]
        linarith [h1 r hr]
      have h6 := mul_le_mul_of_nonneg_left h5 hp1.le
      nlinarith [h6]
  -- hence `J r ≥ r`, which is impossible where `G < 1`
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨r, hr0, hrω⟩ := openSupport_nonempty (D i).ω_pos
  have h2 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hr0)) (le_of_lt hr0)
  simp only [hJ0, Real.zero_rpow hp1.ne', sub_self] at h2
  have h3 : r ≤ J r := (Real.rpow_le_rpow_iff (le_of_lt hr0) (hJpos r hr0).le hp1).1 (by linarith)
  have h4 := h1 r hr0
  have h5 := topCdf_lt_one D hrω
  have hr0' : 0 < r := hr0
  nlinarith

/-- The expected revenue vanishes as the reserve price grows. -/
theorem ringRevenue_tendsto [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Filter.Tendsto (ringRevenue D C) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ => ∑ i, ∫ x in Set.Ioi r, x ∂(D i).law) Filter.atTop
      (nhds 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      tendsto_integral_Ioi_zero (f := fun x => x) (μ := (D i).law)
        (Filter.tendsto_id (x := Filter.atTop))
    simpa using this
  have h2 : Filter.Tendsto (fun r : ℝ => ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t)) Filter.atTop
      (nhds 0) := tendsto_integral_Ioi_zero Filter.tendsto_id
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    exact (mul_nonneg hr (sub_nonneg.2 (topCdf_le_one D r))).trans (ringRevenue_ge hC hD hr)
  · filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    rw [(ringRevenue_eq hC hr hD).1]
    refine add_le_add ?_ le_rfl
    have h4 : ∀ s : Finset ι, 1 - ∏ i ∈ s, (D i).F r ≤ ∑ i ∈ s, (1 - (D i).F r) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h5 := (D a).F_le_one r
        have h6 : ∏ i ∈ s, (D i).F r ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ => (D k).F_nonneg r) fun k _ => (D k).F_le_one r
        nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
    refine (mul_le_mul_of_nonneg_left (h4 Finset.univ) hr).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (D i).isProbabilityMeasure_law
    have h7 : ∫ _x in Set.Ioi r, r ∂(D i).law ≤ ∫ x in Set.Ioi r, x ∂(D i).law :=
      setIntegral_mono_on (integrable_const r).integrableOn (hD i).integrableOn measurableSet_Ioi
        fun x hx => le_of_lt hx
    rwa [setIntegral_const, smul_eq_mul, (D i).law_real_Ioi, mul_comm] at h7

/-- For every ring there is an optimal reserve price if the values have finite means. -/
theorem exists_ringOptimal [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) : ∃ r, IsRingOptimal D C r := by
  obtain ⟨s, hs, h1⟩ := claim_11_exclusion hC hD
  have h0 : 0 < ringRevenue D C s := by
    have := ringRevenue_ge hC hD le_rfl
    rw [zero_mul] at this
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((ringRevenue_tendsto hC hD).eventually_lt_const h0)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc 0 (max M s))
    ⟨0, le_rfl, hs.le.trans (le_max_right _ _)⟩
    ((ringRevenue_continuousOn hC hD).mono fun x hx => hx.1)
  refine ⟨r, hr.1, fun t ht => ?_⟩
  have h2 : ringRevenue D C s ≤ ringRevenue D C r := hmax ⟨hs.le, le_max_right _ _⟩
  by_cases h3 : t ≤ max M s
  · exact hmax ⟨ht, h3⟩
  · exact (hM t ((le_max_left _ _).trans (not_le.1 h3).le)).le.trans h2

/-! ### Proposition 11.2 -/

/-- **p. 165** (Krishna): the comparison of the optimal reserve prices when the supports may differ.
Let `r*` be optimal when the ring is `I` and `r**` when it is `J ⊇ I`. Then either `r* ≤ r**`, or
both are optimal in both cases. In particular `max {r*, r**}` is optimal for `J`, and `min {r*,
r**}` is optimal for `I`. -/
theorem claim_11_x [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {r₁ r₂ : ℝ}
    (h1 : IsRingOptimal D C r₁) (h2 : IsRingOptimal D C' r₂) (hlt : r₂ < r₁) :
    IsRingOptimal D C r₂ ∧ IsRingOptimal D C' r₁ ∧
      ∫ t in r₂..r₁, (ringPriceCdf D C' t - ringPriceCdf D C t) = 0 := by
  have h3 := ringRevenue_diff hC (hC.mono h) hD h2.1 hlt.le
  have h4 : 0 ≤ ∫ t in r₂..r₁, (ringPriceCdf D C' t - ringPriceCdf D C t) :=
    intervalIntegral.integral_nonneg hlt.le fun t ht =>
      sub_nonneg.2 (claim_11_dominance D hC h (h2.1.trans ht.1)).1
  have h5 := h1.2 r₂ h2.1
  have h6 := h2.2 r₁ h1.1
  refine ⟨⟨h2.1, fun s hs => (h1.2 s hs).trans (by linarith)⟩,
    ⟨h1.1, fun s hs => (h2.2 s hs).trans (by linarith)⟩, by linarith⟩

/-- If all values have the support `[0, ω]`, an optimal reserve price lies in `(0, ω)`. -/
theorem ringOptimal_mem [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal} (hw : ∀ i, (D i).ω = w)
    (h : IsRingOptimal D C r) : r ∈ openSupport w := by
  obtain ⟨s, hs, h1⟩ := claim_11_exclusion hC hD
  have h0 : 0 ≤ ringRevenue D C 0 := by
    have := ringRevenue_ge hC hD le_rfl
    rwa [zero_mul] at this
  have h2 := h.2 s hs.le
  constructor
  · refine lt_of_le_of_ne h.1 fun e => ?_
    rw [← e] at h2
    linarith
  · by_contra hle
    have hle' : ∀ t, r ≤ t → topCdf D t = 1 := fun t ht => Finset.prod_eq_one fun i _ =>
      (D i).F_eq_one ((hw i).le.trans ((not_lt.1 hle).trans (EReal.coe_le_coe_iff.2 ht)))
    have h3 : ringRevenue D C r = 0 := by
      rw [(ringRevenue_eq hC h.1 hD).1, hle' r le_rfl, sub_self, mul_zero, zero_add]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have h4 := topCdf_le_ringPriceCdf D C (h.1.trans (le_of_lt ht))
      have h5 := ringPriceCdf_le_one D C (h.1.trans (le_of_lt ht))
      rw [hle' t (le_of_lt ht)] at h4
      linarith
    linarith

/-- **Proposition 11.2** (Krishna, p. 165), for an arbitrary enlargement of the ring. Suppose that
the values of all bidders have the same support `[0, ω]`, `ω ≤ ∞`, and finite means; their
distributions may differ. If the ring grows from `I` to `J ⊃ I`, then every optimal reserve price
for `J` is strictly greater than every optimal reserve price for `I`. -/
theorem proposition_11_2_general [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊂ C')
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal}
    (hw : ∀ i, (D i).ω = w) {r₁ r₂ : ℝ} (h1 : IsRingOptimal D C r₁)
    (h2 : IsRingOptimal D C' r₂) : r₁ < r₂ := by
  have hC' := hC.mono h.1
  have m1 := ringOptimal_mem hC hD hw h1
  have m2 := ringOptimal_mem hC' hD hw h2
  obtain ⟨i, hi⟩ := hC
  obtain ⟨j, hj, hjC⟩ := Finset.exists_of_ssubset h
  have hpos : ∀ t ∈ openSupport w, ringPriceCdf D C t < ringPriceCdf D C' t := fun t ht =>
    (claim_11_dominance D ⟨i, hi⟩ h.1 (le_of_lt ht.1)).2 ht.1 ⟨i, hi, (hw i).symm ▸ ht.2⟩
      ⟨j, Finset.mem_sdiff.2 ⟨hj, hjC⟩, (hw j).symm ▸ ht.2⟩
  rcases lt_trichotomy r₁ r₂ with h3 | h3 | h3
  · exact h3
  · -- the first-order conditions (11.4) cannot both hold
    have hne : ∀ i, (r₁ : EReal) ≠ (D i).ω := fun i => by rw [hw i]; exact ne_of_lt m1.2
    have e1 := equation_11_4 ⟨i, hi⟩ hD h1 m1.1 hne
    have e2 := equation_11_4 hC' hD (h3 ▸ h2) m1.1 hne
    linarith [hpos r₁ m1]
  · have h4 := (claim_11_x ⟨i, hi⟩ h.1 hD h1 h2 h3).2.2
    have h5 := intervalIntegral.intervalIntegral_pos_of_pos_on
      (((ringPriceCdf_continuous D C').sub (ringPriceCdf_continuous D C)).intervalIntegrable
        (μ := volume) r₂ r₁) (fun t ht => sub_pos.2 (hpos t ⟨m2.1.trans ht.1,
          (EReal.coe_lt_coe_iff.2 ht.2).trans m1.2⟩)) h3
    exact absurd h4 h5.ne'

/-- **Proposition 11.2** (Krishna, p. 165). The addition of a bidder to a ring causes the optimal
reserve price to increase. In particular, the optimal reserve price with a ring of at least two
members is greater than the optimal reserve price with no ring. Optimal reserve prices exist, and
the inequality is strict for every selection of them. -/
theorem proposition_11_2 [Nontrivial ι] {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal} (hw : ∀ i, (D i).ω = w) :
    (∀ C : Finset ι, C.Nonempty → ∃ r, IsRingOptimal D C r) ∧
      (∀ (C : Finset ι) (i : ι), C.Nonempty → i ∉ C → ∀ r₁ r₂, IsRingOptimal D C r₁ →
        IsRingOptimal D (insert i C) r₂ → r₁ < r₂) ∧
      ∀ C : Finset ι, 2 ≤ C.card → ∀ r₁ r₂, IsRingOptimal D C r₂ → 0 ≤ r₁ →
        (∀ s, 0 ≤ s → (secondPriceDirect ι s).revenue (Env.ofDists D) ≤
          (secondPriceDirect ι r₁).revenue (Env.ofDists D)) → r₁ < r₂ := by
  refine ⟨fun C hC => exists_ringOptimal hC hD, fun C i hC hi r₁ r₂ h1 h2 =>
    proposition_11_2_general hC (Finset.ssubset_insert hi) hD hw h1 h2,
    fun C hC r₁ r₂ h2 h0 h1 => ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hC
  refine proposition_11_2_general (C := {i}) (Finset.singleton_nonempty i)
    ((Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.2 hi)).2
      ⟨j, hj, fun h => hij (Finset.mem_singleton.1 h).symm⟩) hD hw ⟨h0, fun s hs => ?_⟩ h2
  simp only [ringRevenue, collusive_singleton]
  exact h1 s hs

/-! ### Examples -/

/-- Facing an all-inclusive ring the seller sells at the reserve price or not at all: his expected
revenue is `r (1 - G(r))`. -/
theorem ringRevenue_univ [Nontrivial ι] {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    ringRevenue D Finset.univ r = r * (1 - topCdf D r) := by
  rw [(ringRevenue_eq Finset.univ_nonempty hr hD).1]
  simp [ringPriceCdf_univ]

/-- Proposition 11.2 is stated for a common interval `[0, ω]` of values, an assumption that is
called notational on p. 157. Here it matters: with different supports the increase need not be
strict. Let bidder 1 have a value that is uniform on `[0, 1]` and bidder 2 one that is uniform on
`[0, 1/4]`. With and without a ring, `1/2` is the only optimal reserve price. -/
theorem proposition_11_2_different_supports : ∃ D : Fin 2 → ValueDist,
    (∀ r, IsRingOptimal D {0} r ↔ r = 1 / 2) ∧
      ∀ r, IsRingOptimal D (insert 1 {0}) r ↔ r = 1 / 2 := by
  let D : Fin 2 → ValueDist := ![ValueDist.uniformDist 1 one_pos,
    ValueDist.uniformDist (1 / 4) (by norm_num)]
  have hD : ∀ i, Integrable (fun x => x) (D i).law := fun i => by
    fin_cases i
    · exact ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)
    · exact ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top (1 / 4))
  have hG : ∀ r, topCdf D r = (ValueDist.uniformDist 1 one_pos).F r *
      (ValueDist.uniformDist (1 / 4) (by norm_num)).F r := fun r => by
    simp [topCdf, Fin.prod_univ_two, D]
  have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, (ValueDist.uniformDist 1 one_pos).F r = r :=
    fun r hr => by rw [ValueDist.uniformDist_F one_pos hr, div_one]
  have hF1 : ∀ r, 1 / 4 ≤ r → (ValueDist.uniformDist (1 / 4) (by norm_num)).F r = 1 :=
    fun r hr => ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 hr)
  have hGpos : ∀ r, 0 < r → 0 < topCdf D r := fun r hr => topCdf_pos D hr
  have huniv : (insert 1 {0} : Finset (Fin 2)) = Finset.univ := by decide
  -- both revenues are `r (1 - r)` for `r ≥ 1/4` and less than `1/4` for `r < 1/4`
  have key : ∀ C : Finset (Fin 2), C.Nonempty →
      (∀ t, 1 / 4 ≤ t → ringPriceCdf D C t = 1) → ∀ r, IsRingOptimal D C r ↔ r = 1 / 2 := by
    intro C hC hH
    have h1 : ∀ r, 1 / 4 ≤ r → r ≤ 1 → ringRevenue D C r = r * (1 - r) := fun r h1 h2 => by
      rw [(ringRevenue_eq hC (by linarith) hD).1, hG, hF0 r ⟨by linarith, h2⟩, hF1 r h1, mul_one,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          rw [hH t (h1.trans (le_of_lt ht)), sub_self], add_zero]
    have h2 : ∀ r, 1 ≤ r → ringRevenue D C r = 0 := fun r h2 => by
      rw [(ringRevenue_eq hC (by linarith) hD).1, hG,
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 h2), hF1 r (by linarith), mul_one, sub_self,
        mul_zero, zero_add]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        rw [hH t (by have : r < t := ht; linarith), sub_self]
    have h3 : ∀ r, 0 < r → r < 1 / 4 → ringRevenue D C r < 1 / 4 := fun r h3 h4 => by
      have h5 := ringRevenue_eq hC h3.le hD
      have h6 := intervalIntegral.integral_Ioi_sub_Ioi
        (h5.2.mono_set (Set.Ioi_subset_Ioi h3.le)) h4.le
      have h7 : ∫ t in Set.Ioi (1 / 4 : ℝ), (1 - ringPriceCdf D C t) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hH t (le_of_lt ht), sub_self]
      have h8 : ∫ t in r..(1 / 4), (1 - ringPriceCdf D C t) ≤ ∫ _t in r..(1 / 4), (1 : ℝ) :=
        intervalIntegral.integral_mono_on h4.le
          ((continuous_const.sub (ringPriceCdf_continuous D C)).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht => by
            linarith [topCdf_nonneg D t, topCdf_le_ringPriceCdf D C (h3.le.trans ht.1)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h8
      rw [h5.1]
      nlinarith [mul_pos h3 (hGpos r h3)]
    have h4 : ringRevenue D C (1 / 2) = 1 / 4 := by
      rw [h1 _ (by norm_num) (by norm_num)]; norm_num
    have h5 : ∀ r, 0 < r → r ≠ 1 / 2 → ringRevenue D C r < 1 / 4 := fun r h5 h6 => by
      rcases lt_or_ge r (1 / 4) with h7 | h7
      · exact h3 r h5 h7
      · rcases le_or_gt r 1 with h8 | h8
        · rw [h1 r h7 h8]
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h6)]
        · rw [h2 r h8.le]; norm_num
    obtain ⟨s, hs, hs0⟩ := claim_11_exclusion hC hD
    have h6 : ringRevenue D C 0 < 1 / 4 := by
      by_cases hs2 : s = 1 / 2
      · rwa [hs2, h4] at hs0
      · exact hs0.trans (h5 s hs hs2)
    have h7 : ∀ r, 0 ≤ r → r ≠ 1 / 2 → ringRevenue D C r < 1 / 4 := fun r hr hne => by
      rcases hr.eq_or_lt with e | h
      · exact e ▸ h6
      · exact h5 r h hne
    refine fun r => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have := h.2 (1 / 2) (by norm_num)
      linarith [h7 r h.1 hne]
    · subst h
      refine ⟨by norm_num, fun s hs => ?_⟩
      rw [h4]
      by_cases hs2 : s = 1 / 2
      · rw [hs2, h4]
      · exact (h7 s hs hs2).le
  refine ⟨D, key {0} (Finset.singleton_nonempty 0) fun t ht => ?_, ?_⟩
  · have h1 : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
    have h2 : (D 1).F t = 1 := hF1 t ht
    simp [ringPriceCdf, h1, h2]
  · rw [huniv]
    exact key Finset.univ Finset.univ_nonempty fun t _ => ringPriceCdf_univ D t

/-- **Example 11.1** (Krishna, pp. 165-166): two bidders with values uniform on `[0, 1]`. Without a
ring the optimal reserve price is `1/2`. If the bidders collude, the seller's expected profit is
`r Prob[max {X_1, X_2} > r] = r (1 - r²)`, and the optimal reserve price is `1/√3 > 1/2`. Both are
the only optimal ones. -/
theorem example_11_1 :
    (∀ k r, IsRingOptimal (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) {k} r ↔
        r = 1 / 2) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r =
          r * (1 - r ^ 2)) ∧
      (∀ r, IsRingOptimal (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r ↔
        r = 1 / √3) ∧ 1 / 2 < 1 / √3 := by
  have hD : ∀ _ : Fin 2, Integrable (fun x => x) (ValueDist.uniformDist 1 one_pos).law :=
    fun _ => ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r =
        r * (1 - r ^ 2) := fun r hr => by
    rw [ringRevenue_univ hD hr.1, topCdf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ValueDist.uniformDist_F one_pos hr, div_one]
  have h2 : ∀ r, 1 ≤ r →
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r = 0 :=
    fun r hr => by
      rw [ringRevenue_univ hD (by linarith), topCdf, Finset.prod_const,
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 hr)]
      simp
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := 1 / √3 with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / 3 := by rw [ha, div_pow, hs2]; norm_num
  have hhalf : 1 / 2 < a := by nlinarith
  have ha1 : a < 1 := by nlinarith
  have hval : ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ a =
      2 / 3 * a := by rw [h1 a ⟨ha0.le, ha1.le⟩, ha2]; ring
  have hlt : ∀ r, 0 ≤ r → r ≠ a →
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r < 2 / 3 * a :=
    fun r hr hne => by
      rcases le_or_gt r 1 with h | h
      · rw [h1 r ⟨hr, h⟩]
        have h3 : 2 / 3 * a - r * (1 - r ^ 2) = (r - a) ^ 2 * (r + 2 * a) := by
          have h4 : a ^ 3 = a / 3 := by rw [pow_succ, ha2]; ring
          linear_combination 3 * r * ha2 - 2 * h4
        have h5 : 0 < (r - a) ^ 2 * (r + 2 * a) :=
          mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne)) (by linarith)
        linarith
      · rw [h2 r h.le]; linarith
  refine ⟨fun k r => ?_, h1, fun r => ⟨fun h => ?_, fun h => ?_⟩, hhalf⟩
  · have h3 := (claim_11_v k (hD 0) (by
      simpa using uniformDist_hasFiniteRevenue (N := 2) le_rfl)).2 r
    rw [h3, Fintype.card_fin, uniform_optimal_reserve le_rfl]
  · by_contra hne
    linarith [h.2 a ha0.le, hlt r h.1 hne]
  · subst h
    refine ⟨ha0.le, fun s hs => ?_⟩
    rw [hval]
    by_cases h3 : s = a
    · rw [h3, hval]
    · exact (hlt s hs h3).le

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Collusion in first-price auctions

Krishna, *Auction Theory*, §11.2 (pp. 166-168).

* `claim_11_first_price_cheating`: the agreement of an all-inclusive cartel is not self-enforcing in
  a first-price auction.
* `firstPricePakt`: the first-price preauction knockout. The winner pays his bid to *each* of the
  other `N - 1` members. `claim_11_pakt_balanced`: the payments add up to zero at every realization.
* `knockoutBid`: the strategy `β(x) = (1/N) E[max {Y - r, 0} | Y < x]`, where `Y` is the highest of
  `N` draws. For `r = 0` it is the strategy of Proposition 11.3.
* `knockoutBid_hasDerivAt`: the derivative of the strategy (p. 167), and `knockoutBid_identity`: the
  identity on which the equilibrium rests.

With `r > 0` all members with values up to `r` bid zero. A winner with a value below `r` does not
buy the object. That the strategy is an equilibrium is proved in the next module.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}

/-! ### The agreement is not self-enforcing -/

/-- **p. 166** (Krishna): in a first-price auction the agreement is not self-enforcing. The cartel
lets one member `k` bid the reserve price `r`, and the others submit bids below `r`. Then `k` gets
the object at the price `r`. But any other member `i` with a value `x_i > r` gets nothing, and by a
bid `b` slightly above `r`, `r < b < x_i`, he wins the object for sure and has a profit of
`x_i - b > 0`. -/
theorem claim_11_first_price_cheating {b : ι → ℝ} {i k : ι} (hik : i ≠ k) (hk : b k = r)
    (hb : ∀ j, j ≠ k → b j < r) {v : ℝ} :
    (∀ x, (firstPrice ι r).payoff b k x = x - r) ∧ (firstPrice ι r).payoff b i v = 0 ∧
      ∀ c, r < c → c < v → (firstPrice ι r).payoff (Function.update b i c) i v = v - c ∧
        0 < v - c := by
  refine ⟨fun x => ?_, ?_, fun c hc hcv => ⟨?_, by linarith⟩⟩
  · rw [firstPrice_payoff, winProb_of_forall_lt hk.ge fun j hj => hk ▸ hb j hj, hk, one_mul]
  · rw [firstPrice_payoff, winProb_of_lt_reserve (hb i hik), zero_mul]
  · rw [firstPrice_payoff, Function.update_self, winProb_of_forall_lt, one_mul]
    · rw [Function.update_self]; exact hc.le
    · intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      by_cases hjk : j = k
      · rw [hjk, hk]; exact hc
      · exact (hb j hjk).trans hc

/-! ### The knockout -/

variable (ι) in
/-- **p. 167** (Krishna): the first-price preauction knockout. The highest bidder wins the right to
represent the cartel and pays his bid to every other member; each loser receives the highest bid.
Bids are nonnegative; a negative bid cannot win. -/
noncomputable def firstPricePakt : Format ι where
  reserve := 0
  payWin b i := (Fintype.card ι - 1) * b i
  payLose b i := -max 0 (highestRival b i)

theorem firstPricePakt_isMeasurable : (firstPricePakt ι).IsMeasurable where
  win i := (measurable_pi_apply i).const_mul _
  lose i := (measurable_const.max (measurable_highestRival i)).neg

theorem firstPricePakt_payoff (b : ι → ℝ) (i : ι) (v : ℝ) :
    (firstPricePakt ι).payoff b i v = winProb 0 b i * (v - (Fintype.card ι - 1) * b i) +
      (1 - winProb 0 b i) * max 0 (highestRival b i) := by
  simp only [Format.payoff, firstPricePakt]
  ring

/-- **p. 168** (Krishna): the budget is always balanced: the payments of the members in the
first-price knockout add up to zero for all bids, whatever they are. -/
theorem claim_11_pakt_balanced [Nontrivial ι] (b : ι → ℝ) :
    ∑ i, (firstPricePakt ι).payment b i = 0 := by
  by_cases h : ∃ i, 0 ≤ b i
  · obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
    have hm' : ∀ j, b j ≤ b m := fun j => hm j (Finset.mem_univ j)
    have hm0 : 0 ≤ b m := by obtain ⟨i, hi⟩ := h; exact hi.trans (hm' i)
    have h1 : ∀ i, (firstPricePakt ι).payment b i =
        winProb 0 b i * (Fintype.card ι * b m) - b m := fun i => by
      simp only [Format.payment, firstPricePakt]
      by_cases hi : i ∈ winners 0 b
      · have hbi : b i = b m := le_antisymm (hm' i) ((mem_winners.1 hi).2 m)
        by_cases hu : ∃ j, j ≠ i ∧ b j = b m
        · obtain ⟨j, hj, hjm⟩ := hu
          have h2 : highestRival b i = b m := le_antisymm
            ((highestRival_le_iff b i _).2 fun k _ => hm' k) (hjm ▸ le_highestRival b hj)
          rw [h2, max_eq_right hm0, hbi]; ring
        · push Not at hu
          have h3 : winProb 0 b i = 1 := winProb_of_forall_lt (mem_winners.1 hi).1 fun j hj =>
            hbi ▸ lt_of_le_of_ne (hm' j) (hu j hj)
          rw [h3, hbi]; ring
      · have hmi : m ≠ i := fun e => hi (e ▸ mem_winners.2 ⟨hm0, hm'⟩)
        have h2 : highestRival b i = b m := le_antisymm
          ((highestRival_le_iff b i _).2 fun k _ => hm' k) (le_highestRival b hmi)
        rw [winProb_of_notMem hi, h2, max_eq_right hm0]; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_winProb h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · push Not at h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Format.payment, firstPricePakt, winProb_eq_zero_of_forall_lt h i,
      max_eq_left ((highestRival_le_iff b i 0).2 fun j _ => (h j).le)]
    ring

/-! ### The strategy -/

/-- The equilibrium strategy in the first-price knockout when the reserve price at the main auction
is `r`: `β(x) = (1/N) E[max {Y - r, 0} | Y < x]`, where `Y = Y_1^{(N)}` is the highest of `N`
independent draws. -/
noncomputable def knockoutBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  1 / N * ∫ y, max (y - r) 0 ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x))

/-- With `r = 0` it is `(1/N) E[Y_1^{(N)} | Y_1^{(N)} < x]` (Krishna, p. 167). -/
theorem knockoutBid_zero (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    knockoutBid D N 0 x =
      1 / N * ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x)) := by
  rw [knockoutBid]
  congr 1
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂(orderStatLaw D.law N 1), 0 ≤ y := by
    rw [← highestDist_law D hN]
    exact (highestDist D N hN).ae_mem_openSupport.mono fun y hy => hy.1.le
  have h2 : ∀ᵐ y ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x)), 0 ≤ y :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le h1
  exact h2.mono fun y hy => by simp [max_eq_left hy]

theorem knockoutBid_of_nonpos (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    knockoutBid D N r x = 0 := by
  have h : orderStatLaw D.law N 1 (Set.Iio x) = 0 := by
    rw [← highestDist_law D hN]
    refine measure_mono_null (t := {y | ¬ y ∈ openSupport (highestDist D N hN).ω})
      (fun y hy h => ?_) (ae_iff.1 (highestDist D N hN).ae_mem_openSupport)
    have h1 : 0 < y := h.1
    have h2 : y < x := hy
    linarith
  rw [knockoutBid, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h, integral_zero_measure,
    mul_zero]

/-- `N F(x)^N β(x) = ∫_0^x max {y - r, 0} N F(y)^{N-1} f(y) dy`. -/
theorem knockoutBid_mul (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    N * D.F x ^ N * knockoutBid D N r x =
      ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, knockoutBid_of_nonpos D hN r le_rfl]; simp
  have hF : 0 < D.F x ^ N := pow_pos (D.F_pos h) _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (highestDist D N hN).condBelow_eq_cond (fun y => max (y - r) 0) hx
  rw [highestDist_law] at h1
  rw [knockoutBid, ← h1, ValueDist.condBelow, highestDist_F]
  change N * D.F x ^ N * (1 / N * (1 / D.F x ^ N *
    ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y)) = _
  field_simp

theorem knockout_intervalIntegrable (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun y => g y * highestPDF D m y) volume a b :=
  ((highestPDF_integrable D hm).1.intervalIntegrable).continuousOn_mul hg

theorem continuous_gain (r : ℝ) : Continuous fun y : ℝ => max (y - r) 0 :=
  (continuous_id.sub continuous_const).max continuous_const

theorem integral_highestPDF (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ∫ y in a..b, highestPDF D m y = D.F b ^ m - D.F a ^ m := by
  have h := (highestDist D m hm).F_sub_F a b
  rw [highestDist_F, highestDist_F] at h
  exact h.symm

/-- The bids are between `0` and `max {x - r, 0} / N`. -/
theorem knockoutBid_mem (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ knockoutBid D N r x ∧ N * knockoutBid D N r x ≤ max (x - r) 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)
  rcases hx.eq_or_lt with h | h
  · rw [← h, knockoutBid_of_nonpos D hN r le_rfl, mul_zero]; exact le_max_right _ _
  have hF : 0 < D.F x ^ N := pow_pos (D.F_pos h) _
  have h1 : ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y ≤
      ∫ y in (0 : ℝ)..x, max (x - r) 0 * highestPDF D N y :=
    intervalIntegral.integral_mono_on hx
      (knockout_intervalIntegrable D hN (continuous_gain r).continuousOn)
      (knockout_intervalIntegrable D hN continuousOn_const) fun y hy =>
        mul_le_mul_of_nonneg_right (max_le_max (by linarith [hy.2]) le_rfl)
          (highestPDF_nonneg D N y)
  rw [intervalIntegral.integral_const_mul, integral_highestPDF D hN, D.F_zero, ← knockoutBid_mul
    D hN r hx, zero_pow (by omega), sub_zero] at h1
  refine le_of_mul_le_mul_right ?_ hF
  linarith

theorem knockoutBid_nonneg (D : ValueDist) (N : ℕ) (r x : ℝ) : 0 ≤ knockoutBid D N r x :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)

/-- A member with a value of at most `r` bids zero. -/
theorem knockoutBid_of_le (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≤ r) :
    knockoutBid D N r x = 0 := by
  rcases le_or_gt x 0 with h | h
  · exact knockoutBid_of_nonpos D hN r h
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := knockoutBid_mem D hN r h.le
    rw [max_eq_right (by linarith : x - r ≤ 0)] at h1
    nlinarith [h1.1, h1.2]

/-- The bids are strictly increasing in the values above `r`. -/
theorem knockoutBid_strict (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) {x x' : ℝ}
    (hx' : x' ∈ closedSupport D.ω) (hr' : r < x') (h : x < x') :
    knockoutBid D N r x < knockoutBid D N r x' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- it suffices to treat `x ≥ r`
  have key : ∀ x, r ≤ x → x < x' → knockoutBid D N r x < knockoutBid D N r x' := fun x hrx h => by
    have hx0 : 0 ≤ x := hr.trans hrx
    have hF : 0 < D.F x' ^ N := pow_pos (D.F_pos (hx0.trans_lt h)) _
    have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hN
      (continuous_gain r).continuousOn
    have h1 := knockoutBid_mul D hN r hx0
    have h2 := knockoutBid_mul D hN r (hx0.trans h.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hw 0 x) (hw x x'), ← h1] at h2
    have h3 : 0 < ∫ y in x..x', (max (y - r) 0 - max (x - r) 0) * highestPDF D N y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (knockout_intervalIntegrable D hN ((continuous_gain r).sub continuous_const).continuousOn)
        (fun y hy => mul_pos ?_ ?_) h
      · rw [max_eq_left (by linarith [hy.1]), max_eq_left (by linarith)]; linarith [hy.1]
      · exact (highestDist D N hN).f_pos_of_mem ⟨hx0.trans_lt hy.1,
          (EReal.coe_lt_coe_iff.2 hy.2).trans_le hx'.2⟩
    simp only [sub_mul] at h3
    rw [intervalIntegral.integral_sub (hw x x') (knockout_intervalIntegrable D hN
      continuousOn_const), intervalIntegral.integral_const_mul, integral_highestPDF D hN] at h3
    have h4 := (knockoutBid_mem D hN r hx0).2
    have h5 : D.F x ^ N ≤ D.F x' ^ N := pow_le_pow_left₀ (D.F_nonneg x) (D.F_mono h.le) N
    have h6 : N * D.F x' ^ N * knockoutBid D N r x < N * D.F x' ^ N * knockoutBid D N r x' := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h5)]
    exact lt_of_mul_lt_mul_left h6 (by positivity)
  rcases le_or_gt r x with h' | h'
  · exact key x h' h
  · rw [knockoutBid_of_le D hN h'.le, ← knockoutBid_of_le D hN (le_refl r)]
    exact key r le_rfl hr'

theorem knockoutBid_monotoneOn (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) :
    MonotoneOn (knockoutBid D N r) (closedSupport D.ω) := fun x _ x' hx' h => by
  rcases h.eq_or_lt with e | h
  · rw [e]
  · rcases le_or_gt x' r with h1 | h1
    · rw [knockoutBid_of_le D hN h1, knockoutBid_of_le D hN (h.le.trans h1)]
    · exact (knockoutBid_strict D hN hr hx' h1 h).le

theorem knockoutBid_continuousOn (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) :
    ContinuousOn (knockoutBid D N r) (Set.Ici 0) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro x hx
  rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h | h
  · -- at zero: `0 ≤ N β(x) ≤ max {x - r, 0}`
    subst h
    have h1 : Filter.Tendsto (fun x : ℝ => 1 / N * max (x - r) 0) (nhdsWithin 0 (Set.Ici 0))
        (nhds 0) := by
      have := ((continuous_gain r).const_mul (1 / (N : ℝ))).tendsto 0
      rw [max_eq_right (by linarith : 0 - r ≤ 0), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    change Filter.Tendsto _ _ (nhds (knockoutBid D N r 0))
    rw [knockoutBid_of_nonpos D hN r le_rfl]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Filter.Eventually.of_forall fun y => knockoutBid_nonneg D N r y) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h2 := (knockoutBid_mem D hN r hy).2
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN0]
    linarith
  · have h1 : ∀ᶠ y in nhds x, (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) /
        (N * D.F y ^ N) = knockoutBid D N r y := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      have hF : 0 < D.F y ^ N := pow_pos (D.F_pos hy) _
      rw [← knockoutBid_mul D hN r (le_of_lt hy)]
      field_simp
    have h2 : Continuous fun y => ∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t :=
      intervalIntegral.continuous_primitive (fun a b =>
        knockout_intervalIntegrable D hN (continuous_gain r).continuousOn) 0
    have h3 : ContinuousAt (fun y => (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) /
        (N * D.F y ^ N)) x :=
      h2.continuousAt.div (continuous_const.mul (D.F_continuous.pow N)).continuousAt
        (mul_pos hN0 (pow_pos (D.F_pos h) _)).ne'
    exact (h3.congr h1).continuousWithinAt

/-- **p. 167** (Krishna): the derivative of the strategy,
`β'(z) = (f(z)/F(z)) (z - r) - N (f(z)/F(z)) β(z)` for `z > r`, with `max {z - r, 0}` in general.
For `r = 0` this is the formula in the text. -/
theorem knockoutBid_hasDerivAt (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    HasDerivAt (knockoutBid D N r) (D.f z / D.F z * max (z - r) 0 -
      N * (D.f z / D.F z) * knockoutBid D N r z) z := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hz0 : 0 < z := hz.1
  have hF : 0 < D.F z := D.F_pos hz0
  have hc : ContinuousOn (fun t => max (t - r) 0 * highestPDF D N t) (openSupport D.ω) :=
    (continuous_gain r).continuousOn.mul (highestDist D N hN).f_cont
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (knockout_intervalIntegrable (a := 0) (b := z) D hN (continuous_gain r).continuousOn)
    (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
    (hc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
  have h2 := ((D.hasDerivAt_F hz).fun_pow N).const_mul (N : ℝ)
  have h3 := h1.div h2 (mul_pos hN0 (pow_pos hF _)).ne'
  have h4 : (knockoutBid D N r) =ᶠ[nhds z] fun y =>
      (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) / (N * D.F y ^ N) := by
    filter_upwards [Ioi_mem_nhds hz0] with y hy
    have hF : 0 < D.F y ^ N := pow_pos (D.F_pos hy) _
    rw [← knockoutBid_mul D hN r (le_of_lt hy)]
    field_simp
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  rw [← knockoutBid_mul D hN r hz0.le, highestPDF]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- The identity behind the equilibrium, for `z ∈ [0, ω]`: with `G = F^{N-1}` and `g = G'`,
`(N-1) G(z) β(z) + ∫_0^z β g = ∫_0^z max {y - r, 0} g(y) dy`. -/
theorem knockoutBid_identity (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (hr : 0 ≤ r) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    (N - 1) * D.F z ^ (N - 1) * knockoutBid D N r z +
        ∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y := by
  have hN1 : 1 ≤ N := by omega
  have hm : 1 ≤ N - 1 := by omega
  have hβ := knockoutBid_continuousOn D hN1 hr
  have hβz : ContinuousOn (knockoutBid D N r) (Set.Icc 0 z) := hβ.mono fun y hy => hy.1
  have i1 : ∀ y ∈ Set.Icc 0 z, IntervalIntegrable
      (fun y => knockoutBid D N r y * highestPDF D (N - 1) y) volume 0 y := fun y hy =>
    knockout_intervalIntegrable D hm (hβ.mono fun t ht => by
      rw [Set.uIcc_of_le hy.1] at ht; exact ht.1)
  have i2 : ∀ y, IntervalIntegrable
      (fun y => max (y - r) 0 * highestPDF D (N - 1) y) volume 0 y := fun y =>
    knockout_intervalIntegrable D hm (continuous_gain r).continuousOn
  set A : ℝ → ℝ := fun z => (N - 1) * D.F z ^ (N - 1) * knockoutBid D N r z +
      (∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y) -
        ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y with hA
  have hAc : ContinuousOn A (Set.Icc 0 z) := by
    refine (((continuous_const.mul (D.F_continuous.pow _)).continuousOn.mul hβz).add ?_).sub ?_
    · have := intervalIntegral.continuousOn_primitive_interval' (i1 z ⟨hz.1, le_rfl⟩)
        Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hz.1] at this
    · exact (intervalIntegral.continuous_primitive (fun a b =>
        knockout_intervalIntegrable D hm (continuous_gain r).continuousOn) 0).continuousOn
  have hAd : ∀ y ∈ Set.Ioo 0 z, HasDerivAt A 0 y := fun y hy => by
    have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hz.2⟩
    have hopen := isOpen_openSupport D.ω
    have hg : ContinuousOn (highestPDF D (N - 1)) (openSupport D.ω) :=
      (highestDist D (N - 1) hm).f_cont
    have c1 : ContinuousOn (fun t => knockoutBid D N r t * highestPDF D (N - 1) t)
        (openSupport D.ω) := (hβ.mono fun t ht => le_of_lt ht.1).mul hg
    have c2 : ContinuousOn (fun t => max (t - r) 0 * highestPDF D (N - 1) t)
        (openSupport D.ω) := (continuous_gain r).continuousOn.mul hg
    have d1 := intervalIntegral.integral_hasDerivAt_right (i1 y ⟨hy.1.le, hy.2.le⟩)
      (c1.stronglyMeasurableAtFilter hopen y hy') (c1.continuousAt (hopen.mem_nhds hy'))
    have d2 := intervalIntegral.integral_hasDerivAt_right (i2 y)
      (c2.stronglyMeasurableAtFilter hopen y hy') (c2.continuousAt (hopen.mem_nhds hy'))
    have d3 := (((D.hasDerivAt_F hy').fun_pow (N - 1)).const_mul ((N : ℝ) - 1)).mul
      (knockoutBid_hasDerivAt D hN1 r hy')
    refine ((d3.add d1).sub d2).congr_deriv ?_
    have hF : 0 < D.F y := D.F_pos hy.1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    simp only [highestPDF, show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl]
    push_cast
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hAc hAd
    intervalIntegrable_const
  have h0 : A 0 = 0 := by simp [hA, knockoutBid_of_nonpos D hN1 r le_rfl]
  rw [h0, intervalIntegral.integral_zero, sub_zero] at h
  simp only [hA] at h
  linarith

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The equilibrium of the first-price knockout

Krishna, *Auction Theory*, §11.2 (pp. 167-168).

* `proposition_11_3_reserve`: with a reserve price `r ∈ [0, ω)` at the main auction, the bid
  `β(x)` is a best reply for a member with value `x` among all bids, if the others follow `β`.
* `proposition_11_3`: the case `r = 0`, as a Bayesian-Nash equilibrium of the knockout.
* `claim_11_pakt_derivative`: the formulas for the expected profit on pp. 167-168.
* `claim_11_pakt_payoff`: every member gets what he gets in the first-price auction without
  collusion plus the same positive constant.
* `claim_11_pakt_efficient`: the winner has the highest value.

The text only compares the bids `β(z)`. The theorems also cover negative bids and bids that are
higher than any bid of the others. Finite means are assumed, so that the expected receipts exist.
With `r > 0` there are ties at the bid zero.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}

/-! ### The payoff at given bids -/

/-- The payoff of a member in the knockout when the highest bid of the others is `M ≥ 0`. -/
theorem pakt_cases [Nontrivial ι] {b : ι → ℝ} {i : ι} (hM : 0 ≤ highestRival b i) (v : ℝ) :
    (b i < 0 → (firstPricePakt ι).payoff b i v = highestRival b i) ∧
      (0 ≤ b i → highestRival b i < b i →
        (firstPricePakt ι).payoff b i v = v - (Fintype.card ι - 1) * b i) ∧
      (b i < highestRival b i → (firstPricePakt ι).payoff b i v = highestRival b i) := by
  rw [firstPricePakt_payoff, max_eq_right hM]
  refine ⟨fun h => ?_, fun h0 h => ?_, fun h => ?_⟩
  · rw [winProb_of_lt_reserve h]; ring
  · rw [winProb_of_forall_lt h0 ((highestRival_lt_iff b i _).1 h)]; ring
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (hj ▸ h)]; ring

/-- The bids `β(z)` for `z ∈ [r, ω]`, and the bids above all of them, are all the nonnegative
bids. -/
theorem knockoutBid_cover (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hrω : (r : EReal) < D.ω) {b : ℝ} (hb : 0 ≤ b) :
    (∃ z ∈ closedSupport D.ω, r ≤ z ∧ knockoutBid D N r z = b) ∨
      ∀ y ∈ openSupport D.ω, knockoutBid D N r y < b := by
  by_cases h : ∀ y ∈ openSupport D.ω, knockoutBid D N r y < b
  · exact Or.inr h
  · push Not at h
    obtain ⟨y, hy, hle⟩ := h
    left
    by_cases hyr : r ≤ y
    · obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hyr
        ((knockoutBid_continuousOn D hN hr).mono fun t ht => hr.trans ht.1)
        (show b ∈ Set.Icc (knockoutBid D N r r) (knockoutBid D N r y) from
          ⟨by rwa [knockoutBid_of_le D hN le_rfl], hle⟩)
      exact ⟨z, ⟨hr.trans hz.1, (EReal.coe_le_coe_iff.2 hz.2).trans hy.2.le⟩, hz.1, hzb⟩
    · refine ⟨r, ⟨hr, hrω.le⟩, le_rfl, ?_⟩
      rw [knockoutBid_of_le D hN (not_le.1 hyr).le] at hle
      rw [knockoutBid_of_le D hN le_rfl]
      exact le_antisymm hb hle

/-! ### Expected payoffs -/

/-- `B = E[β(Y_1^{(N-1)})]`, the expected receipts of a member who never wins the knockout. -/
noncomputable def knockoutReceipt (D : ValueDist) (N : ℕ) (r : ℝ) : ℝ :=
  ∫ y, knockoutBid D N r y ∂(orderStatLaw D.law (N - 1) 1)

/-- The expected payoff in the knockout of a member with the gain `v` from the object who bids as if
his value were `z`: `B + G(z) v - ∫_0^z max {y - r, 0} g(y) dy`, where `G = F^{N-1}` and `g = G'`.
-/
noncomputable def knockoutValue (D : ValueDist) (N : ℕ) (r z v : ℝ) : ℝ :=
  knockoutReceipt D N r + D.F z ^ (N - 1) * v -
    ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y

theorem knockoutBid_integrable {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (hr : 0 ≤ r) :
    Integrable (knockoutBid D N r) (highestDist D (N - 1) (by omega)).law := by
  have hm : 1 ≤ N - 1 := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine Integrable.mono' (highestDist_integrable D hD hm)
    (aemeasurable_of_monotoneOn (D := highestDist D (N - 1) hm)
      (knockoutBid_monotoneOn D (by omega) hr)).aestronglyMeasurable ?_
  filter_upwards [(highestDist D (N - 1) hm).ae_mem_openSupport] with y hy
  have hy0 : 0 < y := hy.1
  have h1 := knockoutBid_mem D (by omega : 1 ≤ N) r hy0.le
  rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
  have h2 : max (y - r) 0 ≤ y := max_le (by linarith) hy0.le
  nlinarith [h1.1, h1.2, mul_nonneg (sub_nonneg.2 hN1) h1.1]

/-- The expected payoff written with the bid: `G(z) (v - (N-1) β(z)) + ∫_{y ≥ z} β(y) dG(y)`
(Krishna, p. 167). -/
theorem knockoutValue_eq {D : ValueDist} (hD : Integrable (fun x => x) D.law) {N : ℕ}
    (hN : 2 ≤ N) (hr : 0 ≤ r) {z : ℝ} (hz : z ∈ closedSupport D.ω) (v : ℝ) :
    knockoutValue D N r z v = D.F z ^ (N - 1) * (v - (N - 1) * knockoutBid D N r z) +
        ∫ y in Set.Ici z, knockoutBid D N r y ∂(highestDist D (N - 1) (by omega)).law ∧
      knockoutValue D N r z v =
        ∫ y, (if y < z then v - (N - 1) * knockoutBid D N r z else knockoutBid D N r y)
          ∂(highestDist D (N - 1) (by omega)).law ∧
      Integrable (fun y => if y < z then v - (N - 1) * knockoutBid D N r z else
        knockoutBid D N r y) (highestDist D (N - 1) (by omega)).law := by
  have hm : 1 ≤ N - 1 := by omega
  set E := highestDist D (N - 1) hm with hE
  have := E.isProbabilityMeasure_law
  have hβ : Integrable (knockoutBid D N r) E.law := knockoutBid_integrable hD hN hr
  have h1 := knockoutBid_identity D hN hr hz
  have h2 : ∫ y in Set.Iio z, knockoutBid D N r y ∂E.law =
      ∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y :=
    E.setIntegral_law_Iio _ hz.1
  have h3 := integral_add_compl (measurableSet_Iio (a := z)) hβ
  rw [Set.compl_Iio, h2] at h3
  have h4 : knockoutReceipt D N r = ∫ y, knockoutBid D N r y ∂E.law := by
    rw [knockoutReceipt, hE, highestDist_law]
  have hfst : knockoutValue D N r z v = D.F z ^ (N - 1) * (v - (N - 1) * knockoutBid D N r z) +
      ∫ y in Set.Ici z, knockoutBid D N r y ∂E.law := by
    rw [knockoutValue, h4, ← h3, ← h1]; ring
  have h5 : (fun y => if y < z then v - (N - 1) * knockoutBid D N r z else
      knockoutBid D N r y) = fun y =>
        (Set.Iio z).indicator (fun _ => v - (N - 1) * knockoutBid D N r z) y +
          (Set.Ici z).indicator (knockoutBid D N r) y := by
    funext y
    by_cases hy : y < z
    · simp [hy]
    · simp [hy, not_lt.1 hy]
  have i1 : Integrable ((Set.Iio z).indicator fun _ => v - (N - 1) * knockoutBid D N r z) E.law :=
    (integrable_const _).indicator measurableSet_Iio
  have i2 : Integrable ((Set.Ici z).indicator (knockoutBid D N r)) E.law :=
    hβ.indicator measurableSet_Ici
  refine ⟨hfst, ?_, ?_⟩
  · rw [hfst, h5, integral_add i1 i2, integral_indicator measurableSet_Iio,
      integral_indicator measurableSet_Ici, setIntegral_const, E.law_real_Iio, hE, highestDist_F,
      smul_eq_mul]
  · rw [h5]; exact i1.add i2

/-- The others' highest bid is `β(Y)`, where `Y` is their highest value. -/
theorem knockout_rival [Nontrivial ι] (D : ValueDist) (hr : 0 ≤ r) (i : ι) (b : ℝ) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), highestRival y i ∈ openSupport D.ω ∧
      highestRival (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i =
        knockoutBid D (Fintype.card ι) r (highestRival y i) := by
  have := D.isProbabilityMeasure_law
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ : ι => D.law) (j := j) D.ae_mem_openSupport
  filter_upwards [hall] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
  refine ⟨hj ▸ hy j, ?_⟩
  rw [highestRival_update]
  exact highestRival_comp (knockoutBid_monotoneOn D Fintype.card_pos hr)
    (fun j => openSupport_subset_closedSupport _ (hy j)) i

theorem measurePreserving_rival [Nontrivial ι] (D : ValueDist) (i : ι) :
    MeasurePreserving (fun y : ι → ℝ => highestRival y i) (Measure.pi fun _ : ι => D.law)
      (highestDist D (Fintype.card ι - 1)
        (by have := Fintype.one_lt_card (α := ι); omega)).law :=
  ⟨measurable_highestRival i, by rw [map_highestRival, highestDist_law]⟩

/-- Expected payoffs in the knockout exist. -/
theorem knockout_payoff_integrable [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (hr : 0 ≤ r) (i : ι) (v b : ℝ) :
    Integrable (fun y => (firstPricePakt ι).payoff (Function.update (fun j =>
      knockoutBid D (Fintype.card ι) r (y j)) i b) i v) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβm : AEMeasurable (knockoutBid D (Fintype.card ι) r) D.law :=
    aemeasurable_of_monotoneOn (knockoutBid_monotoneOn D (by omega) hr)
  have h1 := (measurePreserving_rival (ι := ι) D i).integrable_comp_of_integrable
    (knockoutBid_integrable hD hN hr)
  refine Integrable.mono' ((integrable_const |v - (Fintype.card ι - 1) * b|).add h1)
    ((firstPricePakt_isMeasurable.payoff i).comp_aemeasurable
      ((aemeasurable_bids (μ := fun _ : ι => D.law) (fun _ => hβm) i b).prodMk
        aemeasurable_const)).aestronglyMeasurable ?_
  filter_upwards [knockout_rival (ι := ι) D hr i b] with y hy
  have h2 := knockoutBid_nonneg D (Fintype.card ι) r (highestRival y i)
  rw [firstPricePakt_payoff, hy.2, max_eq_right h2, Function.update_self]
  set p := winProb 0 (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i
  have hp0 : 0 ≤ p := winProb_nonneg _ _ _
  have hp1 : p ≤ 1 := winProb_le_one _ _ _
  change |_| ≤ |_| + knockoutBid D (Fintype.card ι) r (highestRival y i)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_of_le_one_left (abs_nonneg _) hp1
  · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hp1) h2)]
    exact mul_le_of_le_one_left h2 (by linarith)

/-- The expected payoff from the bid `β(z)`, `z ∈ [r, ω]`, of a member with the gain `v ≥ 0`. It is
`knockoutValue D N r z v` for `z > r`, and at most that for `z = r`, when the bid is zero and may be
tied. -/
theorem knockout_interim [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hr : 0 ≤ r) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω) (hrz : r ≤ z) {v : ℝ} (hv : 0 ≤ v) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r z) ≤
          knockoutValue D (Fintype.card ι) r z v ∧
      (r < z ∨ v = 0 → (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r z) =
          knockoutValue D (Fintype.card ι) r z v) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN1 : 1 ≤ Fintype.card ι := by omega
  set β := knockoutBid D (Fintype.card ι) r with hβ
  obtain ⟨-, h1, h2⟩ := knockoutValue_eq hD hN hr hz v
  have hmp := measurePreserving_rival (ι := ι) D i
  have h3 := hmp.integrable_comp_of_integrable h2
  have h4 := integral_map (μ := Measure.pi fun _ : ι => D.law) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact h2.aestronglyMeasurable)
  rw [hmp.map_eq] at h4
  have hne : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), highestRival y i ≠ z := by
    have h5 := (highestDist D (Fintype.card ι - 1) (by omega)).noAtoms_law
    exact hmp.quasiMeasurePreserving.ae
      (Measure.ae_ne _ z)
  have key : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      (firstPricePakt ι).payoff (Function.update (fun j => β (y j)) i (β z)) i v ≤
          (if highestRival y i < z then v - (Fintype.card ι - 1) * β z else
            β (highestRival y i)) ∧
        (r < z ∨ v = 0 → (firstPricePakt ι).payoff
          (Function.update (fun j => β (y j)) i (β z)) i v =
            if highestRival y i < z then v - (Fintype.card ι - 1) * β z else
              β (highestRival y i)) := by
    filter_upwards [knockout_rival (ι := ι) D hr i (β z), hne] with y hy hyz
    have h0 : 0 ≤ β (highestRival y i) := knockoutBid_nonneg D _ r _
    have hz0 : 0 ≤ β z := knockoutBid_nonneg D _ r _
    have hc := pakt_cases (b := Function.update (fun j => β (y j)) i (β z)) (i := i)
      (by rw [hy.2]; exact h0) v
    rw [hy.2, Function.update_self] at hc
    rcases lt_or_gt_of_ne hyz with h | h
    · simp only [h, ↓reduceIte]
      rcases hrz.eq_or_lt with e | hrz'
      · -- a bid of zero: there may be ties
        have hz' : β z = 0 := by rw [hβ, ← e]; exact knockoutBid_of_le D hN1 le_rfl
        have hY : knockoutBid D (Fintype.card ι) r (highestRival y i) = 0 :=
          knockoutBid_of_le D hN1 (by linarith)
        rw [firstPricePakt_payoff, hy.2, hY, Function.update_self, hz']
        simp only [mul_zero, sub_zero, max_self, add_zero]
        refine ⟨mul_le_of_le_one_left hv (winProb_le_one _ _ _), fun h' => ?_⟩
        rcases h' with h' | h'
        · exact absurd h' (by linarith)
        · rw [h', mul_zero]
      · have h5 := hc.2.1 hz0 (knockoutBid_strict D hN1 hr hz hrz' h)
        exact ⟨h5.le, fun _ => h5⟩
    · simp only [not_lt.2 h.le, ↓reduceIte]
      have h5 := hc.2.2 (knockoutBid_strict D hN1 hr (openSupport_subset_closedSupport _ hy.1)
        (hrz.trans_lt h) h)
      exact ⟨h5.le, fun _ => h5⟩
  rw [h1, h4]
  exact ⟨integral_mono_ae (knockout_payoff_integrable hD hr i v _) h3 (key.mono fun y hy => hy.1),
    fun h => integral_congr_ae (key.mono fun y hy => hy.2 h)⟩

/-- Among the reports `z ∈ [r, ω]` the honest one is best: the profit from the report `z` falls
short of the maximum by `∫_z^x (x - y) g(y) dy ≥ 0`. -/
theorem knockoutValue_le (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (r x z : ℝ) :
    knockoutValue D N r z (max (x - r) 0) ≤ knockoutValue D N r (max x r) (max (x - r) 0) := by
  have hm : 1 ≤ N - 1 := by omega
  have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (continuous_gain r).continuousOn
  have hg : ∀ a b, IntervalIntegrable (fun y => max (x - r) 0 * highestPDF D (N - 1) y) volume
    a b := fun a b => knockout_intervalIntegrable D hm continuousOn_const
  set a := max x r with ha
  have h1 : knockoutValue D N r a (max (x - r) 0) - knockoutValue D N r z (max (x - r) 0) =
      ∫ y in z..a, (max (x - r) 0 - max (y - r) 0) * highestPDF D (N - 1) y := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (hg z a) (hw z a), intervalIntegral.integral_const_mul,
      integral_highestPDF D hm, knockoutValue, knockoutValue,
      ← intervalIntegral.integral_add_adjacent_intervals (hw 0 z) (hw z a)]
    ring
  have h2 : 0 ≤ ∫ y in z..a, (max (x - r) 0 - max (y - r) 0) * highestPDF D (N - 1) y := by
    rcases le_total z a with h | h
    · refine intervalIntegral.integral_nonneg h fun y hy =>
        mul_nonneg (sub_nonneg.2 (max_le ?_ (le_max_right _ _))) (highestPDF_nonneg D _ y)
      rcases le_max_iff.1 hy.2 with h3 | h3
      · exact (by linarith : y - r ≤ x - r).trans (le_max_left _ _)
      · exact (by linarith : y - r ≤ 0).trans (le_max_right _ _)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg h fun y hy => ?_
      rw [← neg_mul]
      refine mul_nonneg ?_ (highestPDF_nonneg D _ y)
      have h3 : max (x - r) 0 ≤ max (y - r) 0 :=
        max_le_max (by linarith [(le_max_left x r).trans hy.1]) le_rfl
      linarith
  linarith

/-! ### Proposition 11.3 -/

/-- **Proposition 11.3** (Krishna, p. 167), extended to a reserve price `r ∈ [0, ω)` at the main
auction, as the text suggests. All `N ≥ 2` bidders are in the cartel, and the winner of the knockout
can buy the object at the price `r`, so that winning is worth `max {x - r, 0}` to him. If the others
follow `β(x) = (1/N) E[max {Y_1^{(N)} - r, 0} | Y_1^{(N)} < x]`, the bid `β(x)` maximizes the
expected payoff of a member with value `x` over all bids `b`. -/
theorem proposition_11_3_reserve [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (hr : 0 ≤ r) (hrω : (r : EReal) < D.ω) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (b : ℝ) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0) b ≤
      (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0)
          (knockoutBid D (Fintype.card ι) r x) ∧
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i (max (x - r) 0)
          (knockoutBid D (Fintype.card ι) r x) =
      knockoutValue D (Fintype.card ι) r (max x r) (max (x - r) 0) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN1 : 1 ≤ Fintype.card ι := by omega
  have hrS : r ∈ closedSupport D.ω := ⟨hr, hrω.le⟩
  set v := max (x - r) 0 with hv
  have hv0 : 0 ≤ v := le_max_right _ _
  have heq : (firstPricePakt ι).interimPayoff (fun _ => D.law)
      (fun _ => knockoutBid D (Fintype.card ι) r) i v (knockoutBid D (Fintype.card ι) r x) =
        knockoutValue D (Fintype.card ι) r (max x r) v := by
    rcases le_or_gt x r with h | h
    · rw [max_eq_right h, knockoutBid_of_le D hN1 h, ← knockoutBid_of_le D hN1 (le_refl r)]
      exact (knockout_interim hD hr i hrS le_rfl hv0).2
        (Or.inr (by rw [hv]; exact max_eq_right (by linarith)))
    · rw [max_eq_left h.le]
      exact (knockout_interim hD hr i hx h.le hv0).2 (Or.inl h)
  refine ⟨?_, heq⟩
  rw [heq]
  have hle : ∀ z, r ≤ z → knockoutValue D (Fintype.card ι) r z v ≤
      knockoutValue D (Fintype.card ι) r (max x r) v := fun z _ => knockoutValue_le D hN r x z
  rcases lt_or_ge b 0 with hb | hb
  · -- a negative bid never wins
    refine le_trans (le_of_eq ?_) ((knockout_interim hD hr i hrS le_rfl le_rfl).1.trans
      (le_trans ?_ (hle r le_rfl)))
    · refine integral_congr_ae ?_
      filter_upwards [knockout_rival (ι := ι) D hr i b, knockout_rival (ι := ι) D hr i
        (knockoutBid D (Fintype.card ι) r r)] with y hy hy'
      have h0 := knockoutBid_nonneg D (Fintype.card ι) r (highestRival y i)
      have h1 := (pakt_cases (b := Function.update (fun j =>
        knockoutBid D (Fintype.card ι) r (y j)) i b) (i := i) (by rw [hy.2]; exact h0) v).1
          (by rw [Function.update_self]; exact hb)
      have h2 := pakt_cases (b := Function.update (fun j =>
        knockoutBid D (Fintype.card ι) r (y j)) i (knockoutBid D (Fintype.card ι) r r))
          (i := i) (by rw [hy'.2]; exact h0) 0
      change (firstPricePakt ι).payoff _ i v = (firstPricePakt ι).payoff _ i 0
      rw [h1, hy.2]
      rw [hy'.2, Function.update_self, knockoutBid_of_le D hN1 (le_refl r)] at h2
      rcases h0.eq_or_lt with h3 | h3
      · rw [firstPricePakt_payoff, hy'.2, Function.update_self,
          knockoutBid_of_le D hN1 (le_refl r), ← h3]
        simp
      · rw [knockoutBid_of_le D hN1 (le_refl r)]
        exact (h2.2.2 h3).symm
    · simp only [knockoutValue, mul_zero, add_zero]
      linarith [mul_nonneg (pow_nonneg (D.F_nonneg r) (Fintype.card ι - 1)) hv0]
  rcases knockoutBid_cover D hN1 hr hrω hb with ⟨z, hz, hrz, rfl⟩ | habove
  · exact (knockout_interim hD hr i hz hrz hv0).1.trans (hle z hrz)
  · -- `b` is higher than all bids of the others
    have h1 : (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) r) i v b = v - (Fintype.card ι - 1) * b := by
      have h2 : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), (firstPricePakt ι).payoff
          (Function.update (fun j => knockoutBid D (Fintype.card ι) r (y j)) i b) i v =
            v - (Fintype.card ι - 1) * b := by
        filter_upwards [knockout_rival (ι := ι) D hr i b] with y hy
        have h3 := (pakt_cases (b := Function.update (fun j =>
          knockoutBid D (Fintype.card ι) r (y j)) i b) (i := i)
            (by rw [hy.2]; exact knockoutBid_nonneg D _ r _) v).2.1
        rw [hy.2, Function.update_self] at h3
        exact h3 hb (habove _ hy.1)
      refine (integral_congr_ae h2).trans ?_
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    have hne := upperEnd_neBot D.ω_pos
    have hlim : Filter.Tendsto (fun z => D.F z ^ (Fintype.card ι - 1) *
        (v - (Fintype.card ι - 1) * b)) (upperEnd D.ω) (nhds (v - (Fintype.card ι - 1) * b)) := by
      simpa using (D.F_tendsto_upperEnd.pow (Fintype.card ι - 1)).mul_const
        (v - (Fintype.card ι - 1) * b)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_upperEnd hrω] with z hz
    have hzS : z ∈ openSupport D.ω := ⟨hr.trans_lt hz.1, hz.2⟩
    refine le_trans ?_ (hle z hz.1.le)
    rw [(knockoutValue_eq hD hN hr (openSupport_subset_closedSupport _ hzS) v).1]
    have h2 : 0 ≤ ∫ y in Set.Ici z, knockoutBid D (Fintype.card ι) r y
        ∂(highestDist D (Fintype.card ι - 1) (by omega)).law :=
      integral_nonneg fun y => knockoutBid_nonneg D _ r y
    have h3 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN1
    have h4 := mul_le_mul_of_nonneg_left (habove z hzS).le (sub_nonneg.2 h3)
    have h5 := mul_le_mul_of_nonneg_left
      (by linarith : v - (Fintype.card ι - 1) * b ≤
        v - (Fintype.card ι - 1) * knockoutBid D (Fintype.card ι) r z)
      (pow_nonneg (D.F_nonneg z) (Fintype.card ι - 1))
    linarith

/-- **Proposition 11.3** (Krishna, p. 167). Suppose that all `N ≥ 2` bidders, with values drawn
independently from the same distribution `F` with a finite mean, are in the cartel, and that the
reserve price is zero. The strategy

`β(x) = (1/N) E[Y_1^{(N)} | Y_1^{(N)} < x]`

is a symmetric equilibrium of the first-price knockout: `β(x)` is optimal among all bids. -/
theorem proposition_11_3 [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    (firstPricePakt ι).IsSymmetricEq D fun x => 1 / (Fintype.card ι : ℝ) *
      ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (Fintype.card ι) 1) (Set.Iio x)) := by
  have hN1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h : (fun x => 1 / (Fintype.card ι : ℝ) * ∫ y, y ∂(ProbabilityTheory.cond
      (orderStatLaw D.law (Fintype.card ι) 1) (Set.Iio x))) = knockoutBid D (Fintype.card ι) 0 :=
    funext fun x => (knockoutBid_zero D hN1 x).symm
  rw [h, Format.isSymmetricEq_iff firstPricePakt_isMeasurable
    (aemeasurable_of_monotoneOn (knockoutBid_monotoneOn D hN1 le_rfl))]
  intro i x hx b
  have h1 := (proposition_11_3_reserve (ι := ι) hD le_rfl (by simpa using D.ω_pos) i hx b).1
  rwa [sub_zero, max_eq_left hx.1] at h1

/-! ### The formulas in the proof, and the payoffs -/

/-- `∫_0^x max {y - r, 0} g(y) dy = (x - r) G(x) - ∫_r^x G(y) dy` for `x ≥ r`. -/
theorem integral_gain_highestPDF (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (hr : 0 ≤ r) {x : ℝ}
    (hx : r ≤ x) :
    ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D m y =
      (x - r) * D.F x ^ m - ∫ y in r..x, D.F y ^ m := by
  have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (continuous_gain r).continuousOn
  have hi := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (g := fun y => y) continuousOn_id
  have hc := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hm
    (g := fun _ => r) continuousOn_const
  have hF : ∀ a b, IntervalIntegrable (fun y => D.F y ^ m) volume a b := fun a b =>
    (D.F_continuous.pow m).intervalIntegrable a b
  have h1 : ∫ y in (0 : ℝ)..r, max (y - r) 0 * highestPDF D m y = 0 := by
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hr] at hy
    change max (y - r) 0 * highestPDF D m y = 0
    rw [max_eq_right (by linarith [hy.2]), zero_mul]
  have h2 : ∫ y in r..x, max (y - r) 0 * highestPDF D m y =
      ∫ y in r..x, (y * highestPDF D m y - r * highestPDF D m y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hx] at hy
    rw [max_eq_left (by linarith [hy.1])]; ring
  have h3 : ∀ z, 0 ≤ z → ∫ y in (0 : ℝ)..z, y * highestPDF D m y =
      z * D.F z ^ m - ∫ y in (0 : ℝ)..z, D.F y ^ m := fun z hz => by
    have h := (highestDist D m hm).integral_id_mul_f hz
    simp only [highestDist_F] at h
    exact h
  have h4 := h3 x (hr.trans hx)
  have h5 := h3 r hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x), h5,
    ← intervalIntegral.integral_add_adjacent_intervals (hF 0 r) (hF r x)] at h4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw 0 r) (hw r x), h1, h2,
    intervalIntegral.integral_sub (hi r x) (hc r x), intervalIntegral.integral_const_mul,
    integral_highestPDF D hm]
  linarith

/-- Every member of the cartel is better off than without collusion, by the same amount
`E[β(Y_1^{(N-1)})] > 0`, at every value `x` (`r = 0`). So the first-price knockout is individually
rational for the members, in addition to being efficient and balanced. -/
theorem claim_11_pakt_payoff [Nontrivial ι] {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 x) =
      (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) +
        knockoutReceipt D (Fintype.card ι) 0 ∧ 0 < knockoutReceipt D (Fintype.card ι) 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : 1 ≤ Fintype.card ι - 1 := by omega
  constructor
  · have h1 := (proposition_11_3_reserve (ι := ι) hD le_rfl (by simpa using D.ω_pos) i hx 0).2
    rw [sub_zero, max_eq_left hx.1] at h1
    rw [h1, proposition_2_2_profit D i hx, knockoutValue, integral_gain_highestPDF D hm le_rfl hx.1]
    ring
  · set E := highestDist D (Fintype.card ι - 1) hm with hE
    have := E.isProbabilityMeasure_law
    have h1 : knockoutReceipt D (Fintype.card ι) 0 =
        ∫ y, knockoutBid D (Fintype.card ι) 0 y ∂E.law := by
      rw [knockoutReceipt, hE, highestDist_law]
    have h0 : 0 ≤ᵐ[E.law] knockoutBid D (Fintype.card ι) 0 :=
      Filter.Eventually.of_forall fun y => knockoutBid_nonneg D _ 0 y
    have hint : Integrable (knockoutBid D (Fintype.card ι) 0) E.law :=
      knockoutBid_integrable hD hN le_rfl
    rw [h1]
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => ?_
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1 h.symm
    have h3 : ∀ᵐ y ∂E.law, False := by
      filter_upwards [h2, E.ae_mem_openSupport] with y hy hyS
      have hy0 : 0 < y := hyS.1
      have h4 := knockoutBid_strict D (by omega : 1 ≤ Fintype.card ι) le_rfl
        (openSupport_subset_closedSupport _ hyS) hy0 hy0
      rw [knockoutBid_of_nonpos D (by omega) 0 le_rfl, hy] at h4
      exact lt_irrefl _ h4
    exact IsProbabilityMeasure.ne_zero E.law (by simpa using h3)

/-- **pp. 167-168** (Krishna), with `r = 0`: the expected profit of a member with value `x` who bids
`β(z)` is `Π(z, x) = G(z) (x - (N-1) β(z)) + ∫_z^ω β(y) g(y) dy`, and
`∂Π/∂z = (N-1) F(z)^{N-2} f(z) (x - z)`. The upper limit of the integral is printed as `1`. -/
theorem claim_11_pakt_derivative [Nontrivial ι] {D : ValueDist}
    (hD : Integrable (fun x => x) D.law) (i : ι) {x : ℝ} (hx : 0 ≤ x) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z) =
      D.F z ^ (Fintype.card ι - 1) *
          (x - (Fintype.card ι - 1) * knockoutBid D (Fintype.card ι) 0 z) +
        ∫ y in Set.Ici z, knockoutBid D (Fintype.card ι) 0 y *
          highestPDF D (Fintype.card ι - 1) y ∧
      HasDerivAt (fun z => (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z))
          ((Fintype.card ι - 1 : ℕ) * D.F z ^ (Fintype.card ι - 2) * D.f z * (x - z)) z := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : 1 ≤ Fintype.card ι - 1 := by omega
  have h1 : ∀ z ∈ openSupport D.ω, (firstPricePakt ι).interimPayoff (fun _ => D.law)
      (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z) =
        knockoutValue D (Fintype.card ι) 0 z x := fun z hz =>
    (knockout_interim hD le_rfl i (openSupport_subset_closedSupport _ hz) (le_of_lt hz.1) hx).2
      (Or.inl hz.1)
  constructor
  · rw [h1 z hz, (knockoutValue_eq hD hN le_rfl (openSupport_subset_closedSupport _ hz) x).1,
      (highestDist D (Fintype.card ι - 1) hm).setIntegral_law _ measurableSet_Ici]
    rfl
  · have hev : (fun z => (firstPricePakt ι).interimPayoff (fun _ => D.law)
        (fun _ => knockoutBid D (Fintype.card ι) 0) i x (knockoutBid D (Fintype.card ι) 0 z))
          =ᶠ[nhds z] fun z => knockoutValue D (Fintype.card ι) 0 z x := by
      filter_upwards [(isOpen_openSupport D.ω).mem_nhds hz] with y hy using h1 y hy
    have hc : ContinuousOn (fun y => max (y - 0) 0 * highestPDF D (Fintype.card ι - 1) y)
        (openSupport D.ω) :=
      (continuous_gain 0).continuousOn.mul (highestDist D (Fintype.card ι - 1) hm).f_cont
    have h2 := intervalIntegral.integral_hasDerivAt_right
      (knockout_intervalIntegrable (a := 0) (b := z) D hm (continuous_gain 0).continuousOn)
      (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
      (hc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
    have h3 := (((D.hasDerivAt_F hz).fun_pow (Fintype.card ι - 1)).mul_const x).const_add
      (knockoutReceipt D (Fintype.card ι) 0) |>.sub h2
    refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [sub_zero, max_eq_left (le_of_lt hz.1), highestPDF,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring

/-- **p. 168** (Krishna): the first-price knockout is an effective mechanism for eliciting the
private information: almost surely the member with the highest value wins it (`r = 0`). -/
theorem claim_11_pakt_efficient [Nontrivial ι] (D : ValueDist) :
    (firstPricePakt ι).IsEfficient (fun _ => D.law)
      fun _ => knockoutBid D (Fintype.card ι) 0 :=
  Format.isEfficient_of_strictMonoOn (fun _ hx _ hy h => knockoutBid_strict D Fintype.card_pos
    le_rfl hy (lt_of_le_of_lt hx.1 h) h) fun x _ => knockoutBid_nonneg D _ 0 x

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 11.1: the maximal loss from collusion

Krishna, *Auction Theory*, p. 168. There are `N ≥ 2` bidders with values uniform on `[0, 1]`.

* `problem_11_1_a`: without a ring the expected revenue with the reserve price `r` is
  `(N-1)/(N+1) + r^N - (2N/(N+1)) r^{N+1}`, the optimal reserve price is `1/2`, and
  `Π* = (N - 1 + 2^{-N})/(N+1)`.
* `problem_11_1_b`: facing an all-inclusive ring the seller gets `r (1 - r^N)`, the optimal reserve
  price is `r** = (N+1)^{-1/N}`, and `Π** = (N/(N+1)) (N+1)^{-1/N}`.
* `problem_11_1_c`: `Π** > Π*/2` for every `N ≥ 2`.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The values of all bidders are uniform on `[0, 1]`. -/
noncomputable def uniformValues : ι → ValueDist := fun _ => ValueDist.uniformDist 1 one_pos

omit [Fintype ι] [DecidableEq ι] in
theorem uniformValues_integrable (i : ι) :
    Integrable (fun x => x) (uniformValues ι i).law :=
  ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)

omit [DecidableEq ι] in
theorem uniformValues_topCdf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    topCdf (uniformValues ι) t = t ^ Fintype.card ι := by
  simp only [topCdf, uniformValues, Finset.prod_const, Finset.card_univ,
    ValueDist.uniformDist_F one_pos ht, div_one]

/-- With no ring, `Z` is the second-highest of `N` draws: `H(t) = N t^{N-1} - (N-1) t^N`. -/
theorem uniformValues_ringPriceCdf (k : ι) {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf (uniformValues ι) {k} t =
      if t ≤ 1 then Fintype.card ι * t ^ (Fintype.card ι - 1) -
        (Fintype.card ι - 1) * t ^ Fintype.card ι else 1 := by
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨k⟩
  have h1 : (Finset.univ \ {k} : Finset ι).card = Fintype.card ι - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
  have h2 : ∀ F : ℝ, (∏ _j ∈ Finset.univ \ {k}, F) + ∑ j ∈ Finset.univ \ {k},
      (1 - F) * ∏ _k ∈ Finset.univ.erase j, F =
        Fintype.card ι * F ^ (Fintype.card ι - 1) - (Fintype.card ι - 1) * F ^ Fintype.card ι :=
    fun F => by
      simp only [Finset.prod_const, h1, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      have h3 : F ^ Fintype.card ι = F * F ^ (Fintype.card ι - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hN]
      rw [h3]; ring
  have h4 := h2 ((ValueDist.uniformDist 1 one_pos).F t)
  change ringPriceCdf (uniformValues ι) {k} t = _ at h4
  rw [h4]
  split_ifs with h
  · rw [ValueDist.uniformDist_F one_pos ⟨ht, h⟩, div_one]
  · rw [ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 (not_le.1 h).le)]
    simp

/-- **Problem 11.1 (a)** (Krishna, p. 168). Without a ring the expected revenue with the reserve
price `r ∈ [0, 1]` is `(N-1)/(N+1) + r^N - (2N/(N+1)) r^{N+1}`. The only optimal reserve price is
`r* = 1/2`, and the maximal revenue is `Π* = (N - 1 + 2^{-N})/(N+1)`. -/
theorem problem_11_1_a [Nontrivial ι] (k : ι) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) {k} r =
        (Fintype.card ι - 1) / (Fintype.card ι + 1) + r ^ Fintype.card ι -
          2 * Fintype.card ι / (Fintype.card ι + 1) * r ^ (Fintype.card ι + 1)) ∧
      (∀ r, IsRingOptimal (uniformValues ι) {k} r ↔ r = 1 / 2) ∧
      ringRevenue (uniformValues ι) {k} (1 / 2) =
        (Fintype.card ι - 1 + (1 / 2) ^ Fintype.card ι) / (Fintype.card ι + 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) {k} r =
      (Fintype.card ι - 1) / (Fintype.card ι + 1) + r ^ Fintype.card ι -
        2 * Fintype.card ι / (Fintype.card ι + 1) * r ^ (Fintype.card ι + 1) := fun r hr => by
    obtain ⟨h2, h3⟩ := ringRevenue_eq (Finset.singleton_nonempty k) hr.1
      (D := uniformValues ι) uniformValues_integrable
    have h4 := intervalIntegral.integral_Ioi_sub_Ioi
      (h3.mono_set (Set.Ioi_subset_Ioi hr.1)) hr.2
    have h5 : ∫ t in Set.Ioi (1 : ℝ), (1 - ringPriceCdf (uniformValues ι) {k} t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        have ht' : 1 < t := ht
        rw [uniformValues_ringPriceCdf k (by linarith)]
        simp [not_le.2 ht']
    have h6 : ∫ t in r..1, (1 - ringPriceCdf (uniformValues ι) {k} t) =
        ∫ t in r..1, (1 - (Fintype.card ι * t ^ (Fintype.card ι - 1) -
          (Fintype.card ι - 1) * t ^ Fintype.card ι)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hr.2] at ht
        rw [uniformValues_ringPriceCdf k (hr.1.trans ht.1)]
        simp only [ht.2, ↓reduceIte]
    have h7 : ∫ t in r..1, (1 - (Fintype.card ι * t ^ (Fintype.card ι - 1) -
        (Fintype.card ι - 1) * t ^ Fintype.card ι)) =
          (1 - r) - ((1 - r ^ Fintype.card ι) - (Fintype.card ι - 1) *
            ((1 - r ^ (Fintype.card ι + 1)) / (Fintype.card ι + 1))) := by
      have hc : ∀ (a : ℝ) (n : ℕ), IntervalIntegrable (fun t => a * t ^ n) volume r 1 :=
        fun a n => (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const ((hc _ _).sub (hc _ _)),
        intervalIntegral.integral_sub (hc _ _) (hc _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow,
        intervalIntegral.integral_const, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
      simp only [smul_eq_mul, mul_one, one_pow, Nat.cast_one, sub_add_cancel]
      rw [mul_div_cancel₀ _ hN0.ne']
    rw [h2, uniformValues_topCdf hr, ← sub_zero (∫ t in Set.Ioi r, _), ← h5, h4, h6, h7]
    field_simp
    ring
  refine ⟨h1, fun r => ?_, ?_⟩
  · have h3 := (claim_11_v k (uniformValues_integrable k)
      (uniformDist_hasFiniteRevenue hN)).2 r
    exact h3.trans (uniform_optimal_reserve hN r)
  · rw [h1 _ (by norm_num), pow_succ]
    field_simp
    ring

/-- The optimal reserve price `r** = (N+1)^{-1/N}` against an all-inclusive ring. -/
noncomputable def cartelReserve (N : ℕ) : ℝ := (1 / (N + 1 : ℝ)) ^ (1 / (N : ℝ))

theorem cartelReserve_spec {N : ℕ} (hN : 1 ≤ N) :
    0 < cartelReserve N ∧ cartelReserve N < 1 ∧ cartelReserve N ^ N = 1 / (N + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩
  · refine Real.rpow_lt_one (by positivity) ?_ (by positivity)
    rw [div_lt_one (by positivity)]; linarith
  · rw [cartelReserve, one_div (N : ℝ)]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

/-- **Problem 11.1 (b)** (Krishna, p. 168). When all `N` bidders collude the expected revenue with
the reserve price `r ∈ [0, 1]` is `r (1 - r^N)`. The only optimal reserve price is `r** =
(N+1)^{-1/N}`, and the maximal revenue is `Π** = (N/(N+1)) (N+1)^{-1/N}`. -/
theorem problem_11_1_b [Nontrivial ι] :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) Finset.univ r =
        r * (1 - r ^ Fintype.card ι)) ∧
      (∀ r, IsRingOptimal (uniformValues ι) Finset.univ r ↔
        r = cartelReserve (Fintype.card ι)) ∧
      ringRevenue (uniformValues ι) Finset.univ (cartelReserve (Fintype.card ι)) =
        Fintype.card ι / (Fintype.card ι + 1) * cartelReserve (Fintype.card ι) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  obtain ⟨ha0, ha1, ha⟩ := cartelReserve_spec (N := Fintype.card ι) (by omega)
  set a := cartelReserve (Fintype.card ι)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ringRevenue (uniformValues ι) Finset.univ r =
      r * (1 - r ^ Fintype.card ι) := fun r hr => by
    rw [ringRevenue_univ uniformValues_integrable hr.1, uniformValues_topCdf hr]
  have h2 : ringRevenue (uniformValues ι) Finset.univ a =
      Fintype.card ι / (Fintype.card ι + 1) * a := by
    rw [h1 a ⟨ha0.le, ha1.le⟩, ha]; field_simp; ring
  have h3 : ∀ r, 0 ≤ r → r ≠ a → ringRevenue (uniformValues ι) Finset.univ r <
      ringRevenue (uniformValues ι) Finset.univ a := fun r hr hne => by
    rcases le_or_gt r 1 with h | h
    · rw [h2, h1 r ⟨hr, h⟩]
      -- Bernoulli's inequality for `r / a`
      have h4 := one_add_mul_self_lt_rpow_one_add (s := r / a - 1)
        (by linarith [div_nonneg hr ha0.le]) (sub_ne_zero.2 fun h => hne (by
          rwa [div_eq_one_iff_eq ha0.ne'] at h)) (p := (Fintype.card ι + 1 : ℕ))
          (by push_cast; linarith)
      rw [add_sub_cancel, Real.rpow_natCast, div_pow, pow_succ a, ha,
        lt_div_iff₀ (by positivity)] at h4
      have h5 : (1 + ((Fintype.card ι + 1 : ℕ) : ℝ) * (r / a - 1)) *
          (1 / (Fintype.card ι + 1) * a) = r - Fintype.card ι / (Fintype.card ι + 1) * a := by
        push_cast; field_simp; ring
      rw [h5, pow_succ] at h4
      linarith
    · rw [h2, ringRevenue_univ uniformValues_integrable hr]
      have h5 : topCdf (uniformValues ι) r = 1 := Finset.prod_eq_one fun i _ =>
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 h.le)
      rw [h5, sub_self, mul_zero]
      positivity
  refine ⟨h1, fun r => ⟨fun h => ?_, fun h => ?_⟩, h2⟩
  · by_contra hne
    exact absurd (h.2 a ha0.le) (not_le.2 (h3 r h.1 hne))
  · subst h
    refine ⟨ha0.le, fun s hs => ?_⟩
    by_cases hsa : s = a
    · rw [hsa]
    · exact (h3 s hs hsa).le

/-- **Problem 11.1 (c)** (Krishna, p. 168). For every number `N ≥ 2` of bidders the optimal revenue
with collusion is more than one half of the optimal revenue without collusion, `Π** > Π*/2`. In
closed form: `(N - 1 + 2^{-N})/(N+1) < 2 (N/(N+1)) (N+1)^{-1/N}`. -/
theorem problem_11_1_c [Nontrivial ι] (k : ι) {r₁ r₂ : ℝ}
    (h1 : IsRingOptimal (uniformValues ι) {k} r₁)
    (h2 : IsRingOptimal (uniformValues ι) Finset.univ r₂) :
    1 / 2 * ringRevenue (uniformValues ι) {k} r₁ <
        ringRevenue (uniformValues ι) Finset.univ r₂ ∧
      1 / 2 * (((Fintype.card ι : ℝ) - 1 + (1 / 2) ^ Fintype.card ι) / (Fintype.card ι + 1)) <
        Fintype.card ι / (Fintype.card ι + 1) * cartelReserve (Fintype.card ι) := by
  obtain ⟨-, a1, a2⟩ := problem_11_1_a k
  obtain ⟨b1, b2, b3⟩ := problem_11_1_b (ι := ι)
  have h3 : 1 / 2 * ringRevenue (uniformValues ι) {k} r₁ <
      ringRevenue (uniformValues ι) Finset.univ r₂ := by
    -- compare with the reserve price `1/2`
    refine lt_of_lt_of_le ?_ (h2.2 (1 / 2) (by norm_num))
    rw [(a1 r₁).1 h1, a2, b1 _ (by norm_num)]
    have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have h4 : (Fintype.card ι + 2 : ℝ) < 2 * 2 ^ Fintype.card ι := by
      have h5 : Fintype.card ι + 1 ≤ 2 ^ Fintype.card ι := Nat.lt_two_pow_self
      have h6 : (Fintype.card ι + 1 : ℝ) ≤ 2 ^ Fintype.card ι := by exact_mod_cast h5
      linarith
    have h7 : (Fintype.card ι + 2 : ℝ) * (1 / 2) ^ Fintype.card ι < 2 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; exact h4
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨h3, ?_⟩
  rwa [(a1 r₁).1 h1, a2, (b2 r₂).1 h2, b3] at h3

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 11.2: collusion in a first-price auction with discrete values

Krishna, *Auction Theory*, p. 168. In a first-price auction bidder 1 has the value `3/4` with
probability `3/4` and `1/2` with probability `1/4`; bidders 2 and 3 have the known values `1` and
`1/4`. All real bids are allowed, a negative bid cannot win, and ties are broken with equal
chances. A mixed strategy is a probability law on the bids. In the program bidders 1, 2, 3 are
`0, 1, 2 : Fin 3`.

* `problem_11_2_a`: an equilibrium without collusion. Bidder 2 bids `3/4` and wins for sure, bidder
  3 bids `1/4`, and bidder 1 bids `1/2` with the low value and mixes uniformly on `(9/16, 3/4)` with
  the high value. `problem_11_2_a_no_pure`: there is no equilibrium in pure strategies.
* `problem_11_2_b_i`: an equilibrium with the cartel `{1, 2}`. When both members know `X_1 = x`,
  bidder 2 bids `x` and wins, and bidder 1 mixes on `(2x - 1, x)`. The price falls from `3/4` to
  `x`: `problem_11_2_gain`.
* `problem_11_2_b_ii`: the cartel cannot ensure that only one member submits a bid, provided that
  bidder 3 does not bid more than his value. `problem_11_2_b_ii_dominated`: the proviso is needed.

The equilibria are not unique. The laws of bidder 1's losing bids only have to deter bidder 2 from
bidding less, by the condition `(1 - c) Prob[rivals bid ≤ c] ≤ 1 - p` in `strong_bidder_optimal`.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Mixed strategies in a first-price auction -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected payoff of bidder `i` with value `v` from the bid `b` in the first-price auction,
when the bids of the others are independent draws from the laws `μ j`. -/
noncomputable def mixedPayoff (μ : ι → Measure ℝ) (i : ι) (v b : ℝ) : ℝ :=
  (firstPrice ι 0).interimPayoff μ (fun _ y => y) i v b

/-- The mixed strategy `σ` is optimal for bidder `i` with value `v` against the others' laws `μ j`:
almost every bid drawn from `σ` maximizes the expected payoff over all bids. -/
def IsOptimalMix (μ : ι → Measure ℝ) (i : ι) (v : ℝ) (σ : Measure ℝ) : Prop :=
  ∀ᵐ b ∂σ, ∀ c, mixedPayoff μ i v c ≤ mixedPayoff μ i v b

theorem mixedPayoff_eq (μ : ι → Measure ℝ) (i : ι) (v b : ℝ) :
    mixedPayoff μ i v b = winChance 0 μ (fun _ y => y) i b * (v - b) :=
  firstPrice_interimPayoff 0 μ _ i v b

theorem winChance_mem (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) (b : ℝ) :
    0 ≤ winChance 0 μ (fun _ y => y) i b ∧ winChance 0 μ (fun _ y => y) i b ≤ 1 := by
  refine ⟨integral_nonneg fun _ => winProb_nonneg _ _ _, ?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => winProb_nonneg _ _ _)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun _ => winProb_le_one _ _ _)).trans ?_
  simp

/-- A bid above all bids of the others wins for sure. -/
theorem mixedPayoff_win (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i : ι} (v : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j, j ≠ i → ∀ᵐ y ∂(μ j), y < b) : mixedPayoff μ i v b = v - b := by
  have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ j, j ≠ i → y j < b := ae_all_iff.2 fun j => by
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun y h' => absurd hj h'
    · exact (ae_pi_of_ae (h j hj)).mono fun y hy _ => hy
  have h2 : winChance 0 μ (fun _ y => y) i b = 1 := by
    refine (integral_congr_ae (h1.mono fun y hy => ?_)).trans (by simp : ∫ _y, (1 : ℝ)
      ∂(Measure.pi μ) = 1)
    refine winProb_of_forall_lt (by rw [Function.update_self]; exact hb) fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact hy j hj
  rw [mixedPayoff_eq, h2, one_mul]

/-- A negative bid, or a bid below that of another bidder, never wins. -/
theorem mixedPayoff_lose (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i : ι} (v : ℝ)
    {b : ℝ} (h : b < 0 ∨ ∃ j, j ≠ i ∧ ∀ᵐ y ∂(μ j), b < y) : mixedPayoff μ i v b = 0 := by
  have h2 : winChance 0 μ (fun _ y => y) i b = 0 := by
    rcases h with h | ⟨j, hj, h⟩
    · exact winChance_of_lt_reserve μ _ i h
    · refine integral_eq_zero_of_ae ((ae_pi_of_ae h).mono fun y hy => ?_)
      exact winProb_of_lt (j := j) (by rwa [Function.update_self, Function.update_of_ne hj])
  rw [mixedPayoff_eq, h2, zero_mul]

/-- The chance of winning with the bid `b` is at most the probability that a given rival bids at
most `b`. -/
theorem winChance_le (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {i j : ι} (hj : j ≠ i)
    (b : ℝ) : winChance 0 μ (fun _ y => y) i b ≤ (μ j).real (Set.Iic b) := by
  have hm : MeasurableSet {y : ι → ℝ | y j ≤ b} := measurable_pi_apply j measurableSet_Iic
  have h1 : (Measure.pi μ).real {y : ι → ℝ | y j ≤ b} = (μ j).real (Set.Iic b) :=
    (measurePreserving_eval μ j).measureReal_preimage measurableSet_Iic.nullMeasurableSet
  rw [← h1, ← integral_indicator_one hm]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => winProb_nonneg _ _ _)
    ((integrable_const (1 : ℝ)).indicator hm) (Filter.Eventually.of_forall fun y => ?_)
  change winProb 0 _ i ≤ _
  by_cases hy : y j ≤ b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | y j ≤ b} from hy)]
    exact winProb_le_one _ _ _
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | y j ≤ b} from hy)]
    exact (winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj]; exact not_le.1 hy)).le

/-- **The strong bidder.** Suppose that the others' bids are below `p ≥ 0`, that bidder `s` has a
value `v ≥ p`, and that some rival `j` bids high enough often enough, so that
`(v - c) Prob[B_j ≤ c] ≤ v - p` for `0 ≤ c < p`. Then the bid `p` is optimal for `s`. -/
theorem strong_bidder_optimal (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s j : ι}
    (hj : j ≠ s) {p v : ℝ} (hp : 0 ≤ p) (hv : p ≤ v) (h : ∀ k, k ≠ s → ∀ᵐ y ∂(μ k), y < p)
    (hdet : ∀ c, 0 ≤ c → c < p → (v - c) * (μ j).real (Set.Iic c) ≤ v - p) :
    IsOptimalMix μ s v (Measure.dirac p) ∧ mixedPayoff μ s v p = v - p := by
  have h1 := mixedPayoff_win μ v hp h
  refine ⟨?_, h1⟩
  rw [IsOptimalMix, ae_dirac_eq]
  intro c
  rw [h1]
  rcases lt_or_ge c 0 with hc | hc
  · rw [mixedPayoff_lose μ v (Or.inl hc)]; linarith
  · obtain ⟨h2, h3⟩ := winChance_mem μ s c
    rw [mixedPayoff_eq]
    rcases lt_or_ge c p with hcp | hcp
    · have h4 := mul_le_mul_of_nonneg_right (winChance_le μ hj c) (by linarith : 0 ≤ v - c)
      linarith [hdet c hc hcp]
    · rcases le_total c v with h5 | h5
      · nlinarith
      · nlinarith [mul_nonneg h2 (by linarith : 0 ≤ c - v)]

/-- **The weak bidders.** If some rival bids `p` for sure, then for a bidder with a value `v ≤ p`
every strategy with bids below `p` is optimal, and yields nothing. -/
theorem weak_bidder_optimal (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s i : ι}
    (hs : s ≠ i) {p v : ℝ} (hv : v ≤ p) (hμ : μ s = Measure.dirac p) {σ : Measure ℝ}
    (hσ : ∀ᵐ b ∂σ, b < p) : IsOptimalMix μ i v σ ∧ ∀ᵐ b ∂σ, mixedPayoff μ i v b = 0 := by
  have h0 : ∀ b, b < p → mixedPayoff μ i v b = 0 := fun b hb =>
    mixedPayoff_lose μ v (Or.inr ⟨s, hs, by rw [hμ, ae_dirac_eq]; exact hb⟩)
  refine ⟨hσ.mono fun b hb c => ?_, hσ.mono h0⟩
  rw [h0 b hb]
  rcases lt_or_ge c p with hc | hc
  · exact (h0 c hc).le
  · rw [mixedPayoff_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (winChance_mem μ i c).1 (by linarith)

omit [DecidableEq ι] in
/-- If bidder `s` bids `p ≥ 0` and the others bid less, `s` gets the object and the seller receives
`p`. -/
theorem outcome_of_top {b : ι → ℝ} {s : ι} {p : ℝ} (hp : 0 ≤ p) (hs : b s = p)
    (h : ∀ k, k ≠ s → b k < p) : winProb 0 b s = 1 ∧ (firstPrice ι 0).revenueAt b = p := by
  have h1 : winProb 0 b s = 1 :=
    winProb_of_forall_lt (hs ▸ hp) fun k hk => hs ▸ h k hk
  refine ⟨h1, ?_⟩
  simp only [Format.revenueAt, firstPrice_payment]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hk => by
    rw [winProb_of_lt (j := s) (hs ▸ h k hk), zero_mul], h1, one_mul, hs]

omit [DecidableEq ι] in
theorem outcome_ae (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {s : ι} {p : ℝ}
    (hp : 0 ≤ p) (hμ : μ s = Measure.dirac p) (h : ∀ k, k ≠ s → ∀ᵐ y ∂(μ k), y < p) :
    ∀ᵐ b ∂(Measure.pi μ), winProb 0 b s = 1 ∧ (firstPrice ι 0).revenueAt b = p := by
  have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ k, k ≠ s → y k < p := ae_all_iff.2 fun k => by
    by_cases hk : k = s
    · exact Filter.Eventually.of_forall fun y h' => absurd hk h'
    · exact (ae_pi_of_ae (h k hk)).mono fun y hy _ => hy
  have h2 : ∀ᵐ y ∂(Measure.pi μ), y s = p :=
    ae_pi_of_ae (p := fun t => t = p) (by rw [hμ, ae_dirac_eq]; rfl)
  filter_upwards [h1, h2] with y hy hys using outcome_of_top hp hys hy

/-! ### Uniform bids -/

/-- The uniform law on the interval `(a, p)`. -/
noncomputable def uniformBids (a p : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioo a p)

theorem uniformBids_prob {a p : ℝ} (h : a < p) : IsProbabilityMeasure (uniformBids a p) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem uniformBids_mem (a p : ℝ) : ∀ᵐ b ∂(uniformBids a p), b ∈ Set.Ioo a p :=
  ProbabilityTheory.ae_cond_mem measurableSet_Ioo

theorem uniformBids_Iic {a p : ℝ} (h : a < p) (c : ℝ) :
    (uniformBids a p).real (Set.Iic c) ≤ max (c - a) 0 / (p - a) := by
  have h1 : volume.real (Set.Ioo a p ∩ Set.Iic c) ≤ max (c - a) 0 := by
    have h2 : Set.Ioo a p ∩ Set.Iic c ⊆ Set.Ioc a c := fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 := measureReal_mono (μ := volume) h2 (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rwa [Real.volume_real_Ioc] at h3
  rw [uniformBids, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (by linarith))

/-! ### Part (a) -/

/-- The law of bidder 1's bid as seen by the others: `σL` if the value is `1/2` (probability `1/4`)
and `σH` if it is `3/4` (probability `3/4`). -/
noncomputable def mixTypes (σL σH : Measure ℝ) : Measure ℝ :=
  (1 / 4 : ENNReal) • σL + (3 / 4 : ENNReal) • σH

theorem quarter_add : (1 / 4 : ENNReal) + 3 / 4 = 1 := by
  rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem mixTypes_prob (σL σH : Measure ℝ) [IsProbabilityMeasure σL] [IsProbabilityMeasure σH] :
    IsProbabilityMeasure (mixTypes σL σH) :=
  ⟨by simp only [mixTypes, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, quarter_add]⟩

theorem mixTypes_ae {σL σH : Measure ℝ} {P : ℝ → Prop} (h1 : ∀ᵐ b ∂σL, P b)
    (h2 : ∀ᵐ b ∂σH, P b) : ∀ᵐ b ∂(mixTypes σL σH), P b :=
  ae_add_measure_iff.2 ⟨Measure.ae_smul_measure h1 _, Measure.ae_smul_measure h2 _⟩

theorem mixTypes_real (σL σH : Measure ℝ) [IsProbabilityMeasure σL] [IsProbabilityMeasure σH]
    (s : Set ℝ) : (mixTypes σL σH).real s = 1 / 4 * σL.real s + 3 / 4 * σH.real s := by
  simp only [mixTypes, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

/-- Equilibrium of the auction of Problem 11.2 when the three bidders act independently: bidder 1
with the value `1/2` draws his bid from `σL`, and with the value `3/4` from `σH`; bidders 2 and 3
draw theirs from `σ₂` and `σ₃`. -/
structure IsIndependentEq (σL σH σ₂ σ₃ : Measure ℝ) : Prop where
  low : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 0 (1 / 2) σL
  high : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 0 (3 / 4) σH
  two : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 1 1 σ₂
  three : IsOptimalMix ![mixTypes σL σH, σ₂, σ₃] 2 (1 / 4) σ₃

theorem prob_three {μ₁ μ₂ μ₃ : Measure ℝ} (h1 : IsProbabilityMeasure μ₁)
    (h2 : IsProbabilityMeasure μ₂) (h3 : IsProbabilityMeasure μ₃) :
    ∀ j, IsProbabilityMeasure ((![μ₁, μ₂, μ₃] : Fin 3 → Measure ℝ) j) := fun j => by
  fin_cases j
  · exact h1
  · exact h2
  · exact h3

theorem ne_one_cases {P : Fin 3 → Prop} (h0 : P 0) (h2 : P 2) : ∀ k, k ≠ 1 → P k := fun k hk => by
  fin_cases k
  · exact h0
  · exact absurd rfl hk
  · exact h2

/-- **Problem 11.2 (a)** (Krishna, p. 168): an equilibrium when the bidders act independently.
Bidder 2 bids `3/4`, bidder 3 bids his value `1/4`, bidder 1 bids `1/2` if this is his value, and if
his value is `3/4` he draws his bid from the uniform law on `(9/16, 3/4)`. Bidder 2 wins for sure at
the price `3/4`; the expected payoffs of the bidders are `0`, `1/4` and `0`. -/
theorem problem_11_2_a :
    IsIndependentEq (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4))
        (Measure.dirac (3 / 4)) (Measure.dirac (1 / 4)) ∧
      mixedPayoff ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
        Measure.dirac (3 / 4), Measure.dirac (1 / 4)] 1 1 (3 / 4) = 1 / 4 ∧
      ∀ᵐ b ∂(Measure.pi ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
        Measure.dirac (3 / 4), Measure.dirac (1 / 4)]),
          winProb 0 b 1 = 1 ∧ (firstPrice (Fin 3) 0).revenueAt b = 3 / 4 := by
  have p1 : IsProbabilityMeasure (uniformBids (9 / 16) (3 / 4)) :=
    uniformBids_prob (by norm_num)
  have p2 := mixTypes_prob (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4))
  set μ : Fin 3 → Measure ℝ := ![mixTypes (Measure.dirac (1 / 2)) (uniformBids (9 / 16) (3 / 4)),
    Measure.dirac (3 / 4), Measure.dirac (1 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three p2 Measure.dirac.isProbabilityMeasure Measure.dirac.isProbabilityMeasure
  have a1 : ∀ᵐ b ∂(Measure.dirac (1 / 2 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (1 / 2 : ℝ) < 3 / 4; norm_num
  have a2 : ∀ᵐ b ∂(uniformBids (9 / 16) (3 / 4)), b < 3 / 4 :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have a3 : ∀ᵐ b ∂(Measure.dirac (1 / 4 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (1 / 4 : ℝ) < 3 / 4; norm_num
  have a4 : ∀ k, k ≠ 1 → ∀ᵐ y ∂(μ k), y < 3 / 4 := ne_one_cases (mixTypes_ae a1 a2) a3
  have hs : μ 1 = Measure.dirac (3 / 4) := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 0) (by decide) (p := 3 / 4) (v := 1)
    (by norm_num) (by norm_num) a4 fun c hc0 hc => by
      change (1 - c) * (mixTypes _ _).real (Set.Iic c) ≤ _
      rw [mixTypes_real]
      have h1 := uniformBids_Iic (by norm_num : (9 / 16 : ℝ) < 3 / 4) c
      have h2 : (Measure.dirac (1 / 2 : ℝ)).real (Set.Iic c) = if 1 / 2 ≤ c then 1 else 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
        simp only [Set.mem_Iic, Pi.one_apply]
        split_ifs <;> simp
      rw [h2]
      rcases le_total c (9 / 16) with h3 | h3
      · rw [max_eq_right (by linarith), zero_div] at h1
        have h4 : (uniformBids (9 / 16) (3 / 4)).real (Set.Iic c) = 0 :=
          le_antisymm h1 measureReal_nonneg
        rw [h4]
        split_ifs with h5
        · linarith
        · linarith
      · rw [max_eq_left (by linarith)] at h1
        simp only [(by linarith : 1 / 2 ≤ c), ↓reduceIte]
        have h4 : (1 - c) * (uniformBids (9 / 16) (3 / 4)).real (Set.Iic c) ≤
            (1 - c) * ((c - 9 / 16) / (3 / 4 - 9 / 16)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        norm_num at h4
        nlinarith [sq_nonneg (c - 3 / 4)]
  refine ⟨⟨?_, ?_, hstrong.1, ?_⟩, by rw [hstrong.2]; norm_num, outcome_ae μ (by norm_num) hs a4⟩
  · exact (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a1).1
  · exact (weak_bidder_optimal μ (s := 1) (by decide) le_rfl hs a2).1
  · exact (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a3).1

/-- Bidder `i`'s chance of winning with the bid `c` against the bids `p` and `q` of the other two.
-/
noncomputable def winAgainst (c p q : ℝ) : ℝ := winProb 0 ![c, p, q] 0

theorem winAgainst_spec (c p q : ℝ) : 0 ≤ winAgainst c p q ∧ winAgainst c p q ≤ 1 ∧
    (c < 0 → winAgainst c p q = 0) ∧ (c < p → winAgainst c p q = 0) ∧
    (c < q → winAgainst c p q = 0) ∧ (0 ≤ c → p < c → q < c → winAgainst c p q = 1) ∧
    (0 ≤ c → p ≤ c → q ≤ c → 0 < winAgainst c p q) ∧
    (c = p ∨ c = q → winAgainst c p q ≤ 1 / 2) := by
  refine ⟨winProb_nonneg _ _ _, winProb_le_one _ _ _, fun h => winProb_of_lt_reserve h,
    fun h => winProb_of_lt (j := 1) h, fun h => winProb_of_lt (j := 2) h, fun h0 h1 h2 => ?_,
    fun h0 h1 h2 => ?_, fun h => ?_⟩
  · refine winProb_of_forall_lt h0 fun j hj => ?_
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  · refine winProb_pos_iff.2 (mem_winners.2 ⟨h0, fun j => ?_⟩)
    fin_cases j
    · exact le_rfl
    · exact h1
    · exact h2
  · by_cases hw : (0 : Fin 3) ∈ winners 0 ![c, p, q]
    · rw [winAgainst, winProb_of_mem hw, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have hw' := mem_winners.1 hw
      have h2 : 1 < (winners 0 ![c, p, q]).card := by
        rcases h with h | h
        · refine Finset.one_lt_card.2 ⟨0, hw, 1, mem_winners.2 ⟨?_, fun j => ?_⟩, by decide⟩
          · exact hw'.1.trans h.le
          · exact (hw'.2 j).trans h.le
        · refine Finset.one_lt_card.2 ⟨0, hw, 2, mem_winners.2 ⟨?_, fun j => ?_⟩, by decide⟩
          · exact hw'.1.trans h.le
          · exact (hw'.2 j).trans h.le
      exact_mod_cast h2
    · rw [winAgainst, winProb_of_notMem hw]; norm_num

/-- The arithmetic behind `problem_11_2_a_no_pure`: no bids `l`, `h` of bidder 1 (at the values
`1/2` and `3/4`), `b` of bidder 2 and `d` of bidder 3 are optimal against each other. -/
theorem no_pure_bids (l h b d : ℝ)
    (hl : ∀ c, winAgainst c b d * (1 / 2 - c) ≤ winAgainst l b d * (1 / 2 - l))
    (hh : ∀ c, winAgainst c b d * (3 / 4 - c) ≤ winAgainst h b d * (3 / 4 - h))
    (hb : ∀ c, (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) * (1 - c) ≤
      (1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d) * (1 - b))
    (hd : ∀ c, (1 / 4 * winAgainst c l b + 3 / 4 * winAgainst c h b) * (1 / 4 - c) ≤
      (1 / 4 * winAgainst d l b + 3 / 4 * winAgainst d h b) * (1 / 4 - d)) : False := by
  -- payoffs are not negative
  have l0 := hl (-1)
  have h0 := hh (-1)
  have b0 := hb (-1)
  have d0 := hd (-1)
  have neg : ∀ p q, winAgainst (-1) p q = 0 := fun p q =>
    (winAgainst_spec (-1) p q).2.2.1 (by norm_num)
  simp only [neg, zero_mul, mul_zero, add_zero] at l0 h0 b0 d0
  -- if bidder 2 beats all others he bids less than `1`
  have top : l < b → h < b → d < b → 1 ≤ b → False := fun e1 e2 e3 e4 => by
    have s1 := (winAgainst_spec b l d).2.2.2.2.2.1 (by linarith) e1 e3
    have s2 := (winAgainst_spec b h d).2.2.2.2.2.1 (by linarith) e2 e3
    rw [s1, s2] at b0
    have hb1 : b = 1 := by linarith
    obtain ⟨m, m1, m2, m3, m4, m5⟩ : ∃ m, l < m ∧ h < m ∧ d < m ∧ 0 ≤ m ∧ m < 1 := by
      have k1 : max (max l h) (max d 0) < 1 :=
        max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) one_pos)
      obtain ⟨m, k2, k3⟩ := exists_between k1
      simp only [max_lt_iff] at k2
      exact ⟨m, k2.1.1, k2.1.2, k2.2.1, k2.2.2.le, k3⟩
    have k := hb m
    rw [(winAgainst_spec m l d).2.2.2.2.2.1 m4 m1 m3,
      (winAgainst_spec m h d).2.2.2.2.2.1 m4 m2 m3, s1, s2, hb1] at k
    linarith
  -- bidder 3 does not have the highest bid if it is above `1/4`
  have d1 : 1 / 4 < d → l ≤ d → h ≤ d → b ≤ d → False := fun e1 e2 e3 e4 => by
    have s1 := (winAgainst_spec d l b).2.2.2.2.2.2.1 (by linarith) e2 e4
    have s2 := (winAgainst_spec d h b).2.2.2.2.2.2.1 (by linarith) e3 e4
    nlinarith
  have l1 : 1 / 2 < l → b ≤ l → d ≤ l → False := fun e1 e2 e3 => by
    have s1 := (winAgainst_spec l b d).2.2.2.2.2.2.1 (by linarith) e2 e3
    nlinarith
  have h1 : 3 / 4 < h → b ≤ h → d ≤ h → False := fun e1 e2 e3 => by
    have s1 := (winAgainst_spec h b d).2.2.2.2.2.2.1 (by linarith) e2 e3
    nlinarith
  -- so bidder 2 has a positive payoff
  have pos : 0 < (1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d) * (1 - b) := by
    by_contra hn
    have k := hb (7 / 8)
    have n1 := (winAgainst_spec (7 / 8) l d).1
    have n2 := (winAgainst_spec (7 / 8) h d).1
    have p1 := (winAgainst_spec (7 / 8) l d).2.2.2.2.2.2.1 (by norm_num)
    have p2 := (winAgainst_spec (7 / 8) h d).2.2.2.2.2.2.1 (by norm_num)
    have z1 : ¬ (l ≤ 7 / 8 ∧ d ≤ 7 / 8) := fun ⟨e1, e2⟩ => by linarith [p1 e1 e2]
    have z2 : ¬ (h ≤ 7 / 8 ∧ d ≤ 7 / 8) := fun ⟨e1, e2⟩ => by linarith [p2 e1 e2]
    have hbig : 7 / 8 < max (max l h) d := by
      by_contra hc
      simp only [not_lt, max_le_iff] at hc
      exact z1 ⟨hc.1.1, hc.2⟩
    have hbm : max (max l h) d < b := by
      by_contra hc
      rw [not_lt] at hc
      rcases le_total (max l h) d with e | e
      · rw [max_eq_right e] at hbig hc
        exact d1 (by linarith) ((le_max_left _ _).trans e) ((le_max_right _ _).trans e) hc
      · rw [max_eq_left e] at hbig hc
        rcases le_total l h with e' | e'
        · rw [max_eq_right e'] at hbig hc e
          exact h1 (by linarith) hc e
        · rw [max_eq_left e'] at hbig hc e
          exact l1 (by linarith) hc e
    simp only [max_lt_iff] at hbm
    have s1 := (winAgainst_spec b l d).2.2.2.2.2.1
    have s2 := (winAgainst_spec b h d).2.2.2.2.2.1
    have hb0 : 0 ≤ b := by
      have := hbig.trans (by simpa only [max_lt_iff] using hbm : max (max l h) d < b)
      linarith
    rw [s1 hb0 hbm.1.1 hbm.2, s2 hb0 hbm.1.2 hbm.2] at hn
    exact top hbm.1.1 hbm.1.2 hbm.2 (by linarith)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := winAgainst_spec b l d
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := winAgainst_spec b h d
  have hP : 0 < 1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d := by
    rcases (by positivity : 0 ≤ 1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d).eq_or_lt
      with e | e
    · rw [← e, zero_mul] at pos; exact absurd pos (lt_irrefl _)
    · exact e
  have hb1 : b < 1 := by linarith [(pos_iff_pos_of_mul_pos pos).1 hP]
  have hb0 : 0 ≤ b := by
    by_contra e
    rw [a2 (not_le.1 e), c2 (not_le.1 e)] at hP
    norm_num at hP
  have hdb : d ≤ b := by
    by_contra e
    rw [a4 (not_le.1 e), c4 (not_le.1 e)] at hP
    norm_num at hP
  have hlh : l ≤ b ∨ h ≤ b := by
    by_contra e
    rw [not_or, not_le, not_le] at e
    rw [a3 e.1, c3 e.2] at hP
    norm_num at hP
  by_cases tie : b = d ∨ b = l ∨ b = h
  · -- a slightly higher bid breaks the tie
    set c := b + (1 - b) / 16
    have hc : b < c := by simp only [c]; linarith
    have k := hb c
    obtain ⟨q0, -, -, -, -, q5, -, -⟩ := winAgainst_spec c l d
    obtain ⟨r0, -, -, -, -, r5, -, -⟩ := winAgainst_spec c h d
    have hc1 : 1 - c = 15 / 16 * (1 - b) := by simp only [c]; ring
    rw [hc1] at k
    have k2 : 15 / 16 * (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) ≤
        1 / 4 * winAgainst b l d + 3 / 4 * winAgainst b h d := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 - b)
      linarith
    rcases le_or_gt l b with e1 | e1 <;> rcases le_or_gt h b with e2 | e2
    · rw [q5 (by linarith) (by linarith) (by linarith),
        r5 (by linarith) (by linarith) (by linarith)] at k2
      rcases tie with t | t | t
      · linarith [a7 (Or.inr t), c7 (Or.inr t)]
      · linarith [a7 (Or.inl t)]
      · linarith [c7 (Or.inl t)]
    · rw [q5 (by linarith) (by linarith) (by linarith), c3 e2] at k2
      rcases tie with t | t | t
      · linarith [a7 (Or.inr t)]
      · linarith [a7 (Or.inl t)]
      · linarith
    · rw [r5 (by linarith) (by linarith) (by linarith), a3 e1] at k2
      rcases tie with t | t | t
      · linarith [c7 (Or.inr t)]
      · linarith
      · linarith [c7 (Or.inl t)]
    · rcases hlh with e | e <;> linarith
  · rw [not_or, not_or] at tie
    have hdb' : d < b := lt_of_le_of_ne hdb (Ne.symm tie.1)
    rcases hb0.eq_or_lt with e | e
    · -- at the price `0` bidder 1 would raise his bid
      rcases hlh with e1 | e1
      · have e2 : l < 0 := lt_of_le_of_ne (e1.trans e.ge) fun t => tie.2.1 (e.symm.trans t.symm)
        have k := hl (1 / 4)
        rw [(winAgainst_spec l b d).2.2.1 e2,
          (winAgainst_spec (1 / 4) b d).2.2.2.2.2.1 (by norm_num) (by linarith) (by linarith)] at k
        norm_num at k
      · have e2 : h < 0 := lt_of_le_of_ne (e1.trans e.ge) fun t => tie.2.2 (e.symm.trans t.symm)
        have k := hh (1 / 4)
        rw [(winAgainst_spec h b d).2.2.1 e2,
          (winAgainst_spec (1 / 4) b d).2.2.2.2.2.1 (by norm_num) (by linarith) (by linarith)] at k
        norm_num at k
    · -- a slightly lower bid wins as often
      obtain ⟨c, k1, k2, k3, k4, k5⟩ : ∃ c, 0 ≤ c ∧ c < b ∧ d < c ∧ (l < b → l < c) ∧
          (h < b → h < c) := by
        have g1 : max (max d 0) (max (if l < b then l else 0) (if h < b then h else 0)) < b := by
          refine max_lt (max_lt hdb' e) (max_lt ?_ ?_) <;> split_ifs <;> assumption
        obtain ⟨c, g2, g3⟩ := exists_between g1
        simp only [max_lt_iff] at g2
        refine ⟨c, g2.1.2.le, g3, g2.1.1, fun t => ?_, fun t => ?_⟩
        · simpa only [t, ↓reduceIte] using g2.2.1
        · simpa only [t, ↓reduceIte] using g2.2.2
      have same : ∀ x, x ≠ b → (x < b → x < c) → winAgainst c x d = winAgainst b x d :=
        fun x hx hx' => by
          rcases lt_or_gt_of_ne hx with g | g
          · rw [(winAgainst_spec c x d).2.2.2.2.2.1 k1 (hx' g) k3,
              (winAgainst_spec b x d).2.2.2.2.2.1 hb0 g hdb']
          · rw [(winAgainst_spec c x d).2.2.2.1 (k2.trans g), (winAgainst_spec b x d).2.2.2.1 g]
      have k := hb c
      rw [same l (Ne.symm tie.2.1) k4, same h (Ne.symm tie.2.2) k5] at k
      linarith [le_of_mul_le_mul_left k hP]

theorem winAgainst_perm (p c q : ℝ) :
    winProb 0 ![p, c, q] 1 = winAgainst c p q ∧ winProb 0 ![p, q, c] 2 = winAgainst c p q := by
  constructor
  · have h := winProb_comp_equiv (Equiv.swap (0 : Fin 3) 1) 0 ![p, c, q] 0
    rw [Equiv.swap_apply_left] at h
    rw [← h, winAgainst]
    congr 1; funext j; fin_cases j <;> rfl
  · have h := winProb_comp_equiv (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0
      ![p, q, c] 0
    have h2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0 = 2 := by decide
    rw [h2] at h
    rw [← h, winAgainst]
    congr 1; funext j; fin_cases j <;> rfl

/-- The payoffs when all bids are sure, given bidder 1's value. -/
theorem mixedPayoff_pure (l h b d v c : ℝ) :
    mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        0 v c = winAgainst c b d * (v - c) ∧
      mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        1 v c = (1 / 4 * winAgainst c l d + 3 / 4 * winAgainst c h d) * (v - c) ∧
      mixedPayoff ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
        2 v c = (1 / 4 * winAgainst c l b + 3 / 4 * winAgainst c h b) * (v - c) := by
  have p2 := mixTypes_prob (Measure.dirac l) (Measure.dirac h)
  set μ : Fin 3 → Measure ℝ :=
    ![mixTypes (Measure.dirac l) (Measure.dirac h), Measure.dirac b, Measure.dirac d]
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three p2 Measure.dirac.isProbabilityMeasure Measure.dirac.isProbabilityMeasure
  have e1 : ∀ᵐ y ∂(Measure.pi μ), y 1 = b :=
    ae_pi_of_ae (p := fun t => t = b) (by change ∀ᵐ t ∂(Measure.dirac b), t = b; simp)
  have e2 : ∀ᵐ y ∂(Measure.pi μ), y 2 = d :=
    ae_pi_of_ae (p := fun t => t = d) (by change ∀ᵐ t ∂(Measure.dirac d), t = d; simp)
  -- integrate over bidder 1's bid
  have key : ∀ (i : Fin 3) (g : ℝ → ℝ), Measurable g → (∀ t, 0 ≤ g t ∧ g t ≤ 1) →
      (∀ y : Fin 3 → ℝ, y 1 = b → y 2 = d →
        winProb 0 (Function.update (fun j => y j) i c) i = g (y 0)) →
      winChance 0 μ (fun _ y => y) i c = 1 / 4 * g l + 3 / 4 * g h := fun i g hg hg1 hy => by
    have s1 : winChance 0 μ (fun _ y => y) i c = ∫ y, g (y 0) ∂(Measure.pi μ) :=
      integral_congr_ae (by filter_upwards [e1, e2] with y h1 h2 using hy y h1 h2)
    have s2 := integral_map (μ := Measure.pi μ) (measurable_pi_apply (0 : Fin 3)).aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [(measurePreserving_eval μ 0).map_eq] at s2
    have s3 : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Integrable g ν := fun ν _ =>
      Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg1 t).1]; exact (hg1 t).2)
    rw [s1]
    refine s2.symm.trans ?_
    change ∫ t, g t ∂(mixTypes _ _) = _
    rw [mixTypes, integral_add_measure ((s3 _).smul_measure (by simp))
      ((s3 _).smul_measure (ENNReal.div_ne_top (by simp) (by simp))), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hm : ∀ q, Measurable fun t => winAgainst c t q := fun q => by
    refine (measurable_winProb (ι := Fin 3) 0 0).comp (Measurable.of_eval fun j => ?_)
    fin_cases j
    · exact measurable_const
    · exact measurable_id
    · exact measurable_const
  have hb : ∀ p q, 0 ≤ winAgainst c p q ∧ winAgainst c p q ≤ 1 := fun p q =>
    ⟨(winAgainst_spec c p q).1, (winAgainst_spec c p q).2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedPayoff_eq, key 0 (fun _ => winAgainst c b d) measurable_const (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [winAgainst]; congr 1; funext j; fin_cases j
        · rfl
        · exact h1
        · exact h2]
    ring
  · rw [mixedPayoff_eq, key 1 (fun t => winAgainst c t d) (hm d) (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [← (winAgainst_perm (y 0) c d).1]; congr 1; funext j; fin_cases j
        · rfl
        · rfl
        · exact h2]
  · rw [mixedPayoff_eq, key 2 (fun t => winAgainst c t b) (hm b) (fun _ => hb _ _)
      fun y h1 h2 => by
        rw [← (winAgainst_perm (y 0) c b).2]; congr 1; funext j; fin_cases j
        · rfl
        · exact h1
        · rfl]

/-- **Problem 11.2 (a)** (Krishna, p. 168), the note: there is no equilibrium in pure strategies,
with any bids `l`, `h` of bidder 1 at his two values, `b` of bidder 2 and `d` of bidder 3. -/
theorem problem_11_2_a_no_pure (l h b d : ℝ) : ¬ IsIndependentEq (Measure.dirac l)
    (Measure.dirac h) (Measure.dirac b) (Measure.dirac d) := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [IsOptimalMix, ae_dirac_eq] at h1 h2 h3 h4
  refine no_pure_bids l h b d (fun c => ?_) (fun c => ?_) (fun c => ?_) fun c => ?_
  · have k := h1 c
    rwa [(mixedPayoff_pure l h b d _ _).1, (mixedPayoff_pure l h b d _ _).1] at k
  · have k := h2 c
    rwa [(mixedPayoff_pure l h b d _ _).1, (mixedPayoff_pure l h b d _ _).1] at k
  · have k := h3 c
    rwa [(mixedPayoff_pure l h b d _ _).2.1, (mixedPayoff_pure l h b d _ _).2.1] at k
  · have k := h4 c
    rwa [(mixedPayoff_pure l h b d _ _).2.2, (mixedPayoff_pure l h b d _ _).2.2] at k

/-! ### Part (b) -/

/-- **Problem 11.2 (b) (i)** (Krishna, p. 168): an equilibrium with the cartel of bidders 1 and 2,
who both know the value `x` of bidder 1 (`x = 1/2` or `x = 3/4`). The cartel recommends the bid `x`
to bidder 2, and to bidder 1 a bid drawn from the uniform law on `(2x - 1, x)`. Bidder 3 bids `1/4`.
All three strategies are optimal; that of bidder 3 is so for each `x`, and hence whatever he
believes about `x`. Bidder 2 wins for sure at the price `x`. Transfers that are agreed before the
auction do not depend on the bids and so do not matter for the incentives. -/
theorem problem_11_2_b_i {x : ℝ} (hx : x = 1 / 2 ∨ x = 3 / 4) :
    IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 0 x
        (uniformBids (2 * x - 1) x) ∧
      IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 1 1
        (Measure.dirac x) ∧
      IsOptimalMix ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 2 (1 / 4)
        (Measure.dirac (1 / 4)) ∧
      mixedPayoff ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] 1 1 x =
        1 - x ∧
      ∀ᵐ b ∂(Measure.pi ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)]),
        winProb 0 b 1 = 1 ∧ (firstPrice (Fin 3) 0).revenueAt b = x := by
  have hx1 : 1 / 2 ≤ x := by rcases hx with h | h <;> rw [h]; norm_num
  have hx2 : x < 1 := by rcases hx with h | h <;> rw [h] <;> norm_num
  set μ : Fin 3 → Measure ℝ :=
    ![uniformBids (2 * x - 1) x, Measure.dirac x, Measure.dirac (1 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) :=
    prob_three (uniformBids_prob (by linarith)) Measure.dirac.isProbabilityMeasure
      Measure.dirac.isProbabilityMeasure
  have a2 : ∀ᵐ b ∂(uniformBids (2 * x - 1) x), b < x :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have a3 : ∀ᵐ b ∂(Measure.dirac (1 / 4 : ℝ)), b < x := by
    rw [ae_dirac_eq]; change (1 / 4 : ℝ) < x; linarith
  have a4 : ∀ k, k ≠ 1 → ∀ᵐ y ∂(μ k), y < x := ne_one_cases a2 a3
  have hs : μ 1 = Measure.dirac x := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 0) (by decide) (p := x) (v := 1)
    (by linarith) hx2.le a4 fun c hc0 hc => by
      have h1 : (μ 0).real (Set.Iic c) ≤ max (c - (2 * x - 1)) 0 / (x - (2 * x - 1)) :=
        uniformBids_Iic (by linarith) c
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      rcases le_total (c - (2 * x - 1)) 0 with h2 | h2
      · rw [max_eq_right h2]; nlinarith
      · rw [max_eq_left h2]; nlinarith [sq_nonneg (c - x)]
  exact ⟨(weak_bidder_optimal μ (s := 1) (by decide) le_rfl hs a2).1, hstrong.1,
    (weak_bidder_optimal μ (s := 1) (by decide) (by linarith) hs a3).1, hstrong.2,
    outcome_ae μ (by linarith) hs a4⟩

/-- What the cartel gains in these equilibria (Problem 11.2). Without the cartel the price is `3/4`;
with it the price is bidder 1's value, `11/16` in expectation. Bidder 2's expected payoff rises from
`1/4` to `5/16`, and that of bidder 1 is `0` in both cases. So a transfer `0 < t < 1/16` from bidder
2 to bidder 1, agreed in advance, makes both better off. -/
theorem problem_11_2_gain :
    (1 / 4 * (1 / 2) + 3 / 4 * (3 / 4) : ℝ) = 11 / 16 ∧
      1 / 4 * mixedPayoff ![uniformBids (2 * (1 / 2) - 1) (1 / 2), Measure.dirac (1 / 2),
          Measure.dirac (1 / 4)] 1 1 (1 / 2) +
        3 / 4 * mixedPayoff ![uniformBids (2 * (3 / 4) - 1) (3 / 4), Measure.dirac (3 / 4),
          Measure.dirac (1 / 4)] 1 1 (3 / 4) = 5 / 16 ∧
      ∀ t : ℝ, 0 < t → t < 1 / 16 → (0 : ℝ) < 0 + t ∧ (1 / 4 : ℝ) < 5 / 16 - t := by
  refine ⟨by norm_num, ?_, fun t h1 h2 => ⟨by linarith, by linarith⟩⟩
  rw [(problem_11_2_b_i (Or.inl rfl)).2.2.2.1, (problem_11_2_b_i (Or.inr rfl)).2.2.2.1]
  norm_num

/-- **Problem 11.2 (b) (ii)** (Krishna, p. 168): no, the cartel cannot ensure that only one member
submits a bid. Suppose that bidder 3 never bids more than his value `1/4`. Let `i` and `j` be the
two members, with values `v` and `w > 1/4` that they both know. There is no strategy `σ` of `i` such
that `σ` is optimal when `j` does not bid, and not bidding is optimal for `j`. (Not to bid is
represented by the bid `-1`, which cannot win.) For member `i` alone would not bid more than `1/4`,
and then `j` could get the object at a price slightly above `1/4`. -/
theorem problem_11_2_b_ii (μ : Fin 3 → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] {i j : Fin 3}
    (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j) {v w : ℝ} (hw : 1 / 4 < w)
    (h3 : ∀ᵐ b ∂(μ 2), b ≤ 1 / 4) (hno : μ j = Measure.dirac (-1)) :
    ¬ (IsOptimalMix μ i v (μ i) ∧ IsOptimalMix μ j w (Measure.dirac (-1))) := by
  rintro ⟨h1, h2⟩
  have hcases : ∀ k : Fin 3, k = i ∨ k = j ∨ k = 2 := by omega
  -- alone, member `i` does not bid more than `1/4`
  have h4 : ∀ᵐ b ∂(μ i), b ≤ 1 / 4 := by
    filter_upwards [h1] with b hb
    by_contra hlt
    push Not at hlt
    have h5 : ∀ c, 1 / 4 < c → mixedPayoff μ i v c = v - c := fun c hc =>
      mixedPayoff_win μ v (by linarith) fun k hk => by
        rcases hcases k with rfl | rfl | rfl
        · exact absurd rfl hk
        · rw [hno, ae_dirac_eq]; change (-1 : ℝ) < c; linarith
        · exact h3.mono fun y hy => lt_of_le_of_lt hy hc
    have h6 := hb ((b + 1 / 4) / 2)
    rw [h5 _ (by linarith), h5 b hlt] at h6
    linarith
  -- then member `j` can win at a price between `1/4` and `w`
  rw [IsOptimalMix, ae_dirac_eq] at h2
  have h5 : mixedPayoff μ j w ((1 / 4 + w) / 2) ≤ mixedPayoff μ j w (-1) := h2 _
  rw [mixedPayoff_lose μ w (b := -1) (Or.inl (by norm_num)),
    mixedPayoff_win μ w (b := (1 / 4 + w) / 2) (by linarith) fun k hk => by
    rcases hcases k with rfl | rfl | rfl
    · exact h4.mono fun y hy => lt_of_le_of_lt hy (by linarith)
    · exact absurd rfl hk
    · exact h3.mono fun y hy => lt_of_le_of_lt hy (by linarith)] at h5
  linarith

/-- The proviso of `problem_11_2_b_ii` is needed. If bidder 3 bids more than his value, with a law
that is uniform on `(1/2, 3/4)`, there is an equilibrium in which bidder 2 is the only member who
bids, for both values `x` of bidder 1. Bidder 2 bids `3/4` and wins, so that bidder 3 does not lose
by his bids; but they are weakly dominated, and the cartel does not gain. -/
theorem problem_11_2_b_ii_dominated {x : ℝ} (hx : x ≤ 3 / 4) :
    IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 0 x
        (Measure.dirac (-1)) ∧
      IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 1 1
        (Measure.dirac (3 / 4)) ∧
      IsOptimalMix ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] 2
        (1 / 4) (uniformBids (1 / 2) (3 / 4)) := by
  set μ : Fin 3 → Measure ℝ :=
    ![Measure.dirac (-1), Measure.dirac (3 / 4), uniformBids (1 / 2) (3 / 4)] with hμ
  have hP : ∀ j, IsProbabilityMeasure (μ j) := prob_three Measure.dirac.isProbabilityMeasure
    Measure.dirac.isProbabilityMeasure (uniformBids_prob (by norm_num))
  have a2 : ∀ᵐ b ∂(Measure.dirac (-1 : ℝ)), b < 3 / 4 := by
    rw [ae_dirac_eq]; change (-1 : ℝ) < 3 / 4; norm_num
  have a3 : ∀ᵐ b ∂(uniformBids (1 / 2) (3 / 4)), b < 3 / 4 :=
    (uniformBids_mem _ _).mono fun b hb => hb.2
  have hs : μ 1 = Measure.dirac (3 / 4) := rfl
  have hstrong := strong_bidder_optimal μ (s := 1) (j := 2) (by decide) (p := 3 / 4) (v := 1)
    (by norm_num) (by norm_num) (ne_one_cases a2 a3) fun c hc0 hc => by
      have h1 : (μ 2).real (Set.Iic c) ≤ max (c - 1 / 2) 0 / (3 / 4 - 1 / 2) :=
        uniformBids_Iic (by norm_num) c
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]
      rcases le_total (c - 1 / 2) 0 with h2 | h2
      · rw [max_eq_right h2]; norm_num
      · rw [max_eq_left h2]; nlinarith [sq_nonneg (c - 3 / 4)]
  exact ⟨(weak_bidder_optimal μ (s := 1) (by decide) hx hs a2).1, hstrong.1,
    (weak_bidder_optimal μ (s := 1) (by decide) (by norm_num) hs a3).1⟩

end Krishna.BiddingRings

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 11.4: a collusion-proof mechanism

Krishna, *Auction Theory*, p. 169. Two bidders have values uniform on `[0, 1]`. The higher bidder
`i` gets the object and pays his bid `b_i` to the loser `j`, who pays `1/3` to the seller.

* `problem_11_4_a`: `β(x) = x/3 + 1/6` is a symmetric equilibrium, against all real bids. The
  expected payoff of a bidder with value `x` is `x²/2 ≥ 0`, as in a second-price auction.
* `problem_11_4_b`: the seller receives `1/3` whatever the bids are. The bidders' total profit is
  the value of the winner less `1/3`, and in the equilibrium the winner is the bidder with the
  higher value. So no cartel that chooses the bids and side payments as functions of the values can
  raise the bidders' total profit at any pair of values.
* `problem_11_4_b_refusal`: this uses that both have to take part. A cartel that could withdraw both
  bidders after learning the values would gain `1/81` in expectation.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

/-- **Problem 11.4** (Krishna, p. 169): the mechanism. The bidder who does not get the object pays
`1/3` to the seller and receives the winner's bid. A tie is broken with equal chances. -/
noncomputable def collusionProof : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := pick b i
  pay b i := pick b i * b i + (1 - pick b i) * (1 / 3 - b i.rev)

/-- The strategy `β(x) = x/3 + 1/6`. -/
noncomputable def collusionProofBid : Fin 2 → ℝ → ℝ := fun _ x => 1 / 3 * x + 1 / 6

theorem pick_shift (y : Fin 2 → ℝ) (i : Fin 2) (b c : ℝ) :
    pick (Function.update (fun j => 1 / 3 * y j + c) i b) i =
      pick (Function.update (fun j => 1 / 3 * y j) i (b - c)) i := by
  simp only [pick, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
  have h1 : (1 / 3 * y i.rev + c < b) ↔ (1 / 3 * y i.rev < b - c) := by
    constructor <;> intro h <;> linarith
  have h2 : (b < 1 / 3 * y i.rev + c) ↔ (b - c < 1 / 3 * y i.rev) := by
    constructor <;> intro h <;> linarith
  simp only [h1, h2]

/-- The expected payoff from the bid `b` at the value `x`; `w` is `3 (b - 1/6)` moved to
`[0, 1]`. -/
theorem collusionProof_interim (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < (b - 1 / 6) / (1 / 3) ↔ t < w) :
    collusionProof.interimPayoff uniformPair collusionProofBid i x b =
      (x - b) * w + (1 - w ^ 2) / 6 - (1 - w) / 6 := by
  have h := (integral_pick i hw hzw (x - b) 0 (-1 / 6) (1 / 3)).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  have h2 := pick_shift y i b (1 / 6)
  have h3 := pick_bid (by norm_num : (0 : ℝ) < 1 / 3) y i (b - 1 / 6)
  simp only [collusionProof, collusionProofBid, h2, h3, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 11.4 (a)** (Krishna, p. 169): `β(x) = x/3 + 1/6` is a symmetric equilibrium. At every
value the bid is optimal among all real bids, and the expected payoff is `x²/2`. -/
theorem problem_11_4_a : collusionProof.IsEquilibrium uniformPair collusionProofBid ∧
    ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      collusionProof.interimPayoff uniformPair collusionProofBid i x (collusionProofBid i x) =
        x ^ 2 / 2 := by
  have heq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      collusionProof.interimPayoff uniformPair collusionProofBid i x (collusionProofBid i x) =
        x ^ 2 / 2 := fun i x hx => by
    rw [collusionProof_interim i x _ hx fun t _ => by
      rw [show (collusionProofBid i x - 1 / 6) / (1 / 3) = x by
        simp only [collusionProofBid]; ring],
      collusionProofBid]
    ring
  refine ⟨fun i x hx b => ?_, heq⟩
  have hx := uniformPair_mem.1 hx
  obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp ((b - 1 / 6) / (1 / 3))
  rw [heq i x hx, collusionProof_interim i x b hw hzw]
  have h3 : (w / 3 + 1 / 6) * w ≤ b * w := by
    rcases lt_or_ge ((b - 1 / 6) / (1 / 3)) 0 with h | h
    · rw [h2 h]; simp
    · refine mul_le_mul_of_nonneg_right ?_ hw.1
      have := h1 h
      linarith
  nlinarith [sq_nonneg (x - w)]

/-- The bidders' total profit at the values `x` and the bids `b`. -/
noncomputable def jointProfit (x b : Fin 2 → ℝ) : ℝ :=
  ∑ i, (collusionProof.alloc b i * x i - collusionProof.pay b i)

/-- **Problem 11.4 (b)** (Krishna, p. 169): the bidders cannot gain by colluding against the seller.
The seller's revenue is `1/3` for all bids. The bidders' total profit is at most
`max {x_1, x_2} - 1/3`, and they achieve this in the equilibrium. So if a cartel chooses the bids
`B(x)` and side payments `s(x)`, which bring in no money from outside, as functions of the values,
the total profit is not higher than in the equilibrium at any `x`. -/
theorem problem_11_4_b :
    (∀ b, ∑ i, collusionProof.pay b i = 1 / 3) ∧
      (∀ x b, jointProfit x b ≤ max (x 0) (x 1) - 1 / 3) ∧
      (∀ x, jointProfit x (fun j => collusionProofBid j (x j)) = max (x 0) (x 1) - 1 / 3) ∧
      ∀ (B s : (Fin 2 → ℝ) → Fin 2 → ℝ), (∀ x, ∑ i, s x i ≤ 0) → ∀ x,
        ∑ i, (collusionProof.alloc (B x) i * x i - collusionProof.pay (B x) i + s x i) ≤
          jointProfit x fun j => collusionProofBid j (x j) := by
  have h1 : ∀ b, ∑ i, collusionProof.pay b i = 1 / 3 := fun b => by
    rw [sum_two 0]
    simp only [collusionProof, pick_rev, Fin.rev_rev]
    ring
  have h2 : ∀ x b, jointProfit x b = pick b 0 * x 0 + (1 - pick b 0) * x 1 - 1 / 3 := fun x b => by
    have hr : (Fin.rev 0 : Fin 2) = 1 := rfl
    have hp : pick b 1 = 1 - pick b 0 := by rw [← hr]; exact pick_rev b 0
    rw [jointProfit, Finset.sum_sub_distrib, h1, sum_two 0]
    simp only [collusionProof, hr, hp]
  have h3 : ∀ x b, jointProfit x b ≤ max (x 0) (x 1) - 1 / 3 := fun x b => by
    rw [h2]
    have hp := pick_mem b 0
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x 0) (x 1)) hp.1,
      mul_le_mul_of_nonneg_left (le_max_right (x 0) (x 1)) (sub_nonneg.2 hp.2)]
  have h4 : ∀ x, jointProfit x (fun j => collusionProofBid j (x j)) =
      max (x 0) (x 1) - 1 / 3 := fun x => by
    have hr : (Fin.rev 0 : Fin 2) = 1 := rfl
    rw [h2]
    simp only [pick, collusionProofBid, hr]
    rcases lt_trichotomy (x 0) (x 1) with h | h | h
    · have h5 : ¬ (1 / 3 * x 1 + 1 / 6 < 1 / 3 * x 0 + 1 / 6) := by linarith
      have h6 : 1 / 3 * x 0 + 1 / 6 < 1 / 3 * x 1 + 1 / 6 := by linarith
      simp only [h5, h6, ↓reduceIte, max_eq_right h.le]; ring
    · simp only [h, lt_irrefl, ↓reduceIte, max_self]; ring
    · have h5 : 1 / 3 * x 1 + 1 / 6 < 1 / 3 * x 0 + 1 / 6 := by linarith
      simp only [h5, ↓reduceIte, max_eq_left h.le]; ring
  refine ⟨h1, h3, h4, fun B s hs x => ?_⟩
  rw [Finset.sum_add_distrib, h4]
  have := h3 x (B x)
  rw [jointProfit] at this
  linarith [hs x]

/-- The answer to Problem 11.4 (b) presumes that the bidders must take part. At some values, those
with `max {x_1, x_2} < 1/3`, their total equilibrium profit is negative. If a cartel could withdraw
both bidders after they have learned their values, it would gain `E[max {1/3 - max {X_1, X_2}, 0}] =
1/81`. -/
theorem problem_11_4_b_refusal :
    (∀ x : Fin 2 → ℝ, max (x 0) (x 1) < 1 / 3 →
      jointProfit x (fun j => collusionProofBid j (x j)) < 0) ∧
      ∫ x, max 0 (jointProfit x fun j => collusionProofBid j (x j)) ∂uniformPair.prior -
        ∫ x, jointProfit x (fun j => collusionProofBid j (x j)) ∂uniformPair.prior = 1 / 81 := by
  refine ⟨fun x hx => by rw [problem_11_4_b.2.2.1]; linarith, ?_⟩
  have := unif.isProbabilityMeasure_law
  have h0 : ∀ x : Fin 2 → ℝ, max (x 0) (x 1) = orderStat 1 x := fun x =>
    eq_of_forall_ge_iff fun t => by
      rw [orderStat_one_le_iff, max_le_iff]
      exact ⟨fun h i => by fin_cases i <;> simp [h.1, h.2], fun h => ⟨h 0, h 1⟩⟩
  have hmp : MeasurePreserving (orderStat 1 : (Fin 2 → ℝ) → ℝ) uniformPair.prior
      (highestDist unif 2 (by norm_num)).law :=
    ⟨measurable_orderStat 1, by
      rw [highestDist_law]; exact map_orderStat_pi (ι := Fin 2) unif.law (Fintype.card_fin 2) 1⟩
  have hint : Integrable (fun t : ℝ => t - 1 / 3) (highestDist unif 2 (by norm_num)).law :=
    ((highestDist unif 2 (by norm_num)).integrable_id_of_finite (EReal.coe_lt_top 1)).sub
      (by have := (highestDist unif 2 (by norm_num)).isProbabilityMeasure_law
          exact integrable_const _)
  have hint2 : Integrable (fun t : ℝ => max 0 (t - 1 / 3))
      (highestDist unif 2 (by norm_num)).law :=
    hint.pos_part.congr (Filter.Eventually.of_forall fun t => max_comm _ _)
  have e1 : ∀ x : Fin 2 → ℝ, jointProfit x (fun j => collusionProofBid j (x j)) =
      orderStat 1 x - 1 / 3 := fun x => by rw [problem_11_4_b.2.2.1, h0]
  simp only [e1]
  refine (integral_sub (hmp.integrable_comp_of_integrable hint2)
    (hmp.integrable_comp_of_integrable hint)).symm.trans ?_
  have h1 := integral_map (μ := uniformPair.prior) hmp.measurable.aemeasurable
    (f := fun t : ℝ => max 0 (t - 1 / 3) - (t - 1 / 3))
    (by rw [hmp.map_eq]; exact (hint2.sub hint).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  refine h1.symm.trans ?_
  rw [ValueDist.integral_law_openSupport]
  change ∫ t in openSupport ((1 : ℝ) : EReal), _ = _
  rw [openSupport_coe, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 3)]
  · have h2 : ∫ t in (0 : ℝ)..(1 / 3), (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t =
        ∫ t in (0 : ℝ)..(1 / 3), (2 / 3 * t - 2 * t ^ 2) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      simp only [highestPDF, ValueDist.uniformDist_f one_pos ht',
        ValueDist.uniformDist_F one_pos (Set.Ioo_subset_Icc_self ht'),
        max_eq_left (by linarith [ht.2] : t - 1 / 3 ≤ 0)]
      norm_num
      ring
    have h3 : ∫ t in (1 / 3 : ℝ)..1, (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t =
        0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at ht
      change (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t = 0
      rw [max_eq_right (by linarith [ht.1]), sub_self, zero_mul]
    change (∫ t in (0 : ℝ)..(1 / 3), (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t) +
      (∫ t in (1 / 3 : ℝ)..1, (max 0 (t - 1 / 3) - (t - 1 / 3)) * highestPDF unif 2 t) = _
    have i1 : IntervalIntegrable (fun t : ℝ => 2 / 3 * t) volume 0 (1 / 3) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 (1 / 3) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [h2, h3, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  all_goals
    exact ((highestPDF_integrable unif (by norm_num)).1.intervalIntegrable).continuousOn_mul
      ((continuous_const.max (continuous_id.sub continuous_const)).sub
        (continuous_id.sub continuous_const)).continuousOn

end Krishna.BiddingRings

set_option linter.style.longLine false
#print axioms Krishna.BiddingRings.topOr
#print axioms Krishna.BiddingRings.topOr_le_iff
#print axioms Krishna.BiddingRings.topOr_lt_iff
#print axioms Krishna.BiddingRings.lt_topOr_iff
#print axioms Krishna.BiddingRings.le_topOr
#print axioms Krishna.BiddingRings.le_topOr_of_mem
#print axioms Krishna.BiddingRings.topOr_mono
#print axioms Krishna.BiddingRings.topOr_congr
#print axioms Krishna.BiddingRings.topOr_empty
#print axioms Krishna.BiddingRings.topOr_eq_max_top
#print axioms Krishna.BiddingRings.measurable_topOr
#print axioms Krishna.BiddingRings.topOr_update_of_notMem
#print axioms Krishna.BiddingRings.ringTop
#print axioms Krishna.BiddingRings.mem_ringTop
#print axioms Krishna.BiddingRings.ringTop_nonempty
#print axioms Krishna.BiddingRings.repChance
#print axioms Krishna.BiddingRings.repChance_nonneg
#print axioms Krishna.BiddingRings.repChance_of_notMem
#print axioms Krishna.BiddingRings.repChance_of_mem
#print axioms Krishna.BiddingRings.sum_repChance
#print axioms Krishna.BiddingRings.repChance_le_one
#print axioms Krishna.BiddingRings.repChance_of_forall_lt
#print axioms Krishna.BiddingRings.sum_repChance_mul
#print axioms Krishna.BiddingRings.ringBids
#print axioms Krishna.BiddingRings.ringBids_self
#print axioms Krishna.BiddingRings.ringBids_of_notMem
#print axioms Krishna.BiddingRings.ringBids_of_ne
#print axioms Krishna.BiddingRings.ringBids_singleton
#print axioms Krishna.BiddingRings.max_highestRival_eq
#print axioms Krishna.BiddingRings.payoff_truthful
#print axioms Krishna.BiddingRings.payoff_of_lt_reserve
#print axioms Krishna.BiddingRings.outcome_congr_of_lt
#print axioms Krishna.BiddingRings.nonserious_at_reserve
#print axioms Krishna.BiddingRings.nonserious_at_reserve_loss
#print axioms Krishna.BiddingRings.collusive
#print axioms Krishna.BiddingRings.collusive_singleton
#print axioms Krishna.BiddingRings.profitAt
#print axioms Krishna.BiddingRings.profitAt_collusive
#print axioms Krishna.BiddingRings.profitAt_secondPriceDirect
#print axioms Krishna.BiddingRings.claim_11_b_member
#print axioms Krishna.BiddingRings.claim_11_b_outsider
#print axioms Krishna.BiddingRings.claim_11_b_display
#print axioms Krishna.BiddingRings.topOr_ring
#print axioms Krishna.BiddingRings.claim_11_c_profit
#print axioms Krishna.BiddingRings.profitAt_collusive_member
#print axioms Krishna.BiddingRings.claim_11_d_ring_profit
#print axioms Krishna.BiddingRings.claim_11_d_gain
#print axioms Krishna.BiddingRings.claim_11_d_member_le
#print axioms Krishna.BiddingRings.revenueAt
#print axioms Krishna.BiddingRings.welfare_secondPriceDirect
#print axioms Krishna.BiddingRings.welfare_collusive
#print axioms Krishna.BiddingRings.revenueAt_eq
#print axioms Krishna.BiddingRings.claim_11_e
#print axioms Krishna.BiddingRings.claim_11_f_price
#print axioms Krishna.BiddingRings.claim_11_f_profits
#print axioms Krishna.BiddingRings.claim_11_a_outsider
#print axioms Krishna.BiddingRings.ringPayoff
#print axioms Krishna.BiddingRings.ringPayoff_single
#print axioms Krishna.BiddingRings.claim_11_a_ring
#print axioms Krishna.BiddingRings.claim_11_a_ring_strict
#print axioms Krishna.BiddingRings.claim_11_i_second_price
#print axioms Krishna.BiddingRings.claim_11_i_price_exceeds
#print axioms Krishna.BiddingRings.ae_ne_value
#print axioms Krishna.BiddingRings.ae_open_values
#print axioms Krishna.BiddingRings.ae_no_ties
#print axioms Krishna.BiddingRings.collusive_of_beaten
#print axioms Krishna.BiddingRings.collusive_outsider_wins
#print axioms Krishna.BiddingRings.collusive_of_no_tie
#print axioms Krishna.BiddingRings.measurable_repChance
#print axioms Krishna.BiddingRings.measurable_ringBids
#print axioms Krishna.BiddingRings.measurable_collusive
#print axioms Krishna.BiddingRings.collusive_bounds
#print axioms Krishna.BiddingRings.abs_collusive_M_le
#print axioms Krishna.BiddingRings.collusive_isRegular
#print axioms Krishna.BiddingRings.collusive_M_integrable
#print axioms Krishna.BiddingRings.q_collusive
#print axioms Krishna.BiddingRings.ringGain
#print axioms Krishna.BiddingRings.m_collusive_member
#print axioms Krishna.BiddingRings.integrable_memberPayment
#print axioms Krishna.BiddingRings.equation_11_1
#print axioms Krishna.BiddingRings.prior_box_ne_zero
#print axioms Krishna.BiddingRings.law_Iio_ne_zero
#print axioms Krishna.BiddingRings.law_Ioc_ne_zero
#print axioms Krishna.BiddingRings.integral_lt_of_measure_ne_zero
#print axioms Krishna.BiddingRings.claim_11_m_member
#print axioms Krishna.BiddingRings.claim_11_j
#print axioms Krishna.BiddingRings.ringGain_sign
#print axioms Krishna.BiddingRings.claim_11_k
#print axioms Krishna.BiddingRings.spoils
#print axioms Krishna.BiddingRings.integrable_m_collusive
#print axioms Krishna.BiddingRings.integrable_ringGain
#print axioms Krishna.BiddingRings.claim_11_l
#print axioms Krishna.BiddingRings.claim_11_m_joiner
#print axioms Krishna.BiddingRings.claim_11_m_spoils
#print axioms Krishna.BiddingRings.claim_11_m_all
#print axioms Krishna.BiddingRings.withInternal
#print axioms Krishna.BiddingRings.claim_11_same_allocation
#print axioms Krishna.BiddingRings.noncollusive_payoff_zero
#print axioms Krishna.BiddingRings.proposition_11_1
#print axioms Krishna.BiddingRings.proposition_11_1_sum
#print axioms Krishna.BiddingRings.ringGain_uniformPair
#print axioms Krishna.BiddingRings.proposition_11_1_printed_false
#print axioms Krishna.BiddingRings.ringGain_not_constant
#print axioms Krishna.BiddingRings.collusive_not_isIC
#print axioms Krishna.BiddingRings.reported
#print axioms Krishna.BiddingRings.paktFee
#print axioms Krishna.BiddingRings.paktPayoff
#print axioms Krishna.BiddingRings.paktPayoff_eq
#print axioms Krishna.BiddingRings.paktPayoff_truthful
#print axioms Krishna.BiddingRings.claim_11_n
#print axioms Krishna.BiddingRings.claim_11_n_strict
#print axioms Krishna.BiddingRings.paktReceipt
#print axioms Krishna.BiddingRings.pakt
#print axioms Krishna.BiddingRings.reported_self
#print axioms Krishna.BiddingRings.profitAt_pakt_eq_paktPayoff
#print axioms Krishna.BiddingRings.claim_11_o
#print axioms Krishna.BiddingRings.paktReceipt_eq
#print axioms Krishna.BiddingRings.sum_paktReceipt
#print axioms Krishna.BiddingRings.paktReceipt_nonneg
#print axioms Krishna.BiddingRings.paktReceipt_le
#print axioms Krishna.BiddingRings.measurable_paktReceipt
#print axioms Krishna.BiddingRings.paktReceipt_integrable
#print axioms Krishna.BiddingRings.pakt_isRegular
#print axioms Krishna.BiddingRings.claim_11_o_interim
#print axioms Krishna.BiddingRings.claim_11_n_isIC
#print axioms Krishna.BiddingRings.claim_11_n_isIR
#print axioms Krishna.BiddingRings.centreBudget
#print axioms Krishna.BiddingRings.centreBudget_eq
#print axioms Krishna.BiddingRings.centreBudget_integrable
#print axioms Krishna.BiddingRings.integral_paktReceipt
#print axioms Krishna.BiddingRings.claim_11_p
#print axioms Krishna.BiddingRings.fairShare
#print axioms Krishna.BiddingRings.claim_11_p_fairShare
#print axioms Krishna.BiddingRings.claim_11_q_no_receipts
#print axioms Krishna.BiddingRings.claim_11_q
#print axioms Krishna.BiddingRings.spoils_pos
#print axioms Krishna.BiddingRings.claim_11_q_example
#print axioms Krishna.BiddingRings.pakt_proposition_11_1
#print axioms Krishna.BiddingRings.ticketValue
#print axioms Krishna.BiddingRings.ticket_integrand_bounds
#print axioms Krishna.BiddingRings.ticket_integrand_integrable
#print axioms Krishna.BiddingRings.ticketValue_nonneg
#print axioms Krishna.BiddingRings.ticketValue_mono
#print axioms Krishna.BiddingRings.ticketValue_le
#print axioms Krishna.BiddingRings.ticketValue_eq_zero
#print axioms Krishna.BiddingRings.ticketValue_strictMono
#print axioms Krishna.BiddingRings.ticketValue_pos_iff
#print axioms Krishna.BiddingRings.ticketValue_univ
#print axioms Krishna.BiddingRings.measurePreserving_split
#print axioms Krishna.BiddingRings.integral_members_outsiders
#print axioms Krishna.BiddingRings.ticketEnv
#print axioms Krishna.BiddingRings.imputed
#print axioms Krishna.BiddingRings.imputed_isProfile
#print axioms Krishna.BiddingRings.imputed_update
#print axioms Krishna.BiddingRings.measurePreserving_imputed
#print axioms Krishna.BiddingRings.ticketEnv_finiteMeans
#print axioms Krishna.BiddingRings.claim_11_r_surplus
#print axioms Krishna.BiddingRings.ticketPayoff
#print axioms Krishna.BiddingRings.expected_auction_payoff
#print axioms Krishna.BiddingRings.ticketPayoff_eq
#print axioms Krishna.BiddingRings.ticket_to_highest
#print axioms Krishna.BiddingRings.ticket_q_eq
#print axioms Krishna.BiddingRings.abs_secondPrice_payment_le
#print axioms Krishna.BiddingRings.ticket_integrable
#print axioms Krishna.BiddingRings.ticketPayoff_linear
#print axioms Krishna.BiddingRings.claim_11_r
#print axioms Krishna.BiddingRings.claim_11_s
#print axioms Krishna.BiddingRings.ringPrice
#print axioms Krishna.BiddingRings.measurable_ringPrice
#print axioms Krishna.BiddingRings.ringPrice_univ
#print axioms Krishna.BiddingRings.ringPrice_le_iff
#print axioms Krishna.BiddingRings.exists_ringPrice_eq
#print axioms Krishna.BiddingRings.ringPrice_nonneg
#print axioms Krishna.BiddingRings.claim_11_t
#print axioms Krishna.BiddingRings.topCdf
#print axioms Krishna.BiddingRings.ringPriceCdf
#print axioms Krishna.BiddingRings.prior_real_box
#print axioms Krishna.BiddingRings.topCdf_eq
#print axioms Krishna.BiddingRings.ringPriceCdf_eq
#print axioms Krishna.BiddingRings.topCdf_nonneg
#print axioms Krishna.BiddingRings.topCdf_le_one
#print axioms Krishna.BiddingRings.topCdf_continuous
#print axioms Krishna.BiddingRings.ringPriceCdf_continuous
#print axioms Krishna.BiddingRings.ringPriceCdf_le_one
#print axioms Krishna.BiddingRings.topCdf_le_ringPriceCdf
#print axioms Krishna.BiddingRings.ringPriceCdf_univ
#print axioms Krishna.BiddingRings.ringRevenue
#print axioms Krishna.BiddingRings.ringRevenue_eq_integral
#print axioms Krishna.BiddingRings.ringPrice_integrable
#print axioms Krishna.BiddingRings.claim_11_u
#print axioms Krishna.BiddingRings.ringPrice_law_absolutelyContinuous
#print axioms Krishna.BiddingRings.ringPrice_law_univ
#print axioms Krishna.BiddingRings.claim_11_u_density
#print axioms Krishna.BiddingRings.ringRevenue_eq
#print axioms Krishna.BiddingRings.hasDerivAt_ringRevenue
#print axioms Krishna.BiddingRings.topPdf
#print axioms Krishna.BiddingRings.hasDerivAt_topCdf
#print axioms Krishna.BiddingRings.IsRingOptimal
#print axioms Krishna.BiddingRings.equation_11_4
#print axioms Krishna.BiddingRings.claim_11_v
#print axioms Krishna.BiddingRings.ringPrice_anti
#print axioms Krishna.BiddingRings.claim_11_w
#print axioms Krishna.BiddingRings.claim_11_dominance
#print axioms Krishna.BiddingRings.ringPriceCdf_insert
#print axioms Krishna.BiddingRings.ringRevenue_diff
#print axioms Krishna.BiddingRings.ringRevenue_sub_zero
#print axioms Krishna.BiddingRings.ringRevenue_continuousOn
#print axioms Krishna.BiddingRings.ringRevenue_ge
#print axioms Krishna.BiddingRings.topCdf_pos
#print axioms Krishna.BiddingRings.topCdf_lt_one
#print axioms Krishna.BiddingRings.topCdf_rpow_le
#print axioms Krishna.BiddingRings.claim_11_exclusion
#print axioms Krishna.BiddingRings.ringRevenue_tendsto
#print axioms Krishna.BiddingRings.exists_ringOptimal
#print axioms Krishna.BiddingRings.claim_11_x
#print axioms Krishna.BiddingRings.ringOptimal_mem
#print axioms Krishna.BiddingRings.proposition_11_2_general
#print axioms Krishna.BiddingRings.proposition_11_2
#print axioms Krishna.BiddingRings.ringRevenue_univ
#print axioms Krishna.BiddingRings.proposition_11_2_different_supports
#print axioms Krishna.BiddingRings.example_11_1
#print axioms Krishna.BiddingRings.claim_11_first_price_cheating
#print axioms Krishna.BiddingRings.firstPricePakt
#print axioms Krishna.BiddingRings.firstPricePakt_isMeasurable
#print axioms Krishna.BiddingRings.firstPricePakt_payoff
#print axioms Krishna.BiddingRings.claim_11_pakt_balanced
#print axioms Krishna.BiddingRings.knockoutBid
#print axioms Krishna.BiddingRings.knockoutBid_zero
#print axioms Krishna.BiddingRings.knockoutBid_of_nonpos
#print axioms Krishna.BiddingRings.knockoutBid_mul
#print axioms Krishna.BiddingRings.knockout_intervalIntegrable
#print axioms Krishna.BiddingRings.continuous_gain
#print axioms Krishna.BiddingRings.integral_highestPDF
#print axioms Krishna.BiddingRings.knockoutBid_mem
#print axioms Krishna.BiddingRings.knockoutBid_nonneg
#print axioms Krishna.BiddingRings.knockoutBid_of_le
#print axioms Krishna.BiddingRings.knockoutBid_strict
#print axioms Krishna.BiddingRings.knockoutBid_monotoneOn
#print axioms Krishna.BiddingRings.knockoutBid_continuousOn
#print axioms Krishna.BiddingRings.knockoutBid_hasDerivAt
#print axioms Krishna.BiddingRings.knockoutBid_identity
#print axioms Krishna.BiddingRings.pakt_cases
#print axioms Krishna.BiddingRings.knockoutBid_cover
#print axioms Krishna.BiddingRings.knockoutReceipt
#print axioms Krishna.BiddingRings.knockoutValue
#print axioms Krishna.BiddingRings.knockoutBid_integrable
#print axioms Krishna.BiddingRings.knockoutValue_eq
#print axioms Krishna.BiddingRings.knockout_rival
#print axioms Krishna.BiddingRings.measurePreserving_rival
#print axioms Krishna.BiddingRings.knockout_payoff_integrable
#print axioms Krishna.BiddingRings.knockout_interim
#print axioms Krishna.BiddingRings.knockoutValue_le
#print axioms Krishna.BiddingRings.proposition_11_3_reserve
#print axioms Krishna.BiddingRings.proposition_11_3
#print axioms Krishna.BiddingRings.integral_gain_highestPDF
#print axioms Krishna.BiddingRings.claim_11_pakt_payoff
#print axioms Krishna.BiddingRings.claim_11_pakt_derivative
#print axioms Krishna.BiddingRings.claim_11_pakt_efficient
#print axioms Krishna.BiddingRings.uniformValues
#print axioms Krishna.BiddingRings.uniformValues_integrable
#print axioms Krishna.BiddingRings.uniformValues_topCdf
#print axioms Krishna.BiddingRings.uniformValues_ringPriceCdf
#print axioms Krishna.BiddingRings.problem_11_1_a
#print axioms Krishna.BiddingRings.cartelReserve
#print axioms Krishna.BiddingRings.cartelReserve_spec
#print axioms Krishna.BiddingRings.problem_11_1_b
#print axioms Krishna.BiddingRings.problem_11_1_c
#print axioms Krishna.BiddingRings.mixedPayoff
#print axioms Krishna.BiddingRings.IsOptimalMix
#print axioms Krishna.BiddingRings.mixedPayoff_eq
#print axioms Krishna.BiddingRings.winChance_mem
#print axioms Krishna.BiddingRings.mixedPayoff_win
#print axioms Krishna.BiddingRings.mixedPayoff_lose
#print axioms Krishna.BiddingRings.winChance_le
#print axioms Krishna.BiddingRings.strong_bidder_optimal
#print axioms Krishna.BiddingRings.weak_bidder_optimal
#print axioms Krishna.BiddingRings.outcome_of_top
#print axioms Krishna.BiddingRings.outcome_ae
#print axioms Krishna.BiddingRings.uniformBids
#print axioms Krishna.BiddingRings.uniformBids_prob
#print axioms Krishna.BiddingRings.uniformBids_mem
#print axioms Krishna.BiddingRings.uniformBids_Iic
#print axioms Krishna.BiddingRings.mixTypes
#print axioms Krishna.BiddingRings.quarter_add
#print axioms Krishna.BiddingRings.mixTypes_prob
#print axioms Krishna.BiddingRings.mixTypes_ae
#print axioms Krishna.BiddingRings.mixTypes_real
#print axioms Krishna.BiddingRings.IsIndependentEq
#print axioms Krishna.BiddingRings.IsIndependentEq.mk
#print axioms Krishna.BiddingRings.IsIndependentEq.low
#print axioms Krishna.BiddingRings.IsIndependentEq.high
#print axioms Krishna.BiddingRings.IsIndependentEq.two
#print axioms Krishna.BiddingRings.IsIndependentEq.three
#print axioms Krishna.BiddingRings.prob_three
#print axioms Krishna.BiddingRings.ne_one_cases
#print axioms Krishna.BiddingRings.problem_11_2_a
#print axioms Krishna.BiddingRings.winAgainst
#print axioms Krishna.BiddingRings.winAgainst_spec
#print axioms Krishna.BiddingRings.no_pure_bids
#print axioms Krishna.BiddingRings.winAgainst_perm
#print axioms Krishna.BiddingRings.mixedPayoff_pure
#print axioms Krishna.BiddingRings.problem_11_2_a_no_pure
#print axioms Krishna.BiddingRings.problem_11_2_b_i
#print axioms Krishna.BiddingRings.problem_11_2_gain
#print axioms Krishna.BiddingRings.problem_11_2_b_ii
#print axioms Krishna.BiddingRings.problem_11_2_b_ii_dominated
#print axioms Krishna.BiddingRings.problem_11_3
#print axioms Krishna.BiddingRings.knockoutBid_uniform
#print axioms Krishna.BiddingRings.problem_11_3_first_price
#print axioms Krishna.BiddingRings.collusionProof
#print axioms Krishna.BiddingRings.collusionProofBid
#print axioms Krishna.BiddingRings.pick_shift
#print axioms Krishna.BiddingRings.collusionProof_interim
#print axioms Krishna.BiddingRings.problem_11_4_a
#print axioms Krishna.BiddingRings.jointProfit
#print axioms Krishna.BiddingRings.problem_11_4_b
#print axioms Krishna.BiddingRings.problem_11_4_b_refusal
