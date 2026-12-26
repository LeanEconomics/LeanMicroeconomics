/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.VCGSecondPrice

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
