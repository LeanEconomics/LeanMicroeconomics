/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.EfficientCollusion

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
