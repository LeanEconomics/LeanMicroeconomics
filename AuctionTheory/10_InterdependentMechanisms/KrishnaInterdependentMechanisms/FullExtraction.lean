/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.BeliefMatrices
import KrishnaInterdependentMechanisms.DiscreteValuations
import KrishnaInterdependentMechanisms.SecondPriceAndEnglish

/-!
# Full surplus extraction

Krishna, *Auction Theory*, Section 10.2, pp. 151-153.

* `withLottery K c`: the mechanism `K` with the additional payments `c_i(x_{-i})`. This keeps
  truth-telling an ex post equilibrium (`withLottery_exPost`) and lowers the expected payoffs by
  `Π_i c_i` (`withLottery_payoff`).
* `cremer_mcLean`: whenever the matrices of beliefs have full row rank, *every* direct mechanism in
  which truth-telling is an ex post equilibrium can be changed in this way so that all expected
  payoffs are zero.
* `proposition_10_2`: Proposition 10.2, from the generalized VCG mechanism with priorities.
  `proposition_10_2_optimal`: its revenue is the expected highest value, which no feasible and
  individually rational mechanism exceeds. `proposition_10_2_strict`: with the generalized VCG
  mechanism as printed, under the stronger crossing condition that it needs.
* `claim_10_private_extraction`: with private values the optimal mechanism is the second-price
  auction with the payments `c_i(x_{-i})` added, and truth-telling is optimal whatever the others
  report. `claim_10_private_price` and `claim_10_private_price_printed_false` compare the payment
  (10.3) with that of the second-price auction.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {P : SignalLaw X}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- **The Crémer-McLean payments** (Krishna, p. 152): buyer `i` pays `c_i(x_{-i})` in addition to
his payment in the mechanism `K`. -/
def withLottery (K : Mechanism X) (c : ∀ i, OthersSignals X i → ℝ) : Mechanism X where
  alloc := K.alloc
  pay x i := K.pay x i + c i fun j => x j

omit [Fintype ι] [∀ i, Fintype (X i)] in
/-- Truth-telling remains an ex post equilibrium, because the additional payment does not depend on
the buyer's own report (Krishna, pp. 152-153). -/
theorem withLottery_exPost {K : Mechanism X} {v : ι → (∀ j, X j) → ℝ}
    (h : IsExPostEq K v (truthful X)) (c : ∀ i, OthersSignals X i → ℝ) :
    IsExPostEq (withLottery K c) v (truthful X) := by
  intro x i z
  have h1 := h x i z
  have h2 : (fun j : {j // j ≠ i} => Function.update x i z j) = fun j : {j // j ≠ i} => x j :=
    funext fun j => Function.update_of_ne j.2 _ _
  rw [playAt_truthful] at h1 ⊢
  simp only [outcomePayoff, withLottery] at h1 ⊢
  rw [h2]
  linarith

/-- The lottery `c_i` lowers the expected payoff with the signal `s` by its expected value given
`s`. -/
theorem withLottery_payoff (K : Mechanism X) (v : ι → (∀ j, X j) → ℝ)
    (c : ∀ i, OthersSignals X i → ℝ) (i : ι) (s : X i) :
    interimPayoff P (withLottery K c) v (truthful X) i s s =
      interimPayoff P K v (truthful X) i s s - ∑ y, P.beliefs i s y * c i y := by
  have h1 := interimPayoff_self (P := P) (withLottery K c) v (truthful X) i s
  have h2 := interimPayoff_self (P := P) K v (truthful X) i s
  simp only [truthful] at h1 h2
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg (· - _) h2.symm)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : (fun j : {j // j ≠ i} => glue i s y j) = y := funext fun j => glue_ne i s y j
  have h4 : (withLottery K c).pay (playAt (truthful X) (glue i s y)) i =
      K.pay (playAt (truthful X) (glue i s y)) i + c i y :=
    congrArg (fun z => K.pay (playAt (truthful X) (glue i s y)) i + c i z) h3
  rw [outcomePayoff, h4, outcomePayoff]
  simp only [withLottery]
  ring

/-- **The construction of Crémer and McLean** (Krishna, pp. 152-153). Let truth-telling be an ex
post equilibrium of the direct mechanism `K`, for any values, and let every matrix of beliefs have
full row rank. Then there are payments `c_i(x_{-i})` that make every expected payoff zero and keep
truth-telling an ex post equilibrium. -/
theorem cremer_mcLean {K : Mechanism X} {v : ι → (∀ j, X j) → ℝ}
    (h : IsExPostEq K v (truthful X))
    (hrank : ∀ i, (P.beliefs i).rank = Fintype.card (X i)) :
    ∃ c : ∀ i, OthersSignals X i → ℝ, IsExPostEq (withLottery K c) v (truthful X) ∧
      ∀ i s, interimPayoff P (withLottery K c) v (truthful X) i s s = 0 := by
  choose c hc using fun i =>
    exists_lottery (hrank i) fun s => interimPayoff P K v (truthful X) i s s
  exact ⟨c, withLottery_exPost h c, fun i s => by rw [withLottery_payoff, hc, sub_self]⟩

/-- Some order of the buyers, used to break ties. -/
noncomputable def buyerRank (ι : Type*) [Fintype ι] (i : ι) : ℕ := Fintype.equivFin ι i

omit [DecidableEq ι] in
theorem buyerRank_injective : Function.Injective (buyerRank ι) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

/-- **Proposition 10.2** (Krishna, p. 152). Suppose signals are discrete, the values satisfy the
single crossing condition (10.4), and every matrix of beliefs `Π_i` has full row rank `t_i`. Then
there is a direct mechanism in which truth-telling is an ex post equilibrium, the allocation is
efficient, and the expected payoff of every buyer is zero at every signal. It is the generalized VCG
mechanism with the additional payments `c_i(x_{-i})`, where ties are broken by priority, not at
random: see `claim_10_discrete_printed_false`. -/
theorem proposition_10_2 [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ c : ∀ i, OthersSignals W.Signal i → ℝ,
      IsExPostEq (withLottery (priorityVCG (buyerRank ι) W) c) W.v (truthful W.Signal) ∧
      EfficientRule W.v (withLottery (priorityVCG (buyerRank ι) W) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (priorityVCG (buyerRank ι) W) c) W.v
        (truthful W.Signal) i s s = 0 := by
  have h := claim_10_discrete hW (buyerRank_injective (ι := ι))
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) h.1.1 fun i => by rw [hrank, Fintype.card_fin]
  exact ⟨c, h1, h.2, h2⟩

/-- **Proposition 10.2 with equal division of ties**: under the stronger condition that a buyer with
a maximal value has the only maximal value one step higher, the mechanism `(Q*, M^C)` of the book
does it. -/
theorem proposition_10_2_strict [Nonempty ι] {W : DiscreteValuations ι} (hW : W.StrictCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ c : ∀ i, OthersSignals W.Signal i → ℝ,
      IsExPostEq (withLottery (discreteVCG W) c) W.v (truthful W.Signal) ∧
      EfficientRule W.v (withLottery (discreteVCG W) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (discreteVCG W) c) W.v (truthful W.Signal) i s s = 0 := by
  have h := claim_10_discrete_strict hW
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) h.1.1 fun i => by rw [hrank, Fintype.card_fin]
  exact ⟨c, h1, h.2, h2⟩

/-- **The mechanism of Proposition 10.2 is optimal** (Krishna, p. 151). Its revenue is the expected
highest value, and no mechanism with feasible allocations earns more in strategies that give no
buyer a negative expected payoff at any signal. -/
theorem proposition_10_2_optimal [Nonempty ι] {W : DiscreteValuations ι} (hW : W.SingleCrossing)
    {P : SignalLaw W.Signal} (hrank : ∀ i, (P.beliefs i).rank = W.t i) :
    ∃ K : Mechanism W.Signal, IsExPostEq K W.v (truthful W.Signal) ∧
      revenue P K (truthful W.Signal) = surplus P W.v ∧
      ∀ (B : ι → Type*) (Γ : Mechanism B) (β : ∀ i, W.Signal i → B i),
        (∀ b, Γ.alloc b ∈ saleAlloc ι) → (∀ i s, 0 ≤ interimPayoff P Γ W.v β i s (β i s)) →
          revenue P Γ β ≤ revenue P K (truthful W.Signal) := by
  obtain ⟨c, h1, h2, h3⟩ := proposition_10_2 hW hrank
  have h4 := revenue_eq_surplus (P := P) (β := truthful W.Signal) h2 h3
  exact ⟨_, h1, h4, fun B Γ β hf hir => h4 ▸ revenue_le_surplus W.nonneg hf hir⟩

/-! ### Private values -/

omit [∀ i, Fintype (X i)] in
/-- The second-price auction as a direct mechanism, when buyer `i` with the signal `s` bids his
value `u_i(s)`. -/
noncomputable def secondPriceOf (u : ∀ i, X i → ℝ) : Mechanism X where
  alloc x i := PrivateValues.winProb 0 (fun k => u k (x k)) i
  pay x i := (PrivateValues.secondPrice ι 0).payment (fun k => u k (x k)) i

/-- **Full extraction with private values** (Krishna, p. 153). If `v_i(x) = u_i(x_i) ≥ 0` and the
matrices of beliefs have full row rank, there are payments `c_i(x_{-i})` such that the second-price
auction with these payments added extracts all surplus. Truth-telling is optimal in it whatever the
others report (`a` are the reports, `x_i` the signal of `i`, and `z` another report). -/
theorem claim_10_private_extraction [Nontrivial ι] {u : ∀ i, X i → ℝ} (h0 : ∀ i s, 0 ≤ u i s)
    (hrank : ∀ i, (P.beliefs i).rank = Fintype.card (X i)) :
    ∃ c : ∀ i, OthersSignals X i → ℝ,
      (∀ (a x : ∀ j, X j) i z,
        outcomePayoff (withLottery (secondPriceOf u) c) (fun i x => u i (x i)) i
            (Function.update a i z) x ≤
          outcomePayoff (withLottery (secondPriceOf u) c) (fun i x => u i (x i)) i
            (Function.update a i (x i)) x) ∧
      EfficientRule (fun i x => u i (x i)) (withLottery (secondPriceOf u) c).alloc ∧
      ∀ i s, interimPayoff P (withLottery (secondPriceOf u) c) (fun i x => u i (x i))
        (truthful X) i s s = 0 := by
  have hbid : ∀ (a : ∀ j, X j) i z, (fun k => u k (Function.update a i z k)) =
      Function.update (fun k => u k (a k)) i (u i z) := by
    intro a i z
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  have hK : IsExPostEq (secondPriceOf u) (fun i x => u i (x i)) (truthful X) := by
    intro x i z
    rw [playAt_truthful]
    have h := PrivateValues.secondPrice_payoff_le_self 0 (fun k => u k (x k)) i (u i (x i)) (u i z)
    rw [PrivateValues.Format.payoff_eq, PrivateValues.Format.payoff_eq, ← hbid, ← hbid,
      Function.update_eq_self] at h
    exact h
  obtain ⟨c, h1, h2⟩ := cremer_mcLean (P := P) hK hrank
  refine ⟨c, fun a x i z => ?_, fun x => ⟨⟨fun i => PrivateValues.winProb_nonneg _ _ i, ?_⟩,
    fun i hi k => ?_⟩, h2⟩
  · have h3 := h1 (Function.update a i (x i)) i z
    rw [playAt_truthful, Function.update_idem] at h3
    simpa only [outcomePayoff, Function.update_self] using h3
  · exact PrivateValues.sum_winProb ⟨Classical.arbitrary ι, h0 _ _⟩
  · exact (PrivateValues.mem_winners.1 (PrivateValues.winProb_pos_iff.1 hi)).2 k

/-- **The payment (10.3) with private values** (Krishna, p. 153): if values are the signals
themselves, `v_i(x) = Δ x_i`, the generalized VCG mechanism has the payments of the second-price
auction. -/
theorem claim_10_private_price [Nontrivial ι] {W : DiscreteValuations ι} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ i x, W.v i x = δ * (x i : ℕ)) (x : ∀ j, W.Signal j) (i : ι) :
    (discreteVCG W).pay x i =
      (PrivateValues.secondPrice ι 0).payment (fun k => δ * ((x k : ℕ) : ℝ)) i := by
  classical
  have h0 : ∀ k, 0 ≤ W.v k x := fun k => W.nonneg k x
  have hb : (fun k => W.v k x) = fun k => δ * ((x k : ℕ) : ℝ) := funext fun k => hv k x
  have ha := equalShare_eq_winProb h0 i
  rw [hb] at ha
  rw [PrivateValues.secondPrice_payment, ← ha]
  change equalShare W.v x i * W.v i _ = _
  by_cases hw : ∀ k, W.v k x ≤ W.v i x
  swap
  · have : equalShare W.v x i = 0 :=
      le_antisymm (not_lt.1 fun hp => hw (equalShare_pos_iff.1 hp))
        ((efficientRule_equalShare W.v x).1.1 i)
    rw [this, zero_mul, zero_mul]
  congr 1
  obtain ⟨m, hm, hm'⟩ :=
    PrivateValues.exists_highestRival_eq (fun k => δ * ((x k : ℕ) : ℝ)) i
  have hmi : (x m : ℕ) ≤ x i := by
    have := hw m
    rw [hv, hv] at this
    exact_mod_cast le_of_mul_le_mul_left this hδ
  -- the smallest winning report of `i` is the highest signal among the others
  have hl : IsLeast {z | 0 < equalShare W.v (Function.update x i z) i}
      (⟨x m, hmi.trans_lt (x i).2⟩ : Fin (W.t i)) := by
    constructor
    · refine equalShare_pos_iff.2 fun k => ?_
      rw [hv, hv, Function.update_self]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
      · rw [Function.update_of_ne hk]
        have := PrivateValues.le_highestRival (fun k => δ * ((x k : ℕ) : ℝ)) hk
        rw [hm'] at this
        exact le_of_mul_le_mul_left this hδ
    · intro z hz
      have := equalShare_pos_iff.1 hz m
      rw [hv, hv, Function.update_self, Function.update_of_ne hm] at this
      have h1 := le_of_mul_le_mul_left this hδ
      exact_mod_cast h1
  rw [pivotalSignal_eq hl, hv, Function.update_self, hm', max_eq_right (by positivity)]

/-- Two buyers with private values: buyer 1 has the value `0` or `2`, buyer 2 has `0` or `1`. -/
def unevenPrivate : DiscreteValuations (Fin 2) where
  t _ := 2
  v i x := if i = 0 then 2 * ((x 0 : ℕ) : ℝ) else ((x 1 : ℕ) : ℝ)
  nonneg i x := by split_ifs <;> positivity
  v_zero i x h := by simp [h]
  mono i j x z hz := by
    fin_cases i <;> fin_cases j <;> simp [hz]
  strict i x z hz := by
    fin_cases i <;> simp [hz]

/-- **The payment (10.3) need not be the second price when private values are discrete** (compare
Krishna, p. 153, "the VCG mechanism (also a second-price auction)"). In `unevenPrivate` the values
at the signals `(1, 1)` are `2` and `1`. In the second-price auction buyer 1 pays `1`. In the
generalized VCG mechanism he pays his own value at the smallest signal with which he wins, `2`. -/
theorem claim_10_private_price_printed_false :
    (∀ i x y, x i = y i → unevenPrivate.v i x = unevenPrivate.v i y) ∧
    ∃ x, (discreteVCG unevenPrivate).pay x 0 = 2 ∧
      (PrivateValues.secondPrice (Fin 2) 0).payment (fun k => unevenPrivate.v k x) 0 = 1 := by
  classical
  refine ⟨fun i x y h => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · change 2 * ((x 0 : ℕ) : ℝ) = 2 * ((y 0 : ℕ) : ℝ)
      rw [h]
    · change ((x 1 : ℕ) : ℝ) = ((y 1 : ℕ) : ℝ)
      rw [h]
  let x : ∀ j, unevenPrivate.Signal j := fun j => (⟨1, Nat.one_lt_two⟩ : Fin 2)
  have e0 : ∀ z, unevenPrivate.v 0 (Function.update x 0 z) = 2 * ((z : ℕ) : ℝ) := fun z => rfl
  have e1 : ∀ z, unevenPrivate.v 1 (Function.update x 0 z) = 1 := fun z =>
    show ((1 : ℕ) : ℝ) = 1 from Nat.cast_one
  have hx : Function.update x 0 (x 0) = x := Function.update_eq_self _ _
  have v0 : unevenPrivate.v 0 x = 2 := by
    rw [← hx, e0]; simp [x]
  have v1 : unevenPrivate.v 1 x = 1 := by rw [← hx, e1]
  have hs : equalShare unevenPrivate.v x 0 = 1 := by
    refine (equation_10_2 _ _ 0).1 fun k hk => ?_
    rw [show k = 1 by omega, v0, v1]
    norm_num
  have hl : IsLeast {z | 0 < equalShare unevenPrivate.v (Function.update x 0 z) 0} (x 0) := by
    refine ⟨by change 0 < equalShare _ _ _; rw [hx, hs]; exact one_pos, fun z hz => ?_⟩
    have := equalShare_pos_iff.1 hz 1
    rw [e0, e1] at this
    have h1 : (z : ℕ) ≠ 0 := fun h => by rw [h] at this; norm_num at this
    exact Nat.one_le_iff_ne_zero.2 h1
  refine ⟨x, ?_, ?_⟩
  · change equalShare unevenPrivate.v x 0 * unevenPrivate.v 0 _ = 2
    rw [hs, pivotalSignal_eq hl, hx, v0, one_mul]
  · obtain ⟨m, hm, hm'⟩ :=
      PrivateValues.exists_highestRival_eq (fun k => unevenPrivate.v k x) 0
    rw [PrivateValues.secondPrice_payment, ← equalShare_eq_winProb
      (fun k => unevenPrivate.nonneg k x), hs, hm', show m = 1 by omega, v1]
    norm_num

end Krishna.InterdependentMechanisms
