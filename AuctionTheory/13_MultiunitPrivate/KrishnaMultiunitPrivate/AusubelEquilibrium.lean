/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.OpenAuctions
import KrishnaMultiunitPrivate.VickreyAuction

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
