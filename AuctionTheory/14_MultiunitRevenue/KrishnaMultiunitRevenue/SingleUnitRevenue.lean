/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DiscriminatorySingleUnit
import KrishnaMultiunitRevenue.PositiveRevenue
import KrishnaMultiunitRevenue.UniformSignals

/-!
# Revenue equivalence with single-unit demand

Krishna, *Auction Theory*, p. 206: "when each bidder has use for at most one unit [...] the
discriminatory and uniform-price auctions allocate efficiently. In this case, the revenue
equivalence principle derived above can be applied, so the two auctions are revenue equivalent to
the Vickrey auction."

There are `N` bidders with use for one unit, `K < N` units, and independent values with a common
atomless distribution `ν` on `[0, ∞)`. In the Vickrey and the uniform-price auction the equilibrium
is truthful; in the discriminatory auction it is `E[Y_K | Y_K < x]` (Chapter 13).

* `ae_interval_pos_right`: almost surely `Y` is not in a gap of its distribution above `t`.
* `oneUnit_pay_mem`: nobody pays more than his bid.
* `claim_14_single_equilibria`: the three equilibria, against all vectors of `K` bids.
* `claim_14_single_allocation`: the three equilibria have the same allocation rule.
* `claim_14_single_payments`: by revenue equivalence, all expected payments and payoffs agree.
* `claim_14_single_revenue`: the expected revenues agree if the values have a finite mean.
* `single_instance`: the assumptions hold for values that are uniform on `[0, 1]`.
* `claim_14_multiunit_inefficient`: with multiunit demand the uniform-price auction is not
  efficient.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- For given `t`, almost surely `Y` is not in the interval of probability zero to the right of
`t`. -/
theorem ae_interval_pos_right (L : Measure ℝ) [NullSingletonClass L] (t : ℝ) :
    ∀ᵐ y ∂L, t < y → 0 < L (Set.Ico t y) := by
  have h1 : L.restrict (Set.Ici t) {y | L (Set.Ico t y) = 0} ≤ 0 := by
    refine measure_le_of_initial (fun s hs r hr => ?_) fun s hs => ?_
    · exact measure_mono_null (Set.Ico_subset_Ico_right hr) hs
    · rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ici_inter_Iio]
      exact le_of_eq hs
  refine measure_mono_null (fun y hy => ?_)
    (le_antisymm ((Measure.le_restrict_apply _ _).trans h1) (zero_le))
  have h2 : ¬ (t < y → 0 < L (Set.Ico t y)) := hy
  push Not at h2
  exact ⟨le_antisymm h2.2 (zero_le), h2.1.le⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

omit [Nontrivial ι] [Fintype ι] [DecidableEq ι] in
theorem totalValue_oneUnitBid_le (s : {b : ℝ // 0 ≤ b}) (n : ℕ) :
    totalValue (oneUnitBid K s).1 n ≤ s.1 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simpa [totalValue] using s.2
  refine (Finset.sum_le_sum (g := fun k : Fin K => if k = ⟨0, hK⟩ then s.1 else 0)
    fun k _ => ?_).trans_eq (by simp)
  by_cases h : k = ⟨0, hK⟩
  · rw [ite_eq_left h, h, oneUnitBid_first rfl]
    split_ifs
    exacts [le_rfl, s.2]
  · rw [ite_eq_right h, oneUnitBid_zero s k fun h' => h (Fin.ext h'), ite_self]

/-- A bidder who submits the single bid `s` pays between `0` and `s` in each of the auctions. -/
theorem oneUnit_pay_mem (b : ι → BidVec K) (i : ι) {s : {b : ℝ // 0 ≤ b}}
    (hs : b i = oneUnitBid K s) :
    (0 ≤ (ofFormat (discriminatory ι K)).pay b i ∧
        (ofFormat (discriminatory ι K)).pay b i ≤ s.1) ∧
      (0 ≤ (ofFormat (uniformPrice ι K)).pay b i ∧
        (ofFormat (uniformPrice ι K)).pay b i ≤ s.1) ∧
      (0 ≤ (ofFormat (vickrey ι K)).pay b i ∧ (ofFormat (vickrey ι K)).pay b i ≤ s.1) := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  have h0 : ∀ j k, 0 ≤ (b j).1 k := fun j => (b j).2.2
  have hD : ∀ S : Finset (ι × Fin K),
      (discriminatory ι K).pay (fun j => (b j).1) i (units S i) ≤ s.1 := fun S => by
    change totalValue (b i).1 _ ≤ _
    rw [hs]
    exact totalValue_oneUnitBid_le s _
  have hV : ∀ S : Finset (ι × Fin K),
      0 ≤ (vickrey ι K).pay (fun j => (b j).1) i (units S i) := fun S =>
    totalValue_nonneg (fun k => competing_nonneg h0 i _) _
  have hO := fun S (hS : IsWinning (fun j => (b j).1) S) => claim_12_payment_order hb hS i
  exact ⟨⟨le_tieAverage fun S hS => (hV S).trans ((hO S hS).1.trans (hO S hS).2),
      tieAverage_le fun S _ => hD S⟩,
    ⟨le_tieAverage fun S hS => (hV S).trans (hO S hS).1,
      tieAverage_le fun S hS => (hO S hS).2.trans (hD S)⟩,
    ⟨le_tieAverage fun S _ => hV S,
      tieAverage_le fun S hS => (hO S hS).1.trans ((hO S hS).2.trans (hD S))⟩⟩

variable (ν : Measure {b : ℝ // 0 ≤ b}) [IsProbabilityMeasure ν]

/-- With strategies that consist of one bid the expectations of the text exist, without a bound on
the bids. -/
theorem oneUnit_isRegular {A : MultiunitFormat ι K} (hA : A.IsMeasurable)
    {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}} (hγ : Measurable γ)
    (hpay : ∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
      0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) :
    (ofFormat A).IsRegular (fun _ : ι => ν) (fun _ t => oneUnitBid K (γ t)) := by
  set β : ι → {b : ℝ // 0 ≤ b} → BidVec K := fun _ t => oneUnitBid K (γ t) with hβdef
  have hβ : ∀ i, Measurable (β i) := fun _ => measurable_oneUnitBid.comp hγ
  have hg : ∀ i z, Measurable fun (x : ι → {b : ℝ // 0 ≤ b}) j =>
      (Function.update (playAt β x) i (β i z) j).1 := fun i z => measurable_bidsWith hβ i (β i z)
  have hm : ∀ i z, Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      A.payment (fun j => (Function.update (playAt β x) i (β i z) j).1) i := fun i z =>
    measurable_tieAverage (hg i z) fun S => (hA i _).comp (hg i z)
  refine ⟨fun i z n => measurable_tieAverage (hg i z) fun _ => measurable_const, hm, fun i z => ?_⟩
  refine Integrable.of_bound (hm i z).aestronglyMeasurable (γ z).1
    (Filter.Eventually.of_forall fun x => ?_)
  have h := hpay (Function.update (playAt β x) i (β i z)) i (γ z) (Function.update_self i _ _)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- The type with the value `0`. -/
def zeroValue : {b : ℝ // 0 ≤ b} := ⟨0, le_rfl⟩

/-- **p. 206** (Krishna), the equilibria with single-unit demand: truthful bidding in the Vickrey
and in the uniform-price auction, and the bid `E[Y_K | Y_K < x]` in the discriminatory auction. All
vectors of `K` bids are allowed as deviations. -/
theorem claim_14_single_equilibria (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ((ofFormat (vickrey ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE (fun _ => oneUnitBid K) ∧
      ((ofFormat (uniformPrice ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE (fun _ => oneUnitBid K) ∧
      ((ofFormat (discriminatory ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE
          fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) := by
  rw [ofFormat_game, ofFormat_game, ofFormat_game]
  refine ⟨(proposition_13_1_exPost _ _ fun _ => measurable_oneUnitBid).1, ?_,
    claim_13_single_discriminatory ν hK hN hν⟩
  have hbid : Measurable fun (x : ι → {b : ℝ // 0 ≤ b}) j => (oneUnitBid K (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp (measurable_oneUnitBid.comp (measurable_pi_apply j))
  have hpay := fun (i : ι) (x : ι → {b : ℝ // 0 ≤ b}) =>
    single_payoff_truthful (b := fun j => (oneUnitBid K (x j)).1)
      (fun j => (oneUnitBid K (x j)).2.1) (fun j => (oneUnitBid K (x j)).2.2) i (f := ⟨0, hK⟩) rfl
        (oneUnitBid_zero (x i))
  refine (noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal fun i =>
    (claim_13_single_dominant (SignalStructure.indep fun _ : ι => ν) (fun _ => oneUnitBid K)
      (fun _ t => oneUnitBid_zero t) i).isAlwaysOptimal) (fun i => ?_) (fun i x => ?_)
        (C := fun _ t => t.1) fun i x => ?_).1
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · exact (le_max_right _ _).trans_eq (hpay i x).symm
  · refine (hpay i x).trans_le (max_le ?_ (x i).2)
    have h1 := competing_nonneg (b := fun j => (oneUnitBid K (x j)).1)
      (fun j => (oneUnitBid K (x j)).2.2) i (Fin.rev ⟨0, hK⟩)
    rw [oneUnitBid_first rfl]
    linarith

/-- **p. 206** (Krishna): with single-unit demand the three auctions have the same allocation rule:
the first unit is won if and only if the value is one of the `K` highest. The probabilities of
winning are the same for every type. -/
theorem claim_14_single_allocation (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (i : ι) (t : {b : ℝ // 0 ≤ b}) :
    (ofFormat (uniformPrice ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i
        (oneUnitBid K t) =
      (ofFormat (vickrey ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) ∧
    (ofFormat (discriminatory ι K)).allocProb (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
          (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) ⟨0, hK⟩ =
      (ofFormat (vickrey ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t)
        ⟨0, hK⟩ := by
  refine ⟨rfl, ?_⟩
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  set L := kthLaw ν (Fintype.card ι - 1) K with hL
  have hY : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  have h1 : ∀ᵐ y ∂L, y ≠ t.1 ∧ conditionalMean L y ≠ conditionalMean L t.1 ∧
      (conditionalMean L y < conditionalMean L t.1 ↔ y < t.1) := by
    filter_upwards [ae_interval_pos (L := L), ae_interval_pos_right L t.1, h0,
      Measure.ae_ne L t.1] with y hy1 hy2 hy0 hne
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have h2 := conditionalMean_lt h0 hy0 h.le (hy1 _ h)
      exact ⟨h2.ne, iff_of_true h2 h⟩
    · have h2 := conditionalMean_lt h0 t.2 h.le (hy2 h)
      exact ⟨h2.ne', iff_of_false h2.not_gt h.not_gt⟩
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν),
      let y := orderStat K fun j : {j // j ≠ i} => (x j).1
      y ≠ t.1 ∧ conditionalMean L y ≠ conditionalMean L t.1 ∧
        (conditionalMean L y < conditionalMean L t.1 ↔ y < t.1) := by
    rw [hL, kthLaw_eq ν i] at h1
    rw [hL, kthLaw_eq ν i]
    exact ae_of_ae_map hY.aemeasurable h1
  refine integral_congr_ae (h2.mono fun x hx => ?_)
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hcD : competing (fun j => (Function.update (playAt (fun _ : ι => fun t =>
      oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) x) i
        (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) j).1) i (Fin.rev ⟨0, hK⟩) =
          conditionalMean L (orderStat K fun j : {j // j ≠ i} => (x j).1) :=
    (competing_bidsWith _ i _ x _).trans (kthMeanBid_rival ν hK hN i x)
  have hcV : competing (fun j => (Function.update (playAt (fun _ : ι => oneUnitBid K) x) i
      (oneUnitBid K t) j).1) i (Fin.rev ⟨0, hK⟩) =
        orderStat K fun j : {j // j ≠ i} => (x j).1 :=
    (competing_bidsWith (fun _ : ι => oneUnitBid K) i _ x _).trans (competing_single hK hN x i)
  have hD : (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)).1 ⟨0, hK⟩ = conditionalMean L t.1 :=
    (oneUnitBid_first rfl _).trans (kthMeanBid_eq ν hK hN t)
  have hV : (oneUnitBid K t).1 ⟨0, hK⟩ = t.1 := oneUnitBid_first rfl _
  change (ofFormat _).winProb _ _ _ = (ofFormat _).winProb _ _ _
  rw [ofFormat_winProb_eq _ _ _ _ (by rw [hcD, Function.update_self, hD]; exact hx2),
    ofFormat_winProb_eq _ _ _ _ (by rw [hcV, Function.update_self, hV]; exact hx1), hcD, hcV,
    Function.update_self, Function.update_self, hD, hV]
  simp only [hx3]

/-- **p. 206** (Krishna): with single-unit demand, the expected payments and payoffs of every type
in the uniform-price and in the discriminatory auction are those in the Vickrey auction. This is
revenue equivalence, `payoff_equivalence`, for the equilibria of `claim_14_single_equilibria`. -/
theorem claim_14_single_payments (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (i : ι) (t : {b : ℝ // 0 ≤ b}) :
    (ofFormat (uniformPrice ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) =
      (ofFormat (vickrey ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) ∧
    (ofFormat (discriminatory ι K)).expPay (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
          (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) =
      (ofFormat (vickrey ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) := by
  obtain ⟨hV, hU, hD⟩ := claim_14_single_equilibria ν hK hN hν
  have hm := measurable_kthMeanBid (ι := ι) ν hK hN
  have rV := oneUnit_isRegular (ι := ι) (K := K) ν vickrey_isMeasurable measurable_id
    fun b i s hs => (oneUnit_pay_mem b i hs).2.2
  have rU := oneUnit_isRegular (ι := ι) (K := K) ν uniformPrice_isMeasurable measurable_id
    fun b i s hs => (oneUnit_pay_mem b i hs).2.1
  have rD := oneUnit_isRegular (ι := ι) (K := K) ν discriminatory_isMeasurable hm
    fun b i s hs => (oneUnit_pay_mem b i hs).1
  have hdot : ∀ (q : Fin K → ℝ) (t : {b : ℝ // 0 ≤ b}),
      q ⬝ᵥ (oneUnitBid K t).1 = q ⟨0, hK⟩ * t.1 := fun q t => by
    rw [dotProduct, Finset.sum_eq_single ⟨0, hK⟩]
    · rw [oneUnitBid_first rfl]
    · intro k _ hk
      rw [oneUnitBid_zero t k fun h => hk (Fin.ext h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hray : ∀ t ∈ (Set.univ : Set {b : ℝ // 0 ≤ b}), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t' ∈ (Set.univ : Set {b : ℝ // 0 ≤ b}),
        (oneUnitBid K t').1 = s • (oneUnitBid K t).1 := fun t _ s hs => by
    refine ⟨⟨s * t.1, mul_nonneg hs.1 t.2⟩, Set.mem_univ _, funext fun k => ?_⟩
    change (oneUnitBid K _).1 k = s * (oneUnitBid K t).1 k
    by_cases hk : (k : ℕ) = 0
    · rw [oneUnitBid_first hk, oneUnitBid_first hk]
    · rw [oneUnitBid_zero _ k hk, oneUnitBid_zero _ k hk, mul_zero]
  have hz : (oneUnitBid K zeroValue).1 = 0 := funext fun k => by
    by_cases hk : (k : ℕ) = 0
    · exact oneUnitBid_first hk _
    · exact oneUnitBid_zero _ k hk
  have hzero : ∀ {A : MultiunitFormat ι K} {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}},
      (γ zeroValue).1 = 0 →
      (∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
        0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) →
      (ofFormat A).expPay (fun _ => ν) (fun _ t => oneUnitBid K (γ t)) i
        (oneUnitBid K (γ zeroValue)) = 0 := fun {A γ} hγ hpay => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    have h := hpay (Function.update (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i
      (oneUnitBid K (γ zeroValue))) i (γ zeroValue) (Function.update_self i _ _)
    exact le_antisymm (h.2.trans_eq hγ) h.1
  have zV := hzero (A := vickrey ι K) (γ := fun t => t) rfl
    fun b i s hs => (oneUnit_pay_mem b i hs).2.2
  have zU := hzero (A := uniformPrice ι K) (γ := fun t => t) rfl
    fun b i s hs => (oneUnit_pay_mem b i hs).2.1
  have zD := hzero (A := discriminatory ι K) (γ := kthMeanBid ν (Fintype.card ι) K) (by
    have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
    have h1 := conditionalMean_mem (kthLaw_nonneg ν hK hN) (le_refl (0 : ℝ))
    rw [kthMeanBid_eq ν hK hN]
    exact le_antisymm h1.2 h1.1) fun b i s hs => (oneUnit_pay_mem b i hs).1
  have hb := fun _ : ι => measurable_oneUnitBid (K := K)
  have eU := payoff_equivalence (T := fun _ => Set.univ) hb rV rU
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hV)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hU) (i := i) hray (fun t _ => rfl)
    (t₀ := zeroValue) (Set.mem_univ _) hz (t := t) (Set.mem_univ _)
  have eD := payoff_equivalence (T := fun _ => Set.univ) hb rV rD
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hV)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hD) (i := i) hray (fun t _ => by
      rw [hdot, hdot]
      congr 1
      exact (claim_14_single_allocation ν hK hN hν i t).2.symm)
    (t₀ := zeroValue) (Set.mem_univ _) hz (t := t) (Set.mem_univ _)
  have h1 := eU.2
  have h2 := eD.2
  simp only [id_eq] at h1 h2
  rw [zV, zU, sub_self, sub_zero] at h1
  rw [zV, zD, sub_self, sub_zero] at h2
  exact ⟨h1, h2⟩

/-- **p. 206** (Krishna): with single-unit demand the uniform-price and the discriminatory auction
are "revenue equivalent to the Vickrey auction". The values are assumed to have a finite mean. -/
theorem claim_14_single_revenue (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (hmean : Integrable (fun t : {b : ℝ // 0 ≤ b} => t.1) ν) :
    expRevenue (ofFormat (uniformPrice ι K)) (fun _ => ν) (fun _ => oneUnitBid K) =
      expRevenue (ofFormat (vickrey ι K)) (fun _ => ν) (fun _ => oneUnitBid K) ∧
    expRevenue (ofFormat (discriminatory ι K)) (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) =
      expRevenue (ofFormat (vickrey ι K)) (fun _ => ν) (fun _ => oneUnitBid K) := by
  have hm := measurable_kthMeanBid (ι := ι) ν hK hN
  have hle : ∀ t : {b : ℝ // 0 ≤ b}, (kthMeanBid ν (Fintype.card ι) K t).1 ≤ t.1 := fun t => by
    have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
    rw [kthMeanBid_eq ν hK hN]
    exact (conditionalMean_mem (kthLaw_nonneg ν hK hN) t.2).2
  have hi : ∀ {A : MultiunitFormat ι K}, A.IsMeasurable →
      ∀ {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}}, Measurable γ → (∀ t, (γ t).1 ≤ t.1) →
      (∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
        0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) →
      ∀ i, Integrable (fun x => (ofFormat A).pay
        (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i) (Measure.pi fun _ => ν) :=
    fun {A} hA {γ} hγ hle hpay i => by
      have h1 : Integrable (fun x : ι → {b : ℝ // 0 ≤ b} => (x i).1)
          (Measure.pi fun _ : ι => ν) :=
        (measurePreserving_eval (fun _ : ι => ν) i).integrable_comp_of_integrable hmean
      refine h1.mono' (measurable_formatPay hA
        (fun _ => measurable_oneUnitBid.comp hγ) i).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
      have h2 := hpay (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i (γ (x i)) rfl
      rw [Real.norm_of_nonneg h2.1]
      exact h2.2.trans (hle _)
  have pV := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).2.2
  have pU := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).2.1
  have pD := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).1
  have eV := (expRevenue_eq (hi vickrey_isMeasurable measurable_id (fun _ => le_rfl) pV)
    (oneUnit_isRegular ν vickrey_isMeasurable measurable_id pV)).2
  have eU := (expRevenue_eq (hi uniformPrice_isMeasurable measurable_id (fun _ => le_rfl) pU)
    (oneUnit_isRegular ν uniformPrice_isMeasurable measurable_id pU)).2
  have eD := (expRevenue_eq (hi discriminatory_isMeasurable hm hle pD)
    (oneUnit_isRegular ν discriminatory_isMeasurable hm pD)).2
  refine ⟨eU.trans (Eq.trans ?_ eV.symm), eD.trans (Eq.trans ?_ eV.symm)⟩
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (claim_14_single_payments ν hK hN hν i t).1)
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (claim_14_single_payments ν hK hN hν i t).2)

/-- The assumptions of `claim_14_single_revenue` on the distribution of the values hold for the
uniform distribution on `[0, 1]`. -/
theorem single_instance : ∃ ν : Measure {b : ℝ // 0 ≤ b}, IsProbabilityMeasure ν ∧
    (∀ z, ν {t | t.1 = z} = 0) ∧ Integrable (fun t : {b : ℝ // 0 ≤ b} => t.1) ν := by
  have hp := unitLaw_prob
  have hm : Measurable fun u => (⟨unitClamp u, (unitClamp_mem u).1⟩ : {b : ℝ // 0 ≤ b}) :=
    measurable_unitClamp.subtype_mk
  have hν : IsProbabilityMeasure (unitLaw.map fun u =>
      (⟨unitClamp u, (unitClamp_mem u).1⟩ : {b : ℝ // 0 ≤ b})) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  refine ⟨_, hν, fun z => ?_, ?_⟩
  · have hs : MeasurableSet {t : {b : ℝ // 0 ≤ b} | t.1 = z} :=
      measurable_subtype_coe (measurableSet_singleton z)
    rw [Measure.map_apply hm hs]
    refine measure_eq_zero_iff_ae_notMem.2 ((unitLaw_ae z).mono fun u hu h => hu.2 ?_)
    exact (unitClamp_of_mem hu.1.1.le hu.1.2.le).symm.trans h
  · refine Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
      ((ae_map_iff hm.aemeasurable (measurableSet_le measurable_subtype_coe.norm
        measurable_const)).2 (Filter.Eventually.of_forall fun u => ?_))
    rw [Real.norm_of_nonneg (unitClamp_mem u).1]
    exact (unitClamp_mem u).2

/-- **p. 206** (Krishna): "with multiunit demands, only the Vickrey auction is generally efficient".
The Vickrey auction is efficient for all values. The equilibrium of the uniform-price auction in
Example 13.1 is inefficient with positive probability, and so the allocation rules differ. -/
theorem claim_14_multiunit_inefficient :
    (∀ x : Fin 2 → valueSet 1 2, ∀ S, IsWinning (fun j => (x j).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S)) ∧
    ¬ ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ S,
      IsWinning (fun j => (zeroSecond (x j)).1) S → IsEfficientAlloc (fun j => (x j).1) (units S) :=
  ⟨fun x _ hS => proposition_13_2 (fun _ => valueBid) x hS, example_13_1_inefficient⟩

end Krishna.MultiunitRevenue
