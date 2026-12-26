/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.FirstPriceExamples
import KrishnaPrivateValues.RevenueComparison

/-!
# Problem 2.5: resale after a first-price auction

Krishna, *Auction Theory*, pp. 25-26. Two bidders take part in a first-price auction. Then both bids
are announced, and the winner may offer the object to the loser at a price of his choice, which the
loser accepts or rejects.

* `ResalePlan`, `resaleGame`: the game. A plan consists of a bid, an offer (or no offer) for each
  possible losing bid, and a decision for each possible winning bid and offer.
* `resaleOffer`, `resaleOffer_optimal`, `accept_optimal`: the winner infers the loser's value `y`
  from his bid `β(y)` and offers the object at the price `y` if that is above his own value. This is
  optimal after all bids, his own deviations included, and so is accepting exactly the prices that
  do not exceed one's value.
* `problem_2_5`: bidding `β` and continuing in this way is an equilibrium: no plan gains, whatever
  the bid, the offers and the acceptance decisions. `problem_2_5_general` allows for any offers that
  are not below the winner's own value, and `problem_2_5_offers_matter` shows that this restriction
  is needed.
* `problem_2_5_overbid`: overbidding followed by optimal resale yields exactly the equilibrium
  payoff.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

/-! ### The game -/

/-- A complete plan of a bidder: his bid, the price at which he offers the object to the loser after
winning (`none`: no offer) as a function of the losing bid, and whether he accepts an offer after
losing, as a function of the winning bid and the price. -/
structure ResalePlan where
  bid : ℝ
  offer : ℝ → Option ℝ
  accept : ℝ → ℝ → Prop

open Classical in
/-- The price at which the object is resold if `s` is the plan of the winner and `t` that of the
loser; `none` if it is not resold. -/
noncomputable def resalePrice (s t : ResalePlan) : Option ℝ :=
  (s.offer t.bid).filter fun p => t.accept s.bid p

/-- The payoff of a bidder with value `v` who wins with the plan `s` against the plan `t`: he pays
his bid, and gets the resale price or the value of the object. -/
noncomputable def winnerPayoff (s t : ResalePlan) (v : ℝ) : ℝ :=
  (resalePrice s t).getD v - s.bid

/-- The payoff of a bidder with value `v` who loses with the plan `s` against the plan `t`. -/
noncomputable def loserPayoff (s t : ResalePlan) (v : ℝ) : ℝ :=
  (resalePrice t s).elim 0 fun p => v - p

/-- The payoff of bidder `i` with value `v` at the plans `a`. Ties are broken by a fair coin, and
negative bids do not win. -/
noncomputable def resalePayoff (a : Fin 2 → ResalePlan) (i : Fin 2) (v : ℝ) : ℝ :=
  winProb 0 (fun k => (a k).bid) i * winnerPayoff (a i) (a i.rev) v +
    winProb 0 (fun k => (a k).bid) i.rev * loserPayoff (a i) (a i.rev) v

/-- The two-bidder first-price auction with resale of **Problem 2.5** (Krishna, pp. 25-26). -/
noncomputable def resaleGame (D : ValueDist) :
    IncompleteGame (fun _ : Fin 2 => ResalePlan) (fun _ : Fin 2 => ℝ) where
  signals := iidSignals (Fin 2) D
  payoff i a x := resalePayoff a i (x i)

/-! ### The resale stage -/

/-- The value of a bidder who bids `b`, as inferred from the strategy `β`: the `y` with `β(y) = b`.
After a bid that nobody would make it is some value in the support. -/
noncomputable def inferredValue (D : ValueDist) (b : ℝ) : ℝ :=
  Function.invFunOn (firstPriceBid D 2) (closedSupport D.ω) b

theorem inferredValue_bid (D : ValueDist) {y : ℝ} (hy : y ∈ closedSupport D.ω) :
    inferredValue D (firstPriceBid D 2 y) = y :=
  (firstPriceBid_strictMonoOn D le_rfl).injOn.leftInvOn_invFunOn hy

open Classical in
/-- The offer of a winner with value `v` after the losing bid `b`: he asks for the value of the
loser if that is above his own value, and keeps the object otherwise. -/
noncomputable def resaleOffer (D : ValueDist) (v b : ℝ) : Option ℝ :=
  if v < inferredValue D b then some (inferredValue D b) else none

open Classical in
/-- The value to a winner with value `v` of the offer `q`, if the loser has value `y` and accepts
the prices that do not exceed his value. -/
noncomputable def offerValue (v y : ℝ) (q : Option ℝ) : ℝ := (q.filter fun p => p ≤ y).getD v

/-- No offer yields the winner more than `max{v, y}`, and the offer `y`, made if `y > v`, yields
exactly this. So `resaleOffer` is optimal given the inferred value, after every pair of bids. -/
theorem resaleOffer_optimal (D : ValueDist) (v b : ℝ) :
    offerValue v (inferredValue D b) (resaleOffer D v b) = max v (inferredValue D b) ∧
      ∀ q, offerValue v (inferredValue D b) q ≤
        offerValue v (inferredValue D b) (resaleOffer D v b) := by
  have h1 : offerValue v (inferredValue D b) (resaleOffer D v b) =
      max v (inferredValue D b) := by
    unfold offerValue resaleOffer
    split_ifs with h
    · simp [Option.filter, max_eq_right h.le]
    · simp [max_eq_left (not_lt.1 h)]
  refine ⟨h1, fun q => ?_⟩
  rw [h1]
  unfold offerValue
  rcases q with _ | p
  · simp
  · by_cases h : p ≤ inferredValue D b
    · simp [Option.filter, h]
    · simp [Option.filter, h]

/-- Accepting the price `p` yields a loser with value `v` the payoff `v - p`, rejecting it `0`. So
it is optimal to accept exactly the prices `p ≤ v`. -/
theorem accept_optimal (v p : ℝ) : (p ≤ v → 0 ≤ v - p) ∧ (¬ p ≤ v → v - p ≤ 0) :=
  ⟨fun h => by linarith, fun h => by linarith [not_le.1 h]⟩

/-- The strategy: bid `β(v)`, make the offers `o v`, accept the prices that do not exceed `v`. -/
noncomputable def resaleStrategy (D : ValueDist) (o : ℝ → ℝ → Option ℝ) (v : ℝ) : ResalePlan where
  bid := firstPriceBid D 2 v
  offer := o v
  accept _ p := p ≤ v

/-! ### Payoffs against the strategy -/

/-- Winning against a rival with value `y` yields at most `max{v, y} - b`. -/
theorem winnerPayoff_le (D : ValueDist) (o : ℝ → ℝ → Option ℝ) (s : ResalePlan) (v y : ℝ) :
    winnerPayoff s (resaleStrategy D o y) v ≤ max v y - s.bid := by
  unfold winnerPayoff resalePrice resaleStrategy
  refine sub_le_sub_right ?_ _
  rcases s.offer (firstPriceBid D 2 y) with _ | p
  · simp
  · by_cases h : p ≤ y
    · simp [Option.filter, h]
    · simp [Option.filter, h]

/-- Losing against a rival with value `y`, who never offers the object below his own value, yields
at most `(v - y)⁺`. -/
theorem loserPayoff_le (D : ValueDist) {o : ℝ → ℝ → Option ℝ} (ho : ∀ v b p, o v b = some p → v ≤ p)
    (s : ResalePlan) (v y : ℝ) : loserPayoff s (resaleStrategy D o y) v ≤ max (v - y) 0 := by
  classical
  change ((o y s.bid).filter fun p => s.accept (firstPriceBid D 2 y) p).elim 0 (fun p => v - p) ≤ _
  rcases h : o y s.bid with _ | p
  · simp
  · have h1 := ho _ _ _ h
    by_cases h2 : s.accept (firstPriceBid D 2 y) p
    · simp only [Option.filter, h2, decide_true, ↓reduceIte, Option.elim]
      exact (by linarith : v - p ≤ v - y).trans (le_max_left _ _)
    · simp [Option.filter, h2]

/-- Facts about the two bidders. -/
theorem fin_two_rev (i : Fin 2) : i.rev ≠ i ∧ ∀ k, k ≠ i → k = i.rev := by
  revert i; decide

/-- Who wins, for two bidders. -/
theorem winProb_two (b : Fin 2 → ℝ) (i : Fin 2) :
    (0 ≤ b i → b i.rev < b i → winProb 0 b i = 1 ∧ winProb 0 b i.rev = 0) ∧
      (0 ≤ b i.rev → b i < b i.rev → winProb 0 b i = 0 ∧ winProb 0 b i.rev = 1) := by
  obtain ⟨-, h2⟩ := fin_two_rev i
  refine ⟨fun h h' => ⟨winProb_of_forall_lt h fun k hk => by rwa [h2 k hk], winProb_of_lt h'⟩,
    fun h h' => ⟨winProb_of_lt h', winProb_of_forall_lt h fun k hk => ?_⟩⟩
  have : k = i := by
    by_contra h3
    exact hk (h2 k h3)
  rwa [this]

/-- The payoff of the plan `s` of a bidder with value `v` against the strategy. -/
theorem resalePayoff_update {D : ValueDist} (o : ℝ → ℝ → Option ℝ) (x : Fin 2 → ℝ) (i : Fin 2)
    (s : ResalePlan) (v : ℝ) :
    resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
      winProb 0 (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i *
          winnerPayoff s (resaleStrategy D o (x i.rev)) v +
        winProb 0 (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i.rev *
          loserPayoff s (resaleStrategy D o (x i.rev)) v := by
  have h1 := (fin_two_rev i).1
  have h2 : (fun k => (Function.update (playAt (fun _ => resaleStrategy D o) x) i s k).bid) =
      Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [Function.update_of_ne h, playAt, resaleStrategy]
  unfold resalePayoff
  rw [h2, Function.update_self, Function.update_of_ne h1]
  rfl

/-- The payoffs against a rival with value `y`: if the bid is above `β(y)`, and if it is below. -/
theorem resalePayoff_cases {D : ValueDist} {o : ℝ → ℝ → Option ℝ} (x : Fin 2 → ℝ) (i : Fin 2)
    (s : ResalePlan) (v : ℝ) :
    (firstPriceBid D 2 (x i.rev) < s.bid →
        resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
          winnerPayoff s (resaleStrategy D o (x i.rev)) v) ∧
      (s.bid < firstPriceBid D 2 (x i.rev) →
        resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
          loserPayoff s (resaleStrategy D o (x i.rev)) v) := by
  have h1 := (fin_two_rev i).1
  have h0 := firstPriceBid_nonneg D (N := 2) le_rfl (x i.rev)
  obtain ⟨h3, h4⟩ := winProb_two (Function.update (fun k => firstPriceBid D 2 (x k)) i s.bid) i
  rw [Function.update_self, Function.update_of_ne h1] at h3 h4
  rw [resalePayoff_update]
  constructor
  · intro h
    obtain ⟨h5, h6⟩ := h3 (h0.trans h.le) h
    rw [h5, h6]; ring
  · intro h
    obtain ⟨h5, h6⟩ := h4 h0 h
    rw [h5, h6]; ring

/-! ### Expectations over the value of the rival -/

/-- The interim payoff in terms of the value `y` of the rival. Plans whose payoffs are not
integrable have the interim payoff `0` by convention. -/
theorem resale_interim {D : ValueDist} {o : ℝ → ℝ → Option ℝ} (i : Fin 2) (v : ℝ)
    (s : ResalePlan) {g : ℝ → ℝ} (hg : Integrable g D.law) :
    ((∀ x : Fin 2 → ℝ, x i.rev ∈ openSupport D.ω →
        firstPriceBid D 2 (x i.rev) ≠ s.bid →
          resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v ≤
            g (x i.rev)) →
        (resaleGame D).interim (fun _ => resaleStrategy D o) i v s ≤ max (∫ y, g y ∂D.law) 0) ∧
      ((∀ x : Fin 2 → ℝ, x i.rev ∈ openSupport D.ω → firstPriceBid D 2 (x i.rev) ≠ s.bid →
          resalePayoff (Function.update (playAt (fun _ => resaleStrategy D o) x) i s) i v =
            g (x i.rev)) →
        (resaleGame D).interim (fun _ => resaleStrategy D o) i v s = ∫ y, g y ∂D.law) := by
  have := D.isProbabilityMeasure_law
  have hmp : MeasurePreserving (fun x : Fin 2 → ℝ => x i.rev) ((resaleGame D).post i v) D.law :=
    Format.measurePreserving_indepPost_ne (μ := fun _ : Fin 2 => D.law) (fin_two_rev i).1 v
  have hown : ∀ᵐ x ∂((resaleGame D).post i v), x i = v := ((resaleGame D).post_spec i).own v
  have hg' : Integrable (fun x : Fin 2 → ℝ => g (x i.rev)) ((resaleGame D).post i v) :=
    hmp.integrable_comp_of_integrable hg
  have hint : ∫ x, g (x i.rev) ∂((resaleGame D).post i v) = ∫ y, g y ∂D.law := by
    have h1 := integral_map (μ := (resaleGame D).post i v) (f := g) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    rw [← h1, hmp.map_eq]
  have hgood : ∀ᵐ x ∂((resaleGame D).post i v), x i.rev ∈ openSupport D.ω ∧
      firstPriceBid D 2 (x i.rev) ≠ s.bid := by
    have h1 : ∀ᵐ y ∂D.law, y ∈ openSupport D.ω ∧ firstPriceBid D 2 y ≠ s.bid := by
      refine D.ae_mem_openSupport.and (ae_iff.2 ?_)
      simpa using law_eq_zero_of_strictMonoOn (firstPriceBid_strictMonoOn D le_rfl) s.bid
    exact hmp.quasiMeasurePreserving.ae h1
  constructor
  · intro h
    rw [← hint]
    unfold IncompleteGame.interim
    by_cases hi : Integrable ((resaleGame D).devPayoff (fun _ => resaleStrategy D o) i s)
        ((resaleGame D).post i v)
    · refine (integral_mono_ae hi hg' ?_).trans (le_max_left _ _)
      filter_upwards [hown, hgood] with x h1 h2
      change resalePayoff _ i (x i) ≤ _
      rw [h1]
      exact h x h2.1 h2.2
    · rw [integral_undef hi]
      exact le_max_right _ _
  · intro h
    rw [← hint]
    refine integral_congr_ae ?_
    filter_upwards [hown, hgood] with x h1 h2
    change resalePayoff _ i (x i) = _
    rw [h1]
    exact h x h2.1 h2.2

/-- `F(z) β(z) = E[Y; Y < z]`: a bidder who bids `β(z)` and resells to every loser at the loser's
value breaks even. -/
theorem bid_breakeven (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) :
    D.F z * firstPriceBid D 2 z = ∫ t in Set.Iio z, t ∂D.law ∧
      IntegrableOn (fun t => t) (Set.Iio z) D.law ∧
      ∫ y, (Set.Iio z).indicator (fun y => y - firstPriceBid D 2 z) y ∂D.law = 0 := by
  have := D.isProbabilityMeasure_law
  have hi : IntegrableOn (fun t => t) (Set.Iio z) D.law := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable z ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae D.ae_mem_openSupport]
      with t ht ht'
    rw [Real.norm_eq_abs, abs_of_pos ht'.1]
    exact le_of_lt ht
  have h1 : D.F z * firstPriceBid D 2 z = ∫ t in Set.Iio z, t ∂D.law := by
    rcases hz.eq_or_lt with h | h
    · subst h
      rw [D.F_zero, zero_mul]
      refine (setIntegral_measure_zero _ ?_).symm
      have h2 := D.law_real_Iio 0
      rw [D.F_zero] at h2
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2
    · have h2 := condMean_mul_eq_setIntegral (highestDist D 1 le_rfl) h
      rw [highestDist_one_law, highestDist_F, pow_one] at h2
      rw [← h2, firstPriceBid_eq_condMean D (N := 2) le_rfl]
  refine ⟨h1, hi, ?_⟩
  rw [integral_indicator measurableSet_Iio, integral_sub hi (integrable_const _).integrableOn,
    setIntegral_const, D.law_real_Iio, smul_eq_mul, h1, sub_self]

/-- A bid above all equilibrium bids is at least the mean of the values. -/
theorem mean_le_of_forall_lt {D : ValueDist} {b : ℝ}
    (h : ∀ y ∈ openSupport D.ω, firstPriceBid D 2 y < b) :
    Integrable (fun y => y) D.law ∧ ∫ y, y ∂D.law ≤ b := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨u, hu, hulim⟩ := exists_seq_upperEnd D.ω_pos hc.2
  have hac : D.law ≪ volume.restrict (openSupport D.ω) := by
    have h1 : D.law.restrict (openSupport D.ω) = D.law :=
      Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport
    rw [← h1]
    exact (withDensity_absolutelyContinuous _ _).restrict _
  have hcov : AECover D.law atTop fun n => Set.Ioc (0 : ℝ) (u n) :=
    (aecover_openSupport tendsto_const_nhds hulim).mono_ac hac
  have huS : ∀ n, u n ∈ openSupport D.ω := fun n => ⟨hc.1.trans (hu n).1, (hu n).2⟩
  have hi : ∀ n, IntegrableOn (fun t => t) (Set.Ioc 0 (u n)) D.law := fun n =>
    ((bid_breakeven D (huS n).1.le).2.1.congr_set_ae Iio_ae_eq_Iic.symm).mono_set
      Set.Ioc_subset_Iic_self
  have hbd : ∀ n, ∫ t in Set.Ioc 0 (u n), t ∂D.law ≤ b := by
    intro n
    obtain ⟨h1, h2, -⟩ := bid_breakeven D (huS n).1.le
    have h3 : ∫ t in Set.Ioc 0 (u n), t ∂D.law = ∫ t in Set.Iio (u n), t ∂D.law := by
      refine setIntegral_congr_set ?_
      filter_upwards [D.ae_mem_openSupport, (Iio_ae_eq_Iic (μ := D.law) (a := u n)).mem_iff]
        with t ht ht'
      exact propext ⟨fun h => ht'.2 h.2, fun h => ⟨ht.1, le_of_lt h⟩⟩
    rw [h3, ← h1]
    exact (mul_le_of_le_one_left (firstPriceBid_nonneg D le_rfl _) (D.F_le_one _)).trans
      (h _ (huS n)).le
  have hI := hcov.integrable_of_integral_bounded_of_nonneg_ae b hi
    (D.ae_mem_openSupport.mono fun t ht => ht.1.le) (Eventually.of_forall hbd)
  exact ⟨hI, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hI) hbd⟩

/-! ### Equilibrium -/

theorem integrable_posPart (D : ValueDist) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun y => max (v - y) 0) D.law ∧ 0 ≤ ∫ y, max (v - y) 0 ∂D.law ∧
      ∫ y, max (v - y) 0 ∂D.law = D.F v * (v - firstPriceBid D 2 v) := by
  have := D.isProbabilityMeasure_law
  have hi : Integrable (fun y => max (v - y) 0) D.law := by
    refine Integrable.of_bound (by fun_prop) v (D.ae_mem_openSupport.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hy.1]) hv
  refine ⟨hi, integral_nonneg fun y => le_max_right _ _, ?_⟩
  obtain ⟨h1, h2, -⟩ := bid_breakeven D hv
  have h3 : (fun y => max (v - y) 0) = (Set.Iio v).indicator fun y => v - y := by
    funext y
    by_cases hy : y < v
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hy), max_eq_left (by linarith)]
    · rw [Set.indicator_of_notMem (by simpa using hy), max_eq_right (by linarith [not_lt.1 hy])]
  rw [h3, integral_indicator measurableSet_Iio,
    integral_sub (integrable_const _).integrableOn h2, setIntegral_const, D.law_real_Iio,
    smul_eq_mul, ← h1]
  ring

/-- If no offer is accepted on the path of play, the interim payoff is that of the first-price
auction without resale, `F(v) (v - β(v)) = ∫₀ᵛ F`. -/
theorem resale_payoff_eq {D : ValueDist} {o : ℝ → ℝ → Option ℝ}
    (hno : ∀ v y p, y ∈ openSupport D.ω → v ∈ closedSupport D.ω → y < v →
      o v (firstPriceBid D 2 y) = some p → y < p)
    (hno' : ∀ v y p, y ∈ openSupport D.ω → v ∈ closedSupport D.ω → v < y →
      o y (firstPriceBid D 2 v) = some p → v < p)
    (i : Fin 2) {v : ℝ} (hv : v ∈ closedSupport D.ω) :
    (resaleGame D).interim (fun _ => resaleStrategy D o) i v (resaleStrategy D o v) =
        D.F v * (v - firstPriceBid D 2 v) ∧
      D.F v * (v - firstPriceBid D 2 v) = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  constructor
  · have hi : Integrable ((Set.Iio v).indicator fun _ => v - firstPriceBid D 2 v) D.law :=
      (integrable_const _).indicator measurableSet_Iio
    rw [(resale_interim i v _ hi).2 fun x hx hne => ?_, integral_indicator measurableSet_Iio,
      setIntegral_const, D.law_real_Iio, smul_eq_mul]
    set y := x i.rev
    have hyS := openSupport_subset_closedSupport _ hx
    obtain ⟨h1, h2⟩ := resalePayoff_cases (o := o) x i (resaleStrategy D o v) v
    classical
    rcases lt_trichotomy y v with h | h | h
    · rw [h1 (hβ hyS hv h), Set.indicator_of_mem (Set.mem_Iio.2 h)]
      change ((o v (firstPriceBid D 2 y)).filter fun p => p ≤ y).getD v - _ = _
      rcases ho : o v (firstPriceBid D 2 y) with _ | p
      · rfl
      · have h3 := hno v y p hx hv h ho
        simp [Option.filter, not_le.2 h3, resaleStrategy]
    · exact absurd (by rw [h]; rfl) hne
    · rw [h2 (hβ hv hyS h), Set.indicator_of_notMem (by simpa using h.le)]
      change ((o y (firstPriceBid D 2 v)).filter fun p => p ≤ v).elim 0 (fun p => v - p) = _
      rcases ho : o y (firstPriceBid D 2 v) with _ | p
      · rfl
      · have h3 := hno' v y p hx hv h ho
        simp [Option.filter, not_le.2 h3]
  · have h := firstPriceBid_F_mul D (N := 2) le_rfl hv.1
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h
    rw [mul_sub, h]
    ring

/-- **Problem 2.5** (Krishna, pp. 25-26) for general offers. Let the bidders bid `β`, accept exactly
the prices that do not exceed their values, and make any offers that are not below their own
values. This is an equilibrium of the auction with resale: whatever a bidder with value `v` bids,
offers and accepts, his payoff is at most `∫₀ᵛ F`, his payoff in the auction without resale. -/
theorem problem_2_5_general (D : ValueDist) {o : ℝ → ℝ → Option ℝ}
    (ho : ∀ v b p, o v b = some p → v ≤ p) :
    (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω) (fun _ => resaleStrategy D o) ∧
      ∀ i, ∀ v ∈ closedSupport D.ω, (resaleGame D).interim (fun _ => resaleStrategy D o) i v
        (resaleStrategy D o v) = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have heq := fun i v hv => resale_payoff_eq (D := D) (o := o)
    (fun v y p _ _ h h' => h.trans_le (ho _ _ _ h'))
    (fun v y p _ _ h h' => h.trans_le (ho _ _ _ h')) i (v := v) hv
  refine ⟨fun i v hv s => ?_, fun i v hv => (heq i v hv).1.trans (heq i v hv).2⟩
  obtain ⟨i0, h0, hE⟩ := integrable_posPart D hv.1
  rw [(heq i v hv).1, ← hE]
  have hmax : ∀ y, max v y - s.bid = max (v - y) 0 + (y - s.bid) := fun y => by
    rcases le_total v y with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  rcases lt_or_ge s.bid 0 with hneg | hpos
  · -- staying out: the bidder can at most buy the object from the winner
    refine ((resale_interim i v s i0).1 fun x hx _ => ?_).trans (max_le le_rfl h0)
    rw [(resalePayoff_cases x i s v).2 (hneg.trans_le (firstPriceBid_nonneg D le_rfl _))]
    exact loserPayoff_le D ho s v _
  rcases firstPriceBid_cover D (N := 2) le_rfl hpos with ⟨z, hz, hzb⟩ | hhigh
  · -- the bid of value `z`
    obtain ⟨-, h2, h3⟩ := bid_breakeven D hz.1
    have i1 : Integrable ((Set.Iio z).indicator fun y => y - firstPriceBid D 2 z) D.law :=
      (integrable_indicator_iff measurableSet_Iio).2 (h2.sub (integrable_const _).integrableOn)
    have hsum : ∫ y, (max (v - y) 0 + (Set.Iio z).indicator
        (fun y => y - firstPriceBid D 2 z) y) ∂D.law = ∫ y, max (v - y) 0 ∂D.law := by
      rw [integral_add i0 i1, h3, add_zero]
    rw [← hsum] at h0 ⊢
    refine ((resale_interim i v s (i0.add i1)).1 fun x hx hne => ?_).trans (max_le le_rfl h0)
    have hyS := openSupport_subset_closedSupport _ hx
    rw [Pi.add_apply]
    rcases lt_trichotomy (x i.rev) z with h | h | h
    · rw [(resalePayoff_cases x i s v).1 (by rw [← hzb]; exact hβ hyS hz h),
        Set.indicator_of_mem (Set.mem_Iio.2 h), hzb, ← hmax]
      exact winnerPayoff_le D o s v _
    · exact absurd (by rw [h, hzb]) hne
    · rw [(resalePayoff_cases x i s v).2 (by rw [← hzb]; exact hβ hz hyS h),
        Set.indicator_of_notMem (by simpa using h.le), add_zero]
      exact loserPayoff_le D ho s v _
  · -- a bid above all equilibrium bids
    obtain ⟨h1, h2⟩ := mean_le_of_forall_lt hhigh
    have i1 : Integrable (fun y => y - s.bid) D.law := h1.sub (integrable_const _)
    have hle : ∫ y, (max (v - y) 0 + (y - s.bid)) ∂D.law ≤ ∫ y, max (v - y) 0 ∂D.law := by
      rw [integral_add i0 i1, integral_sub h1 (integrable_const _), integral_const, probReal_univ,
        one_smul]
      linarith
    refine ((resale_interim i v s (i0.add i1)).1 fun x hx _ => ?_).trans (max_le hle h0)
    rw [(resalePayoff_cases x i s v).1 (hhigh _ hx), Pi.add_apply, ← hmax]
    exact winnerPayoff_le D o s v _

/-- **Problem 2.5** (Krishna, pp. 25-26): `β` remains an equilibrium if resale is allowed. After the
auction the winner infers the value of the loser from his bid, and offers him the object at this
price if it is above his own value; the loser accepts the prices that do not exceed his value. These
choices are optimal after all bids (`resaleOffer_optimal`, `accept_optimal`). -/
theorem problem_2_5 (D : ValueDist) :
    (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω)
        (fun _ => resaleStrategy D (resaleOffer D)) ∧
      ∀ i, ∀ v ∈ closedSupport D.ω, (resaleGame D).interim
        (fun _ => resaleStrategy D (resaleOffer D)) i v (resaleStrategy D (resaleOffer D) v) =
          ∫ y in (0 : ℝ)..v, D.F y := by
  refine problem_2_5_general D fun v b p h => ?_
  unfold resaleOffer at h
  split_ifs at h with h1
  rw [← Option.some.inj h]
  exact h1.le

/-- **Problem 2.5** (Krishna, p. 26), "in particular": if a bidder with value `v` bids `β(z)` with
`z ≥ v` and then resells the object optimally, his payoff is exactly his equilibrium payoff. What he
gains from the resale to losers with values between `v` and `z` just makes up for the higher bid. -/
theorem problem_2_5_overbid (D : ValueDist) (i : Fin 2) {v z : ℝ} (hv : v ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) (hvz : v ≤ z) :
    (resaleGame D).interim (fun _ => resaleStrategy D (resaleOffer D)) i v
        ⟨firstPriceBid D 2 z, resaleOffer D v, fun _ p => p ≤ v⟩ = ∫ y in (0 : ℝ)..v, D.F y := by
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  obtain ⟨i0, -, hE⟩ := integrable_posPart D hv.1
  obtain ⟨-, h2, h3⟩ := bid_breakeven D hz.1
  have i1 : Integrable ((Set.Iio z).indicator fun y => y - firstPriceBid D 2 z) D.law :=
    (integrable_indicator_iff measurableSet_Iio).2 (h2.sub (integrable_const _).integrableOn)
  have hsum : ∫ y, (max (v - y) 0 + (Set.Iio z).indicator
      (fun y => y - firstPriceBid D 2 z) y) ∂D.law = ∫ y in (0 : ℝ)..v, D.F y := by
    have h := firstPriceBid_F_mul D (N := 2) le_rfl hv.1
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h
    rw [integral_add i0 i1, h3, add_zero, hE, mul_sub, h]
    ring
  rw [← hsum]
  refine (resale_interim i v _ (i0.add i1)).2 fun x hx hne => ?_
  have hyS := openSupport_subset_closedSupport _ hx
  classical
  rw [Pi.add_apply]
  rcases lt_trichotomy (x i.rev) z with h | h | h
  · rw [(resalePayoff_cases x i _ v).1 (hβ hyS hz h), Set.indicator_of_mem (Set.mem_Iio.2 h)]
    change ((resaleOffer D v (firstPriceBid D 2 (x i.rev))).filter fun p => p ≤ x i.rev).getD v -
      firstPriceBid D 2 z = _
    rw [resaleOffer, inferredValue_bid D hyS]
    split_ifs with h4
    · simp [Option.filter, h4.le]
    · simp [not_lt.1 h4]
  · exact absurd (by rw [h]) hne
  · rw [(resalePayoff_cases x i _ v).2 (hβ hz hyS h),
      Set.indicator_of_notMem (by simpa using h.le), max_eq_right (by linarith)]
    change ((resaleOffer D (x i.rev) (firstPriceBid D 2 z)).filter fun p => p ≤ v).elim 0
      (fun p => v - p) = _
    rw [resaleOffer, inferredValue_bid D hz, ite_eq_right (not_lt.2 h.le)]
    simp

/-- The offers matter. Suppose that a winner with value `v` who infers a value `y < v` offers the
object at the price `(y + v)/2`, below his own value, in the expectation that this is rejected. This
is also optimal given the inferred value, but then `β` is not an equilibrium: with uniform values a
bidder with value `1/2` gains by bidding `0` and buying the object from the winner. -/
theorem problem_2_5_offers_matter : ∃ (D : ValueDist) (o : ℝ → ℝ → Option ℝ),
    (∀ v b q, offerValue v (inferredValue D b) q ≤ offerValue v (inferredValue D b) (o v b)) ∧
      ¬ (resaleGame D).IsBNEOn (fun _ => closedSupport D.ω) (fun _ => resaleStrategy D o) := by
  classical
  set D := uniformDist 1 one_pos with hD
  have := D.isProbabilityMeasure_law
  have hβ := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have hS : openSupport D.ω = Set.Ioo 0 1 := openSupport_coe 1
  have hS' : closedSupport D.ω = Set.Icc 0 1 := closedSupport_coe 1
  set o : ℝ → ℝ → Option ℝ := fun v b => if v < inferredValue D b then some (inferredValue D b)
    else if inferredValue D b < v then some ((inferredValue D b + v) / 2) else none with ho
  refine ⟨D, o, fun v b q => ?_, fun h => ?_⟩
  · refine ((resaleOffer_optimal D v b).2 q).trans_eq ?_
    rw [(resaleOffer_optimal D v b).1]
    simp only [ho, offerValue]
    split_ifs with h1 h2
    · simp [Option.filter, h1.le]
    · have h3 : ¬ (inferredValue D b + v) / 2 ≤ inferredValue D b := by linarith
      simp only [Option.filter, h3, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      exact max_eq_left h2.le
    · simp [not_lt.1 h1]
  · have hv : (1 / 2 : ℝ) ∈ closedSupport D.ω := by rw [hS']; constructor <;> norm_num
    have h0 : (0 : ℝ) ∈ closedSupport D.ω := by rw [hS']; constructor <;> norm_num
    have heq := (resale_payoff_eq (D := D) (o := o) (fun v y p hy hv' hyv h1 => ?_)
      (fun v y p hy hv' hyv h1 => ?_) 0 hv).1
    · have h1 := h 0 (1 / 2) hv ⟨firstPriceBid D 2 0, fun _ => none, fun _ p => p ≤ 1 / 2⟩
      have hi : Integrable (fun y : ℝ => 1 / 2 - y / 2) D.law :=
        (integrable_const _).sub
          ((integrable_id_of_finite _ (EReal.coe_lt_top 1)).div_const 2)
      rw [heq, (resale_interim 0 (1 / 2) _ hi).2 fun x hx hne => ?_] at h1
      · have h2 : ∫ y, (1 / 2 - y / 2) ∂D.law = 1 / 4 := by
          have h3 : ∫ y, y ∂D.law = 1 / 2 := uniformDist_mean one_pos
          have h4 : ∫ y, y / 2 ∂D.law = 1 / 4 := by rw [integral_div, h3]; norm_num
          rw [integral_sub (integrable_const _)
            ((integrable_id_of_finite _ (EReal.coe_lt_top 1)).div_const 2), h4, integral_const]
          norm_num
        have h4 : firstPriceBid D 2 (1 / 2) = 1 / 2 / 2 := example_2_1_two (by norm_num)
        have h5 : D.F (1 / 2) = 1 / 2 := (example_2_1_F (by norm_num) 2).1
        rw [h2, h4, h5] at h1
        norm_num at h1
      · have hyS := openSupport_subset_closedSupport _ hx
        rw [(resalePayoff_cases x 0 _ _).2 (hβ h0 hyS hx.1)]
        have hx' := hx
        rw [hS] at hx'
        change ((o (x (Fin.rev 0)) (firstPriceBid D 2 0)).filter fun p => p ≤ 1 / 2).elim 0
          (fun p => 1 / 2 - p) = _
        have h6 : ¬ x (Fin.rev 0) < 0 := not_lt.2 hx.1.le
        have h7 : (0 + x (Fin.rev 0)) / 2 ≤ 1 / 2 := by linarith [hx'.2]
        simp only [ho, inferredValue_bid D h0, h6, hx.1, ↓reduceIte, Option.filter, h7,
          decide_true, Option.elim]
        ring
    · simp only [ho, inferredValue_bid D (openSupport_subset_closedSupport _ hy), hyv,
        not_lt.2 hyv.le, ↓reduceIte, Option.some.injEq] at h1
      linarith
    · simp only [ho, inferredValue_bid D hv', hyv, not_lt.2 hyv.le, ↓reduceIte,
        Option.some.injEq] at h1
      linarith

end Krishna.PrivateValues
