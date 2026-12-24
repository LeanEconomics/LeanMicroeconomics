/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.WeakEquivalences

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
