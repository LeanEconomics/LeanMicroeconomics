/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoUnitPayoff

/-!
# Symmetric equilibria of the uniform-price auction with two bidders

Tools for the examples in Krishna, *Auction Theory*, §13.4 and Problems 13.1 and 13.3.

* `unitValue`: the expected contribution of one unit to the payoff in terms of the distributions of
  the bids to be defeated.
* `twoBidder_isBNEOn`: in a symmetric model with two bidders and independent signals, a strategy is
  an equilibrium of the uniform-price auction if the bid for every unit maximizes the contribution
  of this unit. All bid vectors are allowed as deviations.
* `valueLawOn`: a distribution of value vectors as a measure on the set `X`; `uniformValues K`: the
  order statistics of `K` uniform draws; `uniformValues_cdf`: their distribution functions.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The contribution of one unit -/

/-- The expected contribution of unit `m` (numbered from `0`) to the payoff if its value is `x`, the
bid for it is `b`, and `c`, `c'` are the bids to be defeated for this unit and for the one before
it. At a tie the unit is counted as won if this is a gain. -/
noncomputable def unitValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c c' : Ω → ℝ) (m : ℕ)
    (x b : ℝ) : ℝ :=
  P.real {w | c w < b} * (x - b) + P.real {w | c w = b} * max (x - b) 0 +
    (m + 1) * (∫ z in (0 : ℝ)..b, P.real {w | c w ≤ z}) -
      m * ∫ z in (0 : ℝ)..b, P.real {w | c' w ≤ z}

theorem unitValue_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h0 : ∀ w, 0 ≤ c w)
    (h0' : ∀ w, 0 ≤ c' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => unitSurplus m x b (c w) (c' w)) P ∧
      Integrable (fun w => unitTie x b (c w)) P ∧
        ∫ w, unitSurplus m x b (c w) (c' w) ∂P + ∫ w, unitTie x b (c w) ∂P =
          unitValue P c c' m x b := by
  have h1 := integral_unitSurplus (P := P) hc hc' (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall h0') m x hb
  have hm : MeasurableSet {w | c w = b} := hc (measurableSet_singleton b)
  have h2 : (fun w => unitTie x b (c w)) = {w | c w = b}.indicator fun _ => max (x - b) 0 := by
    funext w
    by_cases h : c w = b
    · rw [Set.indicator_of_mem (show w ∈ {w | c w = b} from h), unitTie, ite_eq_left h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | c w = b} from h), unitTie, ite_eq_right h]
  refine ⟨h1.1, ?_, ?_⟩
  · rw [h2]
    exact (integrable_const _).indicator hm
  · rw [h1.2, h2, integral_indicator_const _ hm, smul_eq_mul, unitValue]
    ring

/-! ### Two bidders -/

variable {K : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The bid of the rival to be defeated for the unit before unit `l`, or `0` for the first unit. -/
noncomputable def prevRival (β : X → BidVec K) (l : Fin K) (y : X) : ℝ :=
  if (l : ℕ) = 0 then 0 else (β y).1 (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem prevRival_nonneg (β : X → BidVec K) (l : Fin K) (y : X) : 0 ≤ prevRival β l y := by
  unfold prevRival
  split_ifs
  · exact le_rfl
  · exact (β y).2.2 _

omit [MeasurableSingletonClass X] in
theorem measurable_prevRival {β : X → BidVec K} (hβ : Measurable β) (l : Fin K) :
    Measurable (prevRival β l) := by
  unfold prevRival
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)

/-- With two bidders the bids to be defeated by one of them are the bids of the other one. -/
theorem two_competing (i : Fin 2) (a : BidVec K) (b : BidVec K) (l : Fin K) :
    competing (bidsWith (fun _ => b) i a) i l = b.1 l := by
  have h1 : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  rw [competing_of_two (bidsWith_antitone _ _ _) (h1 i).1 (h1 i).2, bidsWith_of_ne _ (h1 i).1]

/-- With two bidders and signals that are independent draws from `μ`, the interim payoff in a
standard auction is an integral over the signal of the rival. -/
theorem twoBidder_interim {A : MultiunitFormat (Fin 2) K} (hA : A.IsMeasurable) (μ : Measure X)
    [IsProbabilityMeasure μ] {val β : X → BidVec K} (hval : Measurable val) (hβ : Measurable β)
    (i : Fin 2) (t : X) (a : BidVec K) :
    (A.privateGame (SignalStructure.indep fun _ : Fin 2 => μ) fun _ => val).interim
        (fun _ => β) i t a =
      ∫ y, A.payoff (bidsWith (fun _ => β y) i a) i (totalValue (val t).1) ∂μ := by
  have hu : ∀ i j : Fin 2, j ≠ i → j = i + 1 := by decide
  have h1 : ∀ x : Fin 2 → X, bidsWith (playAt (fun _ => β) x) i a =
      bidsWith (fun _ => β (x (i + 1))) i a := fun x => funext fun j => by
    by_cases hj : j = i
    · subst hj; rw [bidsWith_self, bidsWith_self]
    · rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj, hu i j hj]; rfl
  have h2 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
  have h3 : Measurable fun y => A.payoff (bidsWith (fun _ => β y) i a) i
      (totalValue (val t).1) := by
    refine hA.payoff i (measurable_pi_iff.2 fun j => ?_) fun n => measurable_const
    by_cases hj : j = i
    · subst hj
      simp only [bidsWith_self]
      exact measurable_const
    · simp only [bidsWith_of_ne _ hj]
      exact measurable_subtype_coe.comp hβ
  rw [interim_eq_integral hA (fun _ => μ) (fun _ => hval) fun _ => hβ]
  simp only [h1]
  have h4 := integral_map h2.measurable.aemeasurable (f := fun y => A.payoff
    (bidsWith (fun _ => β y) i a) i (totalValue (val t).1))
    (by rw [h2.map_eq]; exact h3.aestronglyMeasurable)
  rw [h2.map_eq] at h4
  exact h4.symm

/-- **A sufficient condition for equilibrium** in the uniform-price auction with two bidders whose
signals are independent draws from `μ`. Suppose the strategy `β` has bounded bids and the types
in `T` do not bid more than their marginal values. If for every type in `T` and every unit `l` the
bid for unit `l` maximizes the expected contribution of this unit, even if ties are broken in favour
of the deviating bidder, then no type in `T` can gain by another bid vector. -/
theorem twoBidder_isBNEOn (μ : Measure X) [IsProbabilityMeasure μ] {val β : X → BidVec K}
    (hval : Measurable val) (hβ : Measurable β) {C : ℝ} (hC : ∀ t l, (β t).1 l ≤ C)
    (T : Set X) (hle : ∀ t ∈ T, ∀ l, (β t).1 l ≤ (val t).1 l)
    (hopt : ∀ t ∈ T, ∀ l : Fin K, ∀ b, 0 ≤ b →
      unitValue μ (fun y => (β y).1 (Fin.rev l)) (prevRival β l) l ((val t).1 l) b ≤
        ∫ y, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l)) (prevRival β l y) ∂μ) :
    ((uniformPrice (Fin 2) K).privateGame (SignalStructure.indep fun _ : Fin 2 => μ)
      fun _ => val).IsBNEOn (fun _ => T) fun _ => β := by
  intro i t ht a
  have hN : ∀ i : Fin 2, i + 1 ≠ i := by decide
  have hu : ∀ i j : Fin 2, j ≠ i → j = i + 1 := by decide
  -- the interim payoff is an integral over the signal of the rival
  have hint : ∀ a : BidVec K, ((uniformPrice (Fin 2) K).privateGame
      (SignalStructure.indep fun _ : Fin 2 => μ) fun _ => val).interim (fun _ => β) i t a =
        ∫ y, (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
          (totalValue (val t).1) ∂μ ∧
      Integrable (fun y => (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
          (totalValue (val t).1)) μ := fun a => by
    have h1 : ∀ x : Fin 2 → X, bidsWith (playAt (fun _ => β) x) i a =
        bidsWith (fun _ => β (x (i + 1))) i a := fun x => funext fun j => by
      by_cases hj : j = i
      · subst hj; rw [bidsWith_self, bidsWith_self]
      · rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj, hu i j hj]; rfl
    have h2 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
    have h3 : Measurable fun y => (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
        (totalValue (val t).1) := by
      refine uniformPrice_isMeasurable.payoff i (measurable_pi_iff.2 fun j => ?_)
        fun n => measurable_const
      by_cases hj : j = i
      · subst hj
        simp only [bidsWith_self]
        exact measurable_const
      · simp only [bidsWith_of_ne _ hj]
        exact measurable_subtype_coe.comp hβ
    constructor
    · exact twoBidder_interim uniformPrice_isMeasurable μ hval hβ i t a
    · have h4 := integrable_uniformPrice_payoff (fun _ : Fin 2 => μ) (β := fun _ => β)
        (fun _ => hβ) (i := i) (C := C) (Filter.Eventually.of_forall fun x j _ l => hC (x j) l)
        (val t) a
      simp only [h1] at h4
      have h5 := h2.integrable_comp (g := fun y => (uniformPrice (Fin 2) K).payoff
        (bidsWith (fun _ => β y) i a) i (totalValue (val t).1)) h3.aestronglyMeasurable
      exact h5.1 h4
  have hprev : ∀ (y : X) (a : BidVec K) (l : Fin K),
      prevBid (bidsWith (fun _ => β y) i a) i l = prevRival β l y := fun y a l => by
    unfold prevBid prevRival
    split_ifs
    · rfl
    · exact two_competing _ _ _ _
  have hmr : ∀ l : Fin K, Measurable fun y => (β y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)
  have hv := fun (l : Fin K) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) => unitValue_eq (P := μ) (hmr l)
    (measurable_prevRival hβ l) (fun y => (β y).2.2 _) (prevRival_nonneg β l) l x hb
  have hadd : ∀ l : Fin K, Integrable (fun y => unitSurplus l ((val t).1 l) (a.1 l)
      ((β y).1 (Fin.rev l)) (prevRival β l y) + unitTie ((val t).1 l) (a.1 l)
        ((β y).1 (Fin.rev l))) μ := fun l => (hv l _ (a.2.2 l)).1.add (hv l _ (a.2.2 l)).2.1
  rw [(hint a).1, (hint (β t)).1]
  calc ∫ y, (uniformPrice (Fin 2) K).payoff (bidsWith (fun _ => β y) i a) i
        (totalValue (val t).1) ∂μ
      ≤ ∫ y, ∑ l : Fin K, (unitSurplus l ((val t).1 l) (a.1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) + unitTie ((val t).1 l) (a.1 l) ((β y).1 (Fin.rev l))) ∂μ := by
        refine integral_mono (hint a).2 (integrable_finsetSum _ fun l _ => hadd l) fun y => ?_
        have h1 := uniformPrice_payoff_le_units (bidsWith_antitone (fun _ => β y) i a) i (val t).1
        simp only [two_competing, hprev, bidsWith_self] at h1
        exact h1
    _ = ∑ l : Fin K, unitValue μ (fun y => (β y).1 (Fin.rev l)) (prevRival β l) l
          ((val t).1 l) (a.1 l) := by
        rw [integral_finsetSum _ fun l _ => hadd l]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← (hv l _ (a.2.2 l)).2.2]
        exact integral_add (hv l _ (a.2.2 l)).1 (hv l _ (a.2.2 l)).2.1
    _ ≤ ∑ l : Fin K, ∫ y, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) ∂μ :=
        Finset.sum_le_sum fun l _ => hopt t ht l _ (a.2.2 l)
    _ = ∫ y, ∑ l : Fin K, unitSurplus l ((val t).1 l) ((β t).1 l) ((β y).1 (Fin.rev l))
          (prevRival β l y) ∂μ :=
        (integral_finsetSum _ fun l _ => (hv l _ ((β t).2.2 l)).1).symm
    _ ≤ _ := by
        refine integral_mono (integrable_finsetSum _ fun l _ => (hv l _ ((β t).2.2 l)).1)
          (hint (β t)).2 fun y => ?_
        have h1 := le_uniformPrice_payoff_units (bidsWith_antitone (fun _ => β y) i (β t)) i
          (x := (val t).1) (by rw [bidsWith_self]; exact hle t ht)
        simp only [two_competing, hprev, bidsWith_self] at h1
        exact h1

/-- The bid to be defeated is almost surely `0`: whatever the bid for the unit, its contribution is
at most its value. -/
theorem unitValue_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : ∀ w, c w = 0) (hc' : ∀ w, c' w = 0) (m : ℕ) {x b : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ b) : unitValue P c c' m x b ≤ x ∧ ∫ w, unitSurplus m x x (c w) (c' w) ∂P = x := by
  have h1 : ∀ d : Ω → ℝ, (∀ w, d w = 0) → ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} = b :=
    fun d hd => by
      have : ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} = ∫ _z in (0 : ℝ)..b, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le hb] at hz
        simp [hd, hz.1]
      rw [this]; simp
  constructor
  · rw [unitValue, h1 c hc, h1 c' hc']
    simp only [hc]
    rcases hb.eq_or_lt with h | h
    · simp [← h, hx]
    · simp [h, h.ne]
      linarith
  · simp only [hc, hc', unitSurplus]
    rw [integral_const, probReal_univ, one_smul]
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · simp only [h, ↓reduceIte, sub_zero, max_eq_left hx]
      ring

/-- If the values and the bids to be defeated are at most `1`, a bid above `1` is no better than the
bid `1`. -/
theorem unitValue_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h1 : ∀ w, c w ≤ 1)
    (h1' : ∀ w, c' w ≤ 1) (m : ℕ) {x b : ℝ} (hx : x ≤ 1) (hb : 1 < b) :
    unitValue P c c' m x b ≤ unitValue P c c' m x 1 := by
  have key : ∀ d : Ω → ℝ, Measurable d → (∀ w, d w ≤ 1) → ∫ z in (0 : ℝ)..b, P.real {w | d w ≤ z} =
      (∫ z in (0 : ℝ)..1, P.real {w | d w ≤ z}) + (b - 1) := fun d hd hd1 => by
    have hm : Monotone fun z => P.real {w | d w ≤ z} := fun z z' hz =>
      measureReal_mono fun w hw => le_trans hw hz
    rw [← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (a := 0) (b := 1))
      (hm.intervalIntegrable (a := 1) (b := b))]
    congr 1
    have : ∫ z in (1 : ℝ)..b, P.real {w | d w ≤ z} = ∫ _z in (1 : ℝ)..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hb.le] at hz
      have h2 : {w | d w ≤ z} = Set.univ := Set.eq_univ_of_forall fun w => (hd1 w).trans hz.1
      simp only [h2, probReal_univ]
    rw [this]; simp
  have h2 : {w | c w < b} = Set.univ := Set.eq_univ_of_forall fun w => (h1 w).trans_lt hb
  have h3 : {w | c w = b} = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
    absurd (h1 w) (not_le.2 (hb.trans_eq (show c w = b from hw).symm))
  have h4 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
  have h5 : P.real {w | c w < 1} ≤ 1 := measureReal_le_one
  rw [unitValue, unitValue, key c hc h1, key c' hc' h1', h2, h3, h4]
  simp only [probReal_univ, measureReal_empty]
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 hx)]

/-! ### Value distributions on the set of value vectors -/

/-- A distribution of value vectors as a measure on the set `X` of value vectors. -/
noncomputable def valueLawOn (ω : ℝ) (K : ℕ) (ν : Measure (Fin K → ℝ)) : Measure (valueSet ω K) :=
  ν.comap (↑)

theorem measurableSet_valueSet (ω : ℝ) (K : ℕ) : MeasurableSet (valueSet ω K) := by
  have h1 : valueSet ω K = {x | Antitone x} ∩ ⋂ k, {x | 0 ≤ x k ∧ x k ≤ ω} := by
    ext x; simp [valueSet]
  rw [h1]
  refine (measurableSet_antitone_vec K).inter (MeasurableSet.iInter fun k => ?_)
  exact (measurableSet_le measurable_const (measurable_pi_apply k)).inter
    (measurableSet_le (measurable_pi_apply k) measurable_const)

theorem valueLawOn_map {ω : ℝ} {K : ℕ} {ν : Measure (Fin K → ℝ)} (h : ∀ᵐ x ∂ν, x ∈ valueSet ω K) :
    (valueLawOn ω K ν).map (↑) = ν := by
  rw [valueLawOn, map_comap_subtype_coe (measurableSet_valueSet ω K),
    Measure.restrict_eq_self_of_ae_mem h]

theorem isProbabilityMeasure_valueLawOn {ω : ℝ} {K : ℕ} {ν : Measure (Fin K → ℝ)}
    [IsProbabilityMeasure ν] (h : ∀ᵐ x ∂ν, x ∈ valueSet ω K) :
    IsProbabilityMeasure (valueLawOn ω K ν) := by
  have h1 : IsProbabilityMeasure ((valueLawOn ω K ν).map ((↑) : valueSet ω K → Fin K → ℝ)) := by
    rw [valueLawOn_map h]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 h1

/-- The value vectors of the multiuse model with `K` independent uses whose values are uniform on
`[0, 1]`: the order statistics of `K` uniform draws. For `K = 2` this is the uniform distribution on
`X`, with the density `2`. -/
noncomputable def uniformValues (K : ℕ) : Measure (valueSet 1 K) :=
  valueLawOn 1 K ((Measure.pi fun _ : Fin K => (ValueDist.uniformDist 1 one_pos).law).map
    (multiuseValue K))

theorem uniformValues_isValueLaw (K : ℕ) :
    IsValueLaw 1 K ((uniformValues K).map (↑)) ∧ IsProbabilityMeasure (uniformValues K) := by
  have h := uniformValueLaw K
  have := h.prob
  refine ⟨?_, isProbabilityMeasure_valueLawOn h.mem⟩
  rw [uniformValues, valueLawOn_map h.mem]
  exact h

/-- The distribution functions of the marginal values in the model with uniform draws. -/
theorem uniformValues_cdf {K : ℕ} (k : Fin K) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (uniformValues K).real {t | t.1 k ≤ y} = ∑ j ∈ Finset.range (k + 1),
      (K.choose j : ℝ) * (y ^ (K - j) * (1 - y) ^ j) := by
  set D := ValueDist.uniformDist 1 one_pos with hD
  have hprob := D.isProbabilityMeasure_law
  have h1 : (uniformValues K).real {t | t.1 k ≤ y} =
      ((uniformValues K).map ((↑) : valueSet 1 K → Fin K → ℝ)).real {x | x k ≤ y} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_subtype_coe
      (measurableSet_le (measurable_pi_apply k) measurable_const)]
    rfl
  have hself : (multiuseValue K : (Fin K → ℝ) → Fin K → ℝ) = orderStats K := by
    funext z k
    simp [multiuseValue, padUnits]
  rw [h1, uniformValues, valueLawOn_map (uniformValueLaw K).mem, hself, measureReal_def,
    Measure.map_apply (measurable_orderStats K)
      (measurableSet_le (measurable_pi_apply k) measurable_const)]
  have h2 := orderStatCDF_eq D.law (Fintype.card_fin K) (k + 1) y
  have h3 := orderStatCDF_eq_sum D.law (Nat.succ_pos k) (Nat.succ_le_of_lt k.2) y
  rw [orderStat_law_real_Iic, ValueDist.uniformDist_F one_pos hy, div_one] at h3
  rw [← h3, h2, measureReal_def]
  rfl

/-- In the model with uniform draws, a given value of a unit has probability zero. -/
theorem uniformValues_atom {K : ℕ} (k : Fin K) (y : ℝ) :
    (uniformValues K).real {t | t.1 k = y} = 0 ∧
      (uniformValues K).real {t | t.1 k < y} = (uniformValues K).real {t | t.1 k ≤ y} := by
  have := (uniformValues_isValueLaw K).2
  have h1 : ∀ᵐ t ∂(uniformValues K), t.1 k ≠ y :=
    (ae_of_ae_map measurable_subtype_coe.aemeasurable ((uniformValues_isValueLaw K).1.ae_notMem
      (Set.countable_singleton y))).mono fun t ht => ht k
  constructor
  · have h2 : uniformValues K {t | t.1 k = y} = 0 := measure_eq_zero_iff_ae_notMem.2 h1
    rw [measureReal_def, h2, ENNReal.toReal_zero]
  · refine measureReal_congr ?_
    filter_upwards [h1] with t ht
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h ht⟩

end Krishna.MultiunitPrivate
