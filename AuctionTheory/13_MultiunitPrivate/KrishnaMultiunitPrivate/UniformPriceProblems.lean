/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.UnshadedBids

/-!
# Two problems on the uniform-price auction

Krishna, *Auction Theory*, Problems 13.1 and 13.3 (p. 201).

* `problem_13_1`: with three units, two bidders, `F_1(x_1) = x_1²` and `F_2(x_2) = (2 - x_2) x_2`,
  bidding `(x_1, (x_2)², 0)` is a symmetric equilibrium in undominated strategies.
  `problem_13_1_instance`: such distributions exist.
* `problem_13_3_degenerate`: if the marginal distributions of `X_1 ≥ X_2` are the same, then
  `X_1 = X_2` almost surely; so the value vector has no density (`problem_13_3_no_density`).
* `problem_13_3`: if both marginal distributions are uniform, then for every weakly increasing
  function `γ` with `0 ≤ γ(z) ≤ z` no type with `x_1 = x_2` can gain by a deviation from
  `(x_1, γ(x_1))`. `problem_13_3_everywhere`: bidding `(x_1, γ(x_2))` is an equilibrium for all
  types, and in undominated strategies. `problem_13_3_truthful`: for `γ(z) = z` there is no demand
  reduction, so that Proposition 13.4 needs the assumption that the values have full support.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Tools -/

/-- The bid for the first unit: bidding the value is optimal against every distribution of the
competing bids. -/
theorem unitValue_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c') (h0 : ∀ w, 0 ≤ c w)
    (h0' : ∀ w, 0 ≤ c' w) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    unitValue P c c' 0 x b ≤ ∫ w, unitSurplus 0 x x (c w) (c' w) ∂P := by
  have h1 := unitValue_eq (P := P) hc hc' h0 h0' 0 x hb
  have h2 := unitValue_eq (P := P) hc hc' h0 h0' 0 x hx
  rw [← h1.2.2, ← integral_add h1.1 h1.2.1]
  refine integral_mono (h1.1.add h1.2.1) h2.1 fun w => ?_
  simp only [unitSurplus, unitTie, Nat.cast_zero, zero_mul, add_zero, zero_add,
    one_mul, sub_zero]
  have h3 : (0 : ℝ) ≤ if c w < x then x - c w else 0 := by split_ifs <;> linarith
  rcases lt_trichotomy (c w) b with h | h | h
  · have h' : c w ≠ b := h.ne
    simp only [h, h', ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · simp only [h, lt_irrefl, ↓reduceIte, zero_add]
    rw [← h]
    split_ifs with h4
    · exact max_le le_rfl (by linarith)
    · exact max_le (by linarith) le_rfl
  · have h' : c w ≠ b := h.ne'
    simp only [not_lt.2 h.le, h', ↓reduceIte, add_zero]
    exact h3

/-- If the bid to be defeated is almost surely different from `b`, the contribution of the unit is
the integral of `unitSurplus`. -/
theorem unitValue_eq_of_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c c' : Ω → ℝ} (hc : Measurable c) (hc' : Measurable c')
    (h0 : ∀ w, 0 ≤ c w) (h0' : ∀ w, 0 ≤ c' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : P.real {w | c w = b} = 0) :
    unitValue P c c' m x b = ∫ w, unitSurplus m x b (c w) (c' w) ∂P := by
  have h1 := integral_unitSurplus (P := P) hc hc' (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall h0') m x hb
  rw [h1.2, unitValue, h]
  ring

/-- A continuous distribution function on `[0, 1]` has no atoms. -/
theorem cdf_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, P.real {w | Y w ≤ y} = G y) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    P.real {w | Y w = b} = 0 ∧ P.real {w | Y w < b} = G b := by
  have h1 : P.real {w | Y w = b} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    rcases hb.1.eq_or_lt with h0 | h0
    · rw [← hG0, ← h 0 ⟨le_rfl, zero_le_one⟩]
      exact measureReal_mono fun w hw => (show Y w = b from hw).trans h0.symm |>.le
    · have h2 : ∀ a ∈ Set.Ioo 0 b, P.real {w | Y w = b} ≤ G b - G a := fun a ha => by
        have h3 : P.real {w | Y w = b} ≤ P.real ({w | Y w ≤ b} \ {w | Y w ≤ a}) :=
          measureReal_mono fun w hw => ⟨(show Y w = b from hw).le, fun h' =>
            absurd ((show Y w = b from hw).symm.le.trans h') (not_le.2 ha.2)⟩
        have h4 : {w | Y w ≤ a} ⊆ {w | Y w ≤ b} := fun w (hw : Y w ≤ a) => hw.trans ha.2.le
        rwa [measureReal_sdiff h4 (measurableSet_le hY measurable_const), h b hb,
            h a ⟨ha.1.le, ha.2.le.trans hb.2⟩] at h3
      have h4 : Filter.Tendsto (fun a => G b - G a) (nhdsWithin b (Set.Iio b)) (nhds 0) := by
        have : Filter.Tendsto (fun a => G b - G a) (nhdsWithin b (Set.Iio b)) (nhds (G b - G b)) :=
          tendsto_const_nhds.sub ((hG.tendsto b).mono_left nhdsWithin_le_nhds)
        rwa [sub_self] at this
      exact ge_of_tendsto h4 (Filter.eventually_of_mem (Ioo_mem_nhdsLT h0) h2)
  refine ⟨h1, ?_⟩
  have h2 : {w | Y w < b} = {w | Y w ≤ b} \ {w | Y w = b} := by
    ext w
    exact lt_iff_le_and_ne (a := Y w) (b := b)
  have h3 : {w | Y w = b} ⊆ {w | Y w ≤ b} := fun w (hw : Y w = b) => hw.le
  have h4 : MeasurableSet {w | Y w = b} := hY (measurableSet_singleton b)
  rw [h2, measureReal_sdiff h3 h4, h1, h b hb, sub_zero]

/-! ### Problem 13.1 -/

/-- The strategy `β(x_1, x_2, x_3) = (x_1, (x_2)², 0)` of Problem 13.1. -/
noncomputable def squareSecond (t : valueSet 1 3) : BidVec 3 :=
  ⟨![t.1 0, t.1 1 ^ 2, 0], by
    have h0 := t.2.2 0
    have h1 := t.2.2 1
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    refine ⟨?_, ?_⟩
    · refine Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · change t.1 1 ^ 2 ≤ t.1 0
        nlinarith [h1.1, h1.2]
      · change 0 ≤ t.1 1 ^ 2
        positivity
    · refine Fin.forall_fin_succ.2 ⟨h0.1, Fin.forall_fin_two.2 ⟨?_, le_rfl⟩⟩
      change 0 ≤ t.1 1 ^ 2
      positivity⟩

theorem measurable_squareSecond : Measurable squareSecond := by
  have h0 : Measurable fun t : valueSet 1 3 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have h1 : Measurable fun t : valueSet 1 3 => t.1 1 ^ 2 :=
    ((measurable_pi_apply 1).comp measurable_subtype_coe).pow_const 2
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [h0, h1, measurable_const]

/-- The integral of `2 √z - z`, the distribution function of `(X_2)²` in Problem 13.1. -/
theorem integral_sqrt_cdf {b : ℝ} (hb : 0 ≤ b) :
    ∫ z in (0 : ℝ)..b, (2 * √z - z) = 4 / 3 * √b ^ 3 - √b ^ 4 / 2 := by
  have h1 : ∫ z in (0 : ℝ)..b, √z = 2 / 3 * √b ^ 3 := by
    simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), ← Real.rpow_natCast, ← Real.rpow_mul hb]
    norm_num
    ring
  have h2 : ∫ z in (0 : ℝ)..b, z = √b ^ 4 / 2 := by
    rw [integral_id, show √b ^ 4 = (√b ^ 2) ^ 2 by ring, Real.sq_sqrt hb]
    ring
  have h3 : IntervalIntegrable (fun z => 2 * √z) volume 0 b :=
    (Real.continuous_sqrt.const_mul 2).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun z : ℝ => z) volume 0 b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h3 h4, intervalIntegral.integral_const_mul, h1, h2]
  ring

/-- **Problem 13.1** (Krishna, p. 201): three units are sold to two bidders in a uniform-price
auction. The value vectors are independent draws from a distribution `μ` on `X` (with `ω = 1`) with
the marginal distributions `F_1(x_1) = (x_1)²` and `F_2(x_2) = (2 - x_2) x_2`; `F_3` is arbitrary.
Then the strategy `β(x_1, x_2, x_3) = (x_1, (x_2)², 0)` is a symmetric equilibrium, and it is
undominated. -/
theorem problem_13_1 (μ : Measure (valueSet 1 3)) (hμ : IsProbabilityMeasure μ)
    (h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 0 ≤ y} = y ^ 2)
    (h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ≤ y} = (2 - y) * y) :
    ((uniformPrice (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => squareSecond := by
  have hne : Nonempty (valueSet 1 3) := nonempty_of_isProbabilityMeasure μ
  have hle : ∀ t k, (squareSecond t).1 k ≤ (valueBid t).1 k := fun t =>
    Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2 ⟨by
      change t.1 1 ^ 2 ≤ t.1 1
      nlinarith [(t.2.2 1).1, (t.2.2 1).2], (t.2.2 2).1⟩⟩
  have h1le : ∀ t k, (squareSecond t).1 k ≤ 1 := fun t k => (hle t k).trans (t.2.2 k).2
  have hmp := fun l => measurable_prevRival measurable_squareSecond l
  have hmr : ∀ l : Fin 3, Measurable fun y => (squareSecond y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_squareSecond)
  have hp1 : ∀ l y, prevRival squareSecond l y ≤ 1 := fun l y => by
    unfold prevRival
    split_ifs
    exacts [zero_le_one, h1le y _]
  -- the distribution of the rival's second bid
  have hS : ∀ b ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ^ 2 ≤ b} = 2 * √b - b := fun b hb => by
    have h3 : {t : valueSet 1 3 | t.1 1 ^ 2 ≤ b} = {t | t.1 1 ≤ √b} := by
      ext t
      exact (Real.le_sqrt (t.2.2 1).1 hb.1).symm
    rw [h3, h2 _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hb.2⟩]
    nlinarith [Real.sq_sqrt hb.1]
  have hSint : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {t | t.1 1 ^ 2 ≤ z} =
      4 / 3 * √b ^ 3 - √b ^ 4 / 2 := fun b hb => by
    rw [← integral_sqrt_cdf hb.1]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hb.1] at hz
    exact hS z ⟨hz.1, hz.2.trans hb.2⟩
  have hF : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {t | t.1 0 ≤ z} = b ^ 3 / 3 :=
    fun b hb => by
      rw [integral_cdf_eq h1 (P := fun y => y ^ 3 / 3) (fun y =>
        ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by norm_num)) (by fun_prop) hb]
      norm_num
  have e0 : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..b, μ.real {_t | (0 : ℝ) ≤ z} = b :=
    fun b hb => by
      rw [integral_cdf_eq (p := fun _ => 1) (P := fun y => y) (fun y hy => ?_)
        (fun y => hasDerivAt_id y) continuous_const hb, sub_zero]
      simp [hy.1]
  have hm0 : Measurable fun t : valueSet 1 3 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hm1 : Measurable fun t : valueSet 1 3 => t.1 1 ^ 2 :=
    ((measurable_pi_apply 1).comp measurable_subtype_coe).pow_const 2
  have hA0 := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm0 (G := fun y => y ^ 2) (by fun_prop) (by norm_num) h1 hb
  have hA1 := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm1 (G := fun y => 2 * √y - y) (by fun_prop) (by norm_num) hS hb
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn μ
    measurable_valueBid measurable_squareSecond h1le Set.univ (fun t _ => hle t)
      fun t _ l b hb => ?_),
      fun i => ?_⟩
  · -- the contribution of the second unit
    have hV1 : ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue μ (fun y => (squareSecond y).1 (Fin.rev 1))
        (prevRival squareSecond 1) ((1 : Fin 3) : ℕ) (t.1 1) b =
          2 * t.1 1 * √b - (1 + t.1 1) * √b ^ 2 + 2 / 3 * √b ^ 3 := fun b hb => by
      change μ.real {y | y.1 1 ^ 2 < b} * (t.1 1 - b) +
        μ.real {y | y.1 1 ^ 2 = b} * max (t.1 1 - b) 0 +
          (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 1 ^ 2 ≤ z}) -
            ((1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, μ.real {_y | (0 : ℝ) ≤ z}) = _
      rw [(hA1 hb).1, (hA1 hb).2, hSint b hb, e0 b hb]
      have h3 := Real.sq_sqrt hb.1
      set s := √b
      rw [← h3]
      push_cast
      ring
    have key : ∀ l : Fin 3, unitValue μ
        (fun y => (squareSecond y).1 (Fin.rev l)) (prevRival squareSecond l) l
          ((valueBid t).1 l) b ≤
        unitValue μ (fun y => (squareSecond y).1 (Fin.rev l)) (prevRival squareSecond l) l
          ((valueBid t).1 l) (min b 1) := fun l => by
      rcases le_or_gt b 1 with h' | h'
      · rw [min_eq_left h']
      · rw [min_eq_right h'.le]
        exact unitValue_le_one (hmr l) (hmp l) (fun y => h1le y _) (hp1 l) _ (t.2.2 l).2 h'
    have hb' : min b 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hb zero_le_one, min_le_right _ _⟩
    set b' := min b 1
    fin_cases l
    · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (squareSecond y).2.2 _)
        (prevRival_nonneg _ _) (t.2.2 0).1 hb
    · have hx := t.2.2 1
      have hx2 : t.1 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩
      refine (key 1).trans ?_
      have h3 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1) (fun y => (squareSecond y).2.2 _)
        (prevRival_nonneg _ _) ((1 : Fin 3) : ℕ) (t.1 1) hx2.1 (hA1 hx2).1
      refine le_of_le_of_eq ?_ h3
      refine le_of_eq_of_le (hV1 b' hb') (le_of_le_of_eq ?_ (hV1 _ hx2).symm)
      rw [Real.sqrt_sq hx.1]
      have hs0 := Real.sqrt_nonneg b'
      have hs1 := Real.sqrt_le_one.2 hb'.2
      set s := √b'
      set x := t.1 1
      have h4 : 0 ≤ (x - s) ^ 2 * (1 - (x + 2 * s) / 3) :=
        mul_nonneg (sq_nonneg _) (by linarith [hx.2])
      nlinarith
    · have hx := t.2.2 2
      refine (key 2).trans ?_
      have h3 : ∫ y, unitSurplus ((2 : Fin 3) : ℕ) ((valueBid t).1 2) ((squareSecond t).1 2)
          ((squareSecond y).1 (Fin.rev 2)) (prevRival squareSecond 2 y) ∂μ = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        exact unitSurplus_zero ((squareSecond y).2.2 _) (prevRival_nonneg _ _ _)
      refine le_of_le_of_eq ?_ h3.symm
      change μ.real {y | y.1 0 < b'} * (t.1 2 - b') +
        μ.real {y | y.1 0 = b'} * max (t.1 2 - b') 0 +
          (((2 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b', μ.real {y | y.1 0 ≤ z}) -
            ((2 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b', μ.real {y | y.1 1 ^ 2 ≤ z}) ≤ 0
      rw [(hA0 hb').1, (hA0 hb').2, hSint b' hb', hF b' hb']
      have h4 := Real.sq_sqrt hb'.1
      have hs0 := Real.sqrt_nonneg b'
      have hs1 := Real.sqrt_le_one.2 hb'.2
      set s := √b'
      rw [← h4]
      push_cast
      have h5 := mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.2 hs1)
      have h6 := mul_nonneg (pow_nonneg hs0 4) (sub_nonneg.2 hx.2)
      have h7 := pow_nonneg hs0 3
      nlinarith
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact claim_13_undominated_of_le i (valueBid t) (squareSecond t) (fun k hk => by
      obtain rfl : k = 0 := Fin.ext hk
      rfl) (hle t)

/-- The model of Problem 13.1 is not empty: if a bidder has two uses with values that are
independent and uniform on `[0, 1]`, and no use for a third unit, then `F_1` and `F_2` are as in the
problem. -/
theorem problem_13_1_instance : ∃ μ : Measure (valueSet 1 3), IsProbabilityMeasure μ ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 0 ≤ y} = y ^ 2) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 1 ≤ y} = (2 - y) * y := by
  have hpad : Measurable (padUnits 3 : (Fin 2 → ℝ) → Fin 3 → ℝ) := by
    refine measurable_pi_iff.2 fun k => ?_
    unfold padUnits
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  set g : valueSet 1 2 → valueSet 1 3 := fun t =>
    ⟨padUnits 3 t.1, ((claim_13_limited zero_le_one (by norm_num : 2 ≤ 3)).1 t.2).1⟩ with hg
  have hgm : Measurable g := Measurable.subtype_mk (hpad.comp measurable_subtype_coe)
  have hU := (uniformValues_isValueLaw 2).2
  have hcdf : ∀ (k : Fin 3) (l : Fin 2) (y : ℝ), (∀ t, (g t).1 k = t.1 l) →
      ((uniformValues 2).map g).real {t | t.1 k ≤ y} = (uniformValues 2).real {t | t.1 l ≤ y} :=
    fun k l y h => by
      have hm : MeasurableSet {t : valueSet 1 3 | t.1 k ≤ y} := measurableSet_le
        ((measurable_pi_apply k).comp measurable_subtype_coe) measurable_const
      rw [measureReal_def, Measure.map_apply hgm hm, measureReal_def]
      congr 2
      ext t
      change (g t).1 k ≤ y ↔ t.1 l ≤ y
      rw [h t]
  refine ⟨(uniformValues 2).map g, (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 hU,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [hcdf 0 0 y fun t => rfl, example_13_1_cdf hy]
  · rw [hcdf 1 1 y fun t => rfl, uniformValues_cdf 1 hy]
    have : (((1 : Fin 2) : ℕ) + 1) = 2 := rfl
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring

/-! ### Problem 13.3 -/

/-- **Problem 13.3** (Krishna, p. 201): if the marginal values `X_1 ≥ X_2` have the same marginal
distribution, they are equal almost surely. -/
theorem problem_13_3_degenerate {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
    (h : ∀ y, μ.real {t | t.1 0 ≤ y} = μ.real {t | t.1 1 ≤ y}) : ∀ᵐ t ∂μ, t.1 0 = t.1 1 := by
  have h1 : ∀ q : ℚ, ∀ᵐ t ∂μ, ¬ (t.1 1 ≤ (q : ℝ) ∧ (q : ℝ) < t.1 0) := fun q => by
    have hm : MeasurableSet {t : valueSet ω 2 | t.1 0 ≤ (q : ℝ)} := measurableSet_le
      ((measurable_pi_apply 0).comp measurable_subtype_coe) measurable_const
    have hsub : {t : valueSet ω 2 | t.1 0 ≤ (q : ℝ)} ⊆
        {t | t.1 1 ≤ (q : ℝ)} := fun t (ht : t.1 0 ≤ (q : ℝ)) =>
      (t.2.1 (Fin.zero_le (1 : Fin 2))).trans ht
    have h2 := measureReal_sdiff (μ := μ) hsub hm
    rw [h, sub_self, measureReal_eq_zero_iff] at h2
    refine (measure_eq_zero_iff_ae_notMem.1 h2).mono fun t ht hn => ht ⟨hn.1, not_le.2 hn.2⟩
  filter_upwards [ae_all_iff.2 h1] with t ht
  refine le_antisymm (not_lt.1 fun hlt => ?_) (t.2.1 (Fin.zero_le (1 : Fin 2)))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  exact ht q ⟨hq1.le, hq2⟩

/-- **Problem 13.3** (Krishna, p. 201) and the assumption of p. 185 that the value vectors have a
density on `X` are not compatible: no distribution on `X` with equal marginal distributions has a
density. -/
theorem problem_13_3_no_density {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
    (h : ∀ y, μ.real {t | t.1 0 ≤ y} = μ.real {t | t.1 1 ≤ y}) :
    ¬ μ.map (↑) ≪ (volume : Measure (Fin 2 → ℝ)) := by
  intro hac
  let D : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker
    ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 1)
  have hD : ∀ x : Fin 2 → ℝ, x ∈ D ↔ x 0 = x 1 := fun x => by
    simp [D, sub_eq_zero]
  have h1 : volume (D : Set (Fin 2 → ℝ)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h2 : (![1, 0] : Fin 2 → ℝ) ∈ D := htop ▸ Submodule.mem_top
    have h3 := (hD _).1 h2
    norm_num at h3
  have h2 := hac h1
  rw [Measure.map_apply measurable_subtype_coe D.closed_of_finiteDimensional.measurableSet] at h2
  have h3 : ∀ᵐ t ∂μ, False := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, problem_13_3_degenerate h] with t ht ht'
    exact ht ((hD _).2 ht')
  exact (IsProbabilityMeasure.ne_zero μ) (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h3))

/-- The strategy `(x_1, γ(x_k))`, for `k = 1` or `k = 2`. -/
noncomputable def gammaBid (γ : ℝ → ℝ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) (k : Fin 2)
    (t : valueSet 1 2) : BidVec 2 :=
  pairBid (t.1 0) (γ (t.1 k)) (((h _ (t.2.2 k)).2).trans (t.2.1 (Fin.zero_le k)))
    (h _ (t.2.2 k)).1

/-- The common part of the two versions of Problem 13.3: the rival uses the strategy
`(x_1, γ(x_k))`, and `T` is a set of types `x` with `γ(x_k) = γ(x_2)`. -/
theorem gammaBid_isBNEOn {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) (k : Fin 2)
    {T : Set (valueSet 1 2)} (hT : ∀ t ∈ T, γ (t.1 k) = γ (t.1 1)) :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsBNEOn (fun _ => T) fun _ => gammaBid γ h k := by
  have hγm : Measurable fun t : valueSet 1 2 => γ (t.1 k) := by
    have h1 : Monotone (Set.IccExtend (zero_le_one' ℝ) fun z : Set.Icc (0 : ℝ) 1 => γ z) :=
      Monotone.IccExtend (h := zero_le_one' ℝ) fun x y hxy => hγ x.2 y.2 hxy
    have h2 : (fun t : valueSet 1 2 => γ (t.1 k)) = fun t =>
        Set.IccExtend (zero_le_one' ℝ) (fun z : Set.Icc (0 : ℝ) 1 => γ z) (t.1 k) :=
      funext fun t => (Set.IccExtend_of_mem (zero_le_one' ℝ)
        (fun z : Set.Icc (0 : ℝ) 1 => γ z) (t.2.2 k)).symm
    rw [h2]
    exact h1.measurable.comp ((measurable_pi_apply k).comp measurable_subtype_coe)
  have hm0 : Measurable fun t : valueSet 1 2 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hβ : Measurable (gammaBid γ h k) := by
    refine Measurable.subtype_mk (measurable_pi_iff.2 fun l => ?_)
    fin_cases l
    exacts [hm0, hγm]
  have hle1 : ∀ t l, (gammaBid γ h k t).1 l ≤ 1 := fun t => Fin.forall_fin_two.2
    ⟨(t.2.2 0).2, ((h _ (t.2.2 k)).2).trans (t.2.2 k).2⟩
  have hmp := fun l => measurable_prevRival hβ l
  have hmr : ∀ l : Fin 2, Measurable fun y => (gammaBid γ h k y).1 (Fin.rev l) := fun l =>
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hβ)
  have hA := fun {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) =>
    cdf_atom hm0 (G := fun y => y) (by fun_prop) rfl (hu 0) hb
  -- the distribution of the rival's second bid
  set G : ℝ → ℝ := fun z => μ.real {t | γ (t.1 k) ≤ z} with hG
  have hGmono : Monotone G := fun z z' hz => measureReal_mono fun w hw => le_trans hw hz
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hGmono.intervalIntegrable
  have hV : ∀ x, ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue μ (fun y => (gammaBid γ h k y).1 (Fin.rev 1))
      (prevRival (gammaBid γ h k) 1) ((1 : Fin 2) : ℕ) x b = b * x - ∫ z in (0 : ℝ)..b, G z :=
    fun x b hb => by
      change μ.real {y | y.1 0 < b} * (x - b) + μ.real {y | y.1 0 = b} * max (x - b) 0 +
        (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z}) -
          ((1 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, G z) = _
      rw [(hA hb).1, (hA hb).2, integral_cdf_eq (hu 0) (P := fun y => y ^ 2 / 2) (fun y =>
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)) continuous_id hb]
      push_cast
      ring
  refine twoBidder_isBNEOn μ measurable_valueBid hβ hle1 T (fun t ht => Fin.forall_fin_two.2
    ⟨le_rfl, ?_⟩) fun t ht => Fin.forall_fin_two.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact (hT t ht).trans_le (h _ (t.2.2 1)).2
  · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (gammaBid γ h k y).2.2 _)
      (prevRival_nonneg _ _) (t.2.2 0).1 hb
  · have hx := t.2.2 1
    set x := t.1 1 with hxdef
    have hg := h x hx
    set g := γ x with hgdef
    have hg1 : g ∈ Set.Icc (0 : ℝ) 1 := ⟨hg.1, hg.2.trans hx.2⟩
    have h3 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1) (fun y => (gammaBid γ h k y).2.2 _)
      (prevRival_nonneg _ _) ((1 : Fin 2) : ℕ) x hg1.1 (hA hg1).1
    have h4 : (gammaBid γ h k t).1 1 = g := hT t ht
    rw [h4]
    refine le_of_le_of_eq ?_ h3
    rw [hV x g hg1]
    -- bids up to `1`
    have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, b * x - ∫ z in (0 : ℝ)..b, G z ≤
        g * x - ∫ z in (0 : ℝ)..g, G z := fun b hb => by
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hGi 0 g) (hGi g b)
      suffices (b - g) * x ≤ ∫ z in g..b, G z by linarith
      rcases le_total g b with h6 | h6
      · have h7 := intervalIntegral.integral_mono_on (f := fun _ => x) h6
          intervalIntegrable_const (hGi g b) fun z hz => by
            rw [← hu k x hx]
            exact measureReal_mono fun w (hw : w.1 k ≤ x) =>
              (hγ (w.2.2 k) hx hw).trans hz.1
        rwa [intervalIntegral.integral_const, smul_eq_mul] at h7
      · have h7 := intervalIntegral.integral_mono_on_of_le_Ioo (g := fun _ => x) h6
          (hGi b g) intervalIntegrable_const fun z hz => by
            rw [← hu k x hx]
            refine measureReal_mono fun w (hw : γ (w.1 k) ≤ z) => ?_
            by_contra h8
            exact absurd ((hγ hx (w.2.2 k) (not_le.1 h8).le).trans hw) (not_le.2 hz.2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h7
        rw [intervalIntegral.integral_symm]
        linarith
    rcases le_or_gt b 1 with h5 | h5
    · exact (hV x b ⟨hb, h5⟩).trans_le (key b ⟨hb, h5⟩)
    · refine (unitValue_le_one (hmr 1) (hmp 1) (fun y => hle1 y _) (fun y => ?_) _ hx.2 h5).trans
        ((hV x 1 ⟨zero_le_one, le_rfl⟩).trans_le (key 1 ⟨zero_le_one, le_rfl⟩))
      exact hle1 y _

/-- **Problem 13.3** (Krishna, p. 201), in the form that holds for all types: two units are sold to
two bidders, the value vectors are independent draws from `μ`, and both marginal distributions are
uniform on `[0, 1]`. For every weakly increasing `γ` with `0 ≤ γ(z) ≤ z`, bidding `(x_1, γ(x_2))` is
a symmetric equilibrium of the uniform-price auction in undominated strategies. -/
theorem problem_13_3_everywhere {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => gammaBid γ h 1 := by
  have hne : Nonempty (valueSet 1 2) := nonempty_of_isProbabilityMeasure μ
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (gammaBid_isBNEOn hμ hu hγ h 1
    fun _ _ => rfl), fun i => (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_⟩
  exact (claim_13_undominated_two i (valueBid t) (gammaBid γ h 1 t)).2 ⟨rfl, (h _ (t.2.2 1)).2⟩

/-- **Problem 13.3** (Krishna, p. 201): two units are sold to two bidders, the value vectors are
independent draws from `μ`, and both marginal distributions are uniform on `[0, 1]`. Then for every
weakly increasing `γ` with `0 ≤ γ(z) ≤ z` the strategy `β(x_1, x_2) = (x_1, γ(x_1))` is a symmetric
equilibrium of the uniform-price auction: almost surely the values are equal, and no type with equal
values gains by another bid vector. -/
theorem problem_13_3 {μ : Measure (valueSet 1 2)} (hμ : IsProbabilityMeasure μ)
    (hu : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (Set.Icc 0 1)) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ γ z ∧ γ z ≤ z) :
    (∀ᵐ t ∂μ, t.1 0 = t.1 1) ∧ ((uniformPrice (Fin 2) 2).privateGame
      (symmetricSignals (Fin 2) μ hμ) fun _ => valueBid).IsBNEOn
        (fun _ => {t | t.1 0 = t.1 1}) fun _ => gammaBid γ h 0 := by
  refine ⟨problem_13_3_degenerate fun y => ?_, gammaBid_isBNEOn hμ hu hγ h 0
    fun t ht => congrArg γ ht⟩
  rcases lt_or_ge y 0 with h0 | h0
  · have h1 : ∀ k : Fin 2, {t : valueSet 1 2 | t.1 k ≤ y} = ∅ := fun k =>
      Set.eq_empty_of_forall_notMem fun t ht => absurd ((t.2.2 k).1.trans ht) (not_le.2 h0)
    rw [h1, h1]
  rcases le_or_gt y 1 with h1 | h1
  · rw [hu 0 y ⟨h0, h1⟩, hu 1 y ⟨h0, h1⟩]
  · have h2 : ∀ k : Fin 2, {t : valueSet 1 2 | t.1 k ≤ y} = Set.univ := fun k =>
      Set.eq_univ_of_forall fun t => (t.2.2 k).2.trans h1.le
    rw [h2, h2]

/-- The model of Problem 13.3 is not empty: both values can be equal to the same uniform draw. -/
theorem problem_13_3_instance : ∃ μ : Measure (valueSet 1 2), IsProbabilityMeasure μ ∧
    ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, μ.real {t | t.1 k ≤ y} = y := by
  have hU := (uniformValues_isValueLaw 1).2
  set g : valueSet 1 1 → valueSet 1 2 := fun t =>
    ⟨fun _ => t.1 0, fun _ _ _ => le_rfl, fun _ => t.2.2 0⟩ with hg
  have hm0 : Measurable fun t : valueSet 1 1 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hgm : Measurable g := Measurable.subtype_mk (measurable_pi_iff.2 fun _ => hm0)
  refine ⟨(uniformValues 1).map g, (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 hU,
    fun k y hy => ?_⟩
  have hm : MeasurableSet {t : valueSet 1 2 | t.1 k ≤ y} := measurableSet_le
    ((measurable_pi_apply k).comp measurable_subtype_coe) measurable_const
  have h1 := uniformValues_cdf (0 : Fin 1) hy
  rw [measureReal_def, Measure.map_apply hgm hm]
  rw [measureReal_def] at h1
  refine Eq.trans ?_ (h1.trans (by simp))
  rfl

/-- With `γ(z) = z` in Problem 13.3 truthful bidding is an equilibrium: there is no demand
reduction, although there are as many bidders as units. So Proposition 13.4 needs value vectors with
full support, not only independent private values. The equilibrium is also efficient. -/
theorem problem_13_3_truthful : ∃ (μ : Measure (valueSet 1 2)) (hμ : IsProbabilityMeasure μ),
    (∀ᵐ t ∂μ, 0 < t.1 1) ∧ ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) μ hμ)
      fun _ => valueBid).IsUndominatedEq fun _ => valueBid := by
  obtain ⟨μ, hμ, hu⟩ := problem_13_3_instance
  refine ⟨μ, hμ, ?_, ?_⟩
  · have h1 := hu 1 0 ⟨le_rfl, zero_le_one⟩
    rw [measureReal_eq_zero_iff] at h1
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun t ht => not_le.1 ht
  · have h1 := problem_13_3_everywhere hμ hu (γ := fun z => z) (fun _ _ _ _ h => h)
      fun z hz => ⟨hz.1, le_rfl⟩
    have h2 : gammaBid (fun z => z) (fun z hz => ⟨hz.1, le_rfl⟩) 1 = valueBid := funext fun t =>
      Subtype.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    rwa [h2] at h1

end Krishna.MultiunitPrivate
