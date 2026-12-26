/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoBidderUniform
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# An equilibrium of the uniform-price auction with learning opportunities

An example for the discussion of Krishna, *Auction Theory*, pp. 180 and 186-187. Two units, two
bidders, independent private values from the same distribution: a type is a kind `k` and a number
`u`, where `k` has four equally likely values and `u` is uniform on `[0, 1]`. The values and the
bids are

* kind `0`: values `(u, 0)`, bids `(u, 0)`;
* kind `1`: values `(10, 0)`, bids `(10, 0)`;
* kind `2`: values `(2 + u, 2)`, bids `(2 + u, 1)`;
* kind `3`: values `(10, 8)`, bids `(10, 3)`.

`kindBid_isBNE`: this is an equilibrium of the uniform-price auction, optimal for every type.
`EnglishNonequivalence` shows that no equilibrium of the English auction is outcome equivalent to
it.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- The types: a kind and a number in `[0, 1]`. -/
abbrev KindType := Fin 4 × unitInterval

/-- The first value, which is also the first bid. -/
noncomputable def kindFirst (t : KindType) : ℝ := ![(t.2 : ℝ), 10, 2 + t.2, 10] t.1

/-- The second bid, a function of the kind. -/
noncomputable def kindSecond (k : Fin 4) : ℝ := ![0, 0, 1, 3] k

/-- The second value, a function of the kind. -/
noncomputable def kindMarginal (k : Fin 4) : ℝ := ![0, 0, 2, 8] k

theorem kind_bounds (t : KindType) : kindSecond t.1 ≤ kindFirst t ∧ 0 ≤ kindSecond t.1 ∧
    kindMarginal t.1 ≤ kindFirst t ∧ kindSecond t.1 ≤ kindMarginal t.1 ∧ kindFirst t ≤ 10 := by
  obtain ⟨k, u, hu0, hu1⟩ := t
  fin_cases k
  · change (0 : ℝ) ≤ u ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ u ∧ (0 : ℝ) ≤ 0 ∧ u ≤ 10
    exact ⟨hu0, le_rfl, hu0, le_rfl, by linarith⟩
  · change (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 0 ∧ (10 : ℝ) ≤ 10
    norm_num
  · change (1 : ℝ) ≤ 2 + u ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 + u ∧ (1 : ℝ) ≤ 2 ∧ 2 + u ≤ 10
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change (3 : ℝ) ≤ 10 ∧ (0 : ℝ) ≤ 3 ∧ (8 : ℝ) ≤ 10 ∧ (3 : ℝ) ≤ 8 ∧ (10 : ℝ) ≤ 10
    norm_num

/-- The bids. -/
noncomputable def kindBid (t : KindType) : BidVec 2 :=
  pairBid (kindFirst t) (kindSecond t.1) (kind_bounds t).1 (kind_bounds t).2.1

/-- The values. -/
noncomputable def kindValue (t : KindType) : BidVec 2 :=
  pairBid (kindFirst t) (kindMarginal t.1) (kind_bounds t).2.2.1
    ((kind_bounds t).2.1.trans (kind_bounds t).2.2.2.1)

/-- The distribution of the types. -/
noncomputable def kindLaw : Measure KindType :=
  (4 : ENNReal)⁻¹ • Measure.sum fun k : Fin 4 => (volume : Measure unitInterval).map (Prod.mk k)

theorem measurable_kindFirst : Measurable kindFirst :=
  measurable_from_prod_countable_right fun k => by
    fin_cases k <;> simp only [kindFirst] <;> dsimp <;> fun_prop

theorem measurable_kindPair (g : Fin 4 → ℝ) (h : ∀ t : KindType, g t.1 ≤ kindFirst t)
    (h' : ∀ t : KindType, 0 ≤ g t.1) :
    Measurable fun t => pairBid (kindFirst t) (g t.1) (h t) (h' t) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact measurable_kindFirst
  · exact (measurable_of_finite g).comp measurable_fst

theorem measurable_kindBid : Measurable kindBid := measurable_kindPair _ _ _

theorem measurable_kindValue : Measurable kindValue := measurable_kindPair _ _ _

theorem ae_kindLaw {P : KindType → Prop} :
    (∀ᵐ t ∂kindLaw, P t) ↔ ∀ k, ∀ᵐ u ∂(volume : Measure unitInterval), P (k, u) := by
  rw [kindLaw, Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_sum_iff]
  exact forall_congr' fun k => (measurableEmbedding_prodMk_left k).ae_map_iff

theorem isProbabilityMeasure_kindLaw : IsProbabilityMeasure kindLaw := by
  constructor
  rw [kindLaw, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have h : ∀ k : Fin 4, (volume : Measure unitInterval).map (Prod.mk k) Set.univ = 1 := fun k => by
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Expectations over the types. -/
theorem integral_kindLaw {g : KindType → ℝ} (hg : Integrable g kindLaw) :
    ∫ t, g t ∂kindLaw = (∑ k : Fin 4, ∫ u : unitInterval, g (k, u)) / 4 := by
  have h1 : Integrable g (Measure.sum fun k : Fin 4 =>
      (volume : Measure unitInterval).map (Prod.mk k)) :=
    (integrable_smul_measure (c := (4 : ENNReal)⁻¹) (by simp) (by simp)).1 hg
  rw [kindLaw, integral_smul_measure, integral_sum_measure h1, tsum_fintype]
  simp only [(measurableEmbedding_prodMk_left _).integral_map]
  rw [smul_eq_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- The basic integral over `u`. -/
theorem integral_kind_step (A : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ u : unitInterval, (if (u : ℝ) < b then A - 2 * (u : ℝ) else 0) =
      A * min b 1 - min b 1 ^ 2 := by
  have hm0 : 0 ≤ min b 1 := le_min hb zero_le_one
  have h1 : ∫ u : unitInterval, (if (u : ℝ) < b then A - 2 * (u : ℝ) else 0) =
      ∫ u in Set.Icc (0 : ℝ) 1, (if u < b then A - 2 * u else 0) :=
    integral_subtype measurableSet_Icc fun u : ℝ => if u < b then A - 2 * u else 0
  have h2 : ∫ u in Set.Icc (0 : ℝ) 1, (if u < b then A - 2 * u else 0) =
      ∫ u in Set.Ioo (0 : ℝ) (min b 1), (A - 2 * u) := by
    rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases h3 : u ∈ Set.Ioo (0 : ℝ) (min b 1)
    · have h4 := lt_min_iff.1 h3.2
      simp [Set.indicator, h3.1, h4.1, h4.2, lt_min_iff]
    · by_cases h5 : u ∈ Set.Ioo (0 : ℝ) 1
      · have h6 : ¬ u < b := fun h => h3 ⟨h5.1, lt_min h h5.2⟩
        simp [Set.indicator, h6, lt_min_iff]
      · simp only [Set.indicator, h3, h5, ↓reduceIte]
  rw [h1, h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm0,
    intervalIntegral.integral_sub (by simp)
      ((by fun_prop : Continuous fun u : ℝ => 2 * u).intervalIntegrable _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-! ### The second unit -/

/-- The bid of the rival that has to be defeated for the second unit, and for the first one. -/
theorem kindBid_rival (y : KindType) : (kindBid y).1 (Fin.rev 1) = kindFirst y ∧
    (kindBid y).1 (Fin.rev 0) = kindSecond y.1 ∧ prevRival kindBid 1 y = kindSecond y.1 ∧
      prevRival kindBid 0 y = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem measurable_kindSecond : Measurable fun t : KindType => kindSecond t.1 :=
  (measurable_of_finite kindSecond).comp measurable_fst

/-- The contribution of the second unit, if its value is `x` and the bid for it is `b`. -/
noncomputable def kindGain (x b : ℝ) : ℝ :=
  (((x + b) * min b 1 - min b 1 ^ 2 - b) + ((if 10 < b then x + b - 20 else 0) - b) +
    ((x + b - 4) * min (max (b - 2) 0) 1 - min (max (b - 2) 0) 1 ^ 2 - max (b - 1) 0) +
      ((if 10 < b then x + b - 20 else 0) - max (b - 3) 0)) / 4

theorem kindGain_eq {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ 10) :
    ∫ y, unitSurplus 1 x b (kindFirst y) (kindSecond y.1) ∂kindLaw = kindGain x b ∧
      ∫ y, unitTie x b (kindFirst y) ∂kindLaw = 0 := by
  have := isProbabilityMeasure_kindLaw
  have hi := unitValue_eq (P := kindLaw) measurable_kindFirst measurable_kindSecond
    (fun t => (kind_bounds t).2.1.trans (kind_bounds t).1) (fun t => (kind_bounds t).2.1) 1 x hb
  have hstep : ∀ A c : ℝ, 0 ≤ c → Integrable (fun u : unitInterval =>
      if (u : ℝ) < c then A - 2 * (u : ℝ) else 0) := fun A c _ => by
    have hm : Measurable fun u : unitInterval => if (u : ℝ) < c then A - 2 * (u : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        (measurable_const.sub (measurable_subtype_coe.const_mul 2)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (|A| + 2) (Filter.Eventually.of_forall
      fun u => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith [u.2.1] : 0 ≤ 2 * (u : ℝ))]
      linarith [u.2.2]
    · rw [abs_zero]; positivity
  constructor
  · rw [integral_kindLaw hi.1, Fin.sum_univ_four, kindGain]
    have e0 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (0, u)) (kindSecond 0) =
        (x + b) * min b 1 - min b 1 ^ 2 - b := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (0, u)) (kindSecond 0) =
          (if (u : ℝ) < b then x + b - 2 * (u : ℝ) else 0) - b := fun u => by
        change (if (u : ℝ) < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * (u : ℝ) else 0) -
          ((1 : ℕ) : ℝ) * max (b - 0) 0 = _
        rw [sub_zero, max_eq_left hb]
        push_cast
        split_ifs <;> ring
      simp only [h1]
      rw [integral_sub (hstep _ _ hb) (integrable_const _), integral_kind_step _ hb]
      simp
    have e1 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (1, u)) (kindSecond 1) =
        (if 10 < b then x + b - 20 else 0) - b := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (1, u)) (kindSecond 1) =
          (if 10 < b then x + b - 20 else 0) - b := fun u => by
        change (if 10 < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * 10 else 0) -
          ((1 : ℕ) : ℝ) * max (b - 0) 0 = _
        rw [sub_zero, max_eq_left hb]
        push_cast
        split_ifs <;> ring
      simp only [h1]
      simp
    have e2 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (2, u)) (kindSecond 2) =
        (x + b - 4) * min (max (b - 2) 0) 1 - min (max (b - 2) 0) 1 ^ 2 - max (b - 1) 0 := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (2, u)) (kindSecond 2) =
          (if (u : ℝ) < max (b - 2) 0 then x + b - 4 - 2 * (u : ℝ) else 0) - max (b - 1) 0 :=
        fun u => by
          change (if 2 + (u : ℝ) < b then x + ((1 : ℕ) : ℝ) * b -
            (((1 : ℕ) : ℝ) + 1) * (2 + (u : ℝ)) else 0) - ((1 : ℕ) : ℝ) * max (b - 1) 0 = _
          have h2 : (2 + (u : ℝ) < b) = ((u : ℝ) < max (b - 2) 0) := propext ⟨fun h =>
            lt_max_of_lt_left (by linarith), fun h => by
              rcases lt_max_iff.1 h with h | h
              · linarith
              · exact absurd h (not_lt.2 u.2.1)⟩
          simp only [h2]
          push_cast
          split_ifs <;> ring
      simp only [h1]
      rw [integral_sub (hstep _ _ (le_max_right _ _)) (integrable_const _),
        integral_kind_step _ (le_max_right _ _)]
      simp
    have e3 : ∫ u : unitInterval, unitSurplus 1 x b (kindFirst (3, u)) (kindSecond 3) =
        (if 10 < b then x + b - 20 else 0) - max (b - 3) 0 := by
      have h1 : ∀ u : unitInterval, unitSurplus 1 x b (kindFirst (3, u)) (kindSecond 3) =
          (if 10 < b then x + b - 20 else 0) - max (b - 3) 0 := fun u => by
        change (if 10 < b then x + ((1 : ℕ) : ℝ) * b - (((1 : ℕ) : ℝ) + 1) * 10 else 0) -
          ((1 : ℕ) : ℝ) * max (b - 3) 0 = _
        push_cast
        split_ifs <;> ring
      simp only [h1]
      simp
    rw [e0, e1, e2, e3]
  · refine integral_eq_zero_of_ae (ae_kindLaw.2 fun k => ?_)
    have hne : ∀ z : ℝ, ∀ᵐ u : unitInterval, (u : ℝ) ≠ z := fun z => by
      have h1 : Set.Subsingleton {u : unitInterval | (u : ℝ) = z} := fun u hu v hv =>
        Subtype.ext (hu.trans hv.symm)
      exact measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero _)
    have h10 : ∀ c, c = b → 10 ≤ c → max (x - b) 0 = 0 := fun c h h' => max_eq_right (by linarith)
    fin_cases k
    · filter_upwards [hne b] with u hu using ite_eq_right hu
    · refine Filter.Eventually.of_forall fun u => ?_
      change (if (10 : ℝ) = b then max (x - b) 0 else 0) = 0
      split_ifs with h
      exacts [h10 _ h le_rfl, rfl]
    · filter_upwards [hne (b - 2)] with u hu
      refine ite_eq_right fun h : 2 + (u : ℝ) = b => hu (by linarith)
    · refine Filter.Eventually.of_forall fun u => ?_
      change (if (10 : ℝ) = b then max (x - b) 0 else 0) = 0
      split_ifs with h
      exacts [h10 _ h le_rfl, rfl]

/-- The bids for the second unit are optimal. -/
theorem kindGain_le (k : Fin 4) {b : ℝ} (hb : 0 ≤ b) :
    kindGain (kindMarginal k) b ≤ kindGain (kindMarginal k) (kindSecond k) := by
  have key : ∀ x s : ℝ, (x = 0 ∧ s = 0) ∨ (x = 2 ∧ s = 1) ∨ (x = 8 ∧ s = 3) →
      kindGain x b ≤ kindGain x s := by
    rintro x s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> unfold kindGain <;>
      refine div_le_div_of_nonneg_right ?_ (by norm_num) <;> norm_num
    all_goals
      rcases le_total b 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith : b - 2 ≤ 0),
          max_eq_right (by linarith : b - 1 ≤ 0), max_eq_right (by linarith : b - 3 ≤ 0),
          ite_eq_right (by linarith : ¬ 10 < b)]
        norm_num
        nlinarith
      · rw [min_eq_right h1, max_eq_left (by linarith : 0 ≤ b - 1)]
        rcases le_total b 2 with h2 | h2
        · rw [max_eq_right (by linarith : b - 2 ≤ 0), max_eq_right (by linarith : b - 3 ≤ 0),
            ite_eq_right (by linarith : ¬ 10 < b)]
          norm_num
          nlinarith
        · rw [max_eq_left (by linarith : 0 ≤ b - 2)]
          rcases le_total b 3 with h3 | h3
          · rw [min_eq_left (by linarith : b - 2 ≤ 1), max_eq_right (by linarith : b - 3 ≤ 0),
              ite_eq_right (by linarith : ¬ 10 < b)]
            nlinarith
          · rw [min_eq_right (by linarith : 1 ≤ b - 2), max_eq_left (by linarith : 0 ≤ b - 3)]
            split_ifs <;> linarith
  refine key _ _ ?_
  fin_cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- **The uniform-price equilibrium.** The bids are optimal for every type among all bid vectors. -/
theorem kindBid_isBNE :
    haveI := isProbabilityMeasure_kindLaw
    ((uniformPrice (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      fun _ => kindValue).IsBNE fun _ => kindBid := by
  have := isProbabilityMeasure_kindLaw
  refine (IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn kindLaw
    measurable_kindValue measurable_kindBid (C := 10) (fun t l => ?_) Set.univ (fun t _ l => ?_)
      fun t _ l b hb => ?_)
  · have h := kind_bounds t
    fin_cases l
    · exact h.2.2.2.2
    · exact h.1.trans h.2.2.2.2
  · have h := kind_bounds t
    fin_cases l
    · exact le_rfl
    · exact h.2.2.2.1
  · have hc0 : ∀ y : KindType, 0 ≤ kindSecond y.1 := fun y => (kind_bounds y).2.1
    fin_cases l
    · have hv := fun {b : ℝ} (hb : 0 ≤ b) => unitValue_eq (P := kindLaw)
        measurable_kindSecond (c' := fun _ => 0) measurable_const hc0 (fun _ => le_rfl) 0
          (kindFirst t) hb
      change unitValue kindLaw (fun y => kindSecond y.1) (fun _ => 0) 0 (kindFirst t) b ≤
        ∫ y : KindType, unitSurplus 0 (kindFirst t) (kindFirst t) (kindSecond y.1) 0 ∂kindLaw
      rw [← (hv hb).2.2, ← integral_add (hv hb).1 (hv hb).2.1]
      refine integral_mono ((hv hb).1.add (hv hb).2.1) (hv ((hc0 t).trans (kind_bounds t).1)).1
        fun y => ?_
      simp only [unitSurplus, unitTie, Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul,
        add_zero]
      rcases lt_trichotomy (kindSecond y.1) b with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.ne]
        split_ifs with h'
        · linarith
        · linarith
      · rw [ite_eq_right h.not_lt, ite_eq_left h, h]
        split_ifs with h'
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
      · rw [ite_eq_right h.not_gt, ite_eq_right h.ne']
        split_ifs with h' <;> linarith
    · have hx : kindMarginal t.1 ≤ 10 := (kind_bounds t).2.2.1.trans (kind_bounds t).2.2.2.2
      have hv := unitValue_eq (P := kindLaw) measurable_kindFirst measurable_kindSecond
        (fun t => (kind_bounds t).2.1.trans (kind_bounds t).1) (fun t => (kind_bounds t).2.1) 1
          (kindMarginal t.1) hb
      change unitValue kindLaw kindFirst (fun y => kindSecond y.1) 1 (kindMarginal t.1) b ≤
        ∫ y : KindType, unitSurplus 1 (kindMarginal t.1) (kindSecond t.1) (kindFirst y)
          (kindSecond y.1) ∂kindLaw
      rw [← hv.2.2, (kindGain_eq hb hx).1, (kindGain_eq hb hx).2, add_zero,
        (kindGain_eq (hc0 t) hx).1]
      exact kindGain_le t.1 hb

end Krishna.MultiunitPrivate
