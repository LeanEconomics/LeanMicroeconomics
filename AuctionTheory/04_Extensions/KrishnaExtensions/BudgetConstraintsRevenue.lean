/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.BudgetConstraintsFirstPrice

/-!
# Budget constraints and the comparison of revenues

Krishna, *Auction Theory*, §4.2.3 (p. 45) and the claim `β(x) < x` on p. 44.

* `claim_4_2_f`: `β(x) < x` for `x > 0`, if low types have positive probability.
* `claim_4_2_g`: `L^I(x) ⊂ L^II(x)` and `F^I(x) ≤ F^II(x)`, so that `F^I` dominates `F^II`.
* `claim_4_2_h`: `F^I(x) < F^II(x)` for all `x ∈ (0, 1)`, if the types have full support.
* `proposition_4_3`: the first-price auction has the greater expected revenue, if budgets bind with
  positive probability, that is, `Prob[W < X] > 0`. This condition is necessary
  (`proposition_4_3_iff`); without it the two revenues are equal.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ} {β : ℝ → ℝ}

/-! ### The comparison of `F^I` and `F^II` -/

theorem firstBudgetBid_le_rich {t : ℝ × ℝ} (ht : t ∈ typeSquare) :
    firstBudgetBid β t ≤ richBid β t.1 := min_le_min le_rfl ht.2.2

/-- **p. 45** (Krishna): `L^I(z) ⊂ L^II(z)`, if the type `(z, 1)` does not bid more than his
value. -/
theorem typesBelow_subset {P : ℝ → ℝ} (hP : BudgetOptimal P β) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hle : richBid β z ≤ z) {t : ℝ × ℝ} (ht : t ∈ typeSquare)
    (h : t ∈ typesBelow (firstBudgetBid β) z) : t ∈ typesBelow secondBudgetBid z := by
  rw [equation_4_9 hz.2]
  have h' : min (β t.1) t.2 < richBid β z := h
  rcases min_lt_iff.1 h' with h1 | h1
  · refine (min_le_left t.1 t.2).trans_lt ((hP.rich_strictMono.lt_iff_lt ht.1 hz).1 ?_)
    exact (min_le_left _ _).trans_lt h1
  · exact (min_le_right t.1 t.2).trans_lt (h1.trans_le hle)

/-- The probability that the bid of type `(z, 1)` wins is `F^I(z)^{N-1}`. -/
theorem IsBudgetEq.prob_eq [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) =
      outbidProb μ (firstBudgetBid β) z ^ (Fintype.card ι - 1) := by
  rw [(equation_4_14 h (hβ.budgetOptimal h) hz).1]

/-- If `F^I(z) > 0` the type `(z, 1)` bids at most `z`. -/
theorem IsBudgetEq.rich_le [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hF : 0 < outbidProb μ (firstBudgetBid β) z) : richBid β z ≤ z := by
  refine (hβ.budgetOptimal h).rich_le hz ?_
  simp only [hβ.prob_eq h hz]
  exact pow_pos hF _

/-- **p. 45** (Krishna): `L^I(z) ⊂ L^II(z)` up to a set of types of probability zero, and
`F^I(z) ≤ F^II(z)`, for all `z ∈ [0, 1]`: "`F^I` stochastically dominates `F^II`". -/
theorem claim_4_2_g [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) z → t ∈ typesBelow secondBudgetBid z) ∧
      outbidProb μ (firstBudgetBid β) z ≤ outbidProb μ secondBudgetBid z := by
  have h1 : ∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) z → t ∈ typesBelow secondBudgetBid z := by
    rcases (measureReal_nonneg : 0 ≤ outbidProb μ (firstBudgetBid β) z).eq_or_lt with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0.symm)]
        with t ht ht'
      exact absurd ht' ht
    · filter_upwards [h.mem] with t ht ht'
      exact typesBelow_subset (hβ.budgetOptimal h) hz (hβ.rich_le h hz h0) ht ht'
  exact ⟨h1, ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h1)⟩

/-- `F^II` is nondecreasing on `[0, 1]`. -/
theorem outbidProb_second_mono [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    outbidProb μ secondBudgetBid a ≤ outbidProb μ secondBudgetBid b := by
  rw [outbidProb, outbidProb, equation_4_9 (hab.trans hb), equation_4_9 hb]
  exact measureReal_mono fun t (ht : min t.1 t.2 < a) => ht.trans_le hab

/-- **p. 44** (Krishna): "it must be that `β(x) < x`, otherwise a bidder of type `x < w` would
deviate by bidding slightly less." This holds for all `x ∈ (0, 1]` if types with a small value or a
small budget have positive probability. In general a type that never wins can bid more than his
value, and at `x = 0` the inequality is an equality. -/
theorem claim_4_2_f [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hlow : ∀ z, 0 < z → μ {t | min t.1 t.2 < z} ≠ 0) :
    β 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < outbidProb μ (firstBudgetBid β) x ∧ β x < x := by
  have hP := hβ.budgetOptimal h
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < outbidProb μ (firstBudgetBid β) x := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    refine lt_of_le_of_ne measureReal_nonneg fun e => ?_
    have h1 := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 e.symm)
    have hr : 0 < richBid β x := (hP.rich_mem h0I).1.trans_lt (hP.rich_strictMono h0I hxI hx.1)
    refine hlow (min x (richBid β x)) (lt_min hx.1 hr) (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h.mem, h1] with t ht ht1 hmin
    have hmin' : min t.1 t.2 < min x (richBid β x) := hmin
    refine ht1 (show firstBudgetBid β t < richBid β x from ?_)
    rcases min_lt_iff.1 hmin' with h2 | h2
    · exact (firstBudgetBid_le_rich ht).trans_lt
        (hP.rich_strictMono ht.1 hxI (h2.trans_le (min_le_left _ _)))
    · exact (min_le_right _ _).trans_lt (h2.trans_le (min_le_right _ _))
  have hlt : ∀ x ∈ Set.Ioc (0 : ℝ) 1, β x < x := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hyI : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
    have h1 := hP.payoff_increment hyI hxI
    have h2 := hP.payoff_nonneg hyI
    have h3 : 0 < (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β (x / 2))) ^
        (Fintype.card ι - 1) * (x - x / 2) := by
      rw [hβ.prob_eq h hyI]
      exact mul_pos (pow_pos (hF _ ⟨by linarith [hx.1], hyI.2⟩) _) (by linarith [hx.1])
    have h4 : richBid β x < x := sub_pos.1 (pos_of_mul_pos_right
      (lt_of_lt_of_le (by linarith) h1 |>.trans_le (sub_le_self _ h2)) (hP.nonneg _))
    exact (min_lt_iff.1 h4).resolve_right (not_lt.2 hx.2)
  refine ⟨le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hβ.nonneg 0 h0I),
    fun x hx => ⟨hF x hx, hlt x hx⟩⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have h1 := hβ.strictMono h0I ⟨hm.le, min_le_right _ _⟩ hm
  linarith [hlt _ ⟨hm, min_le_right _ _⟩, min_le_left ε 1]

/-- The types have full support in `[0, 1]²`. -/
def FullSupport (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 ≤ c → c < d → d ≤ 1 →
    μ (Set.Ioo a b ×ˢ Set.Ioo c d) ≠ 0

/-- A law with a positive density on `(0, 1)²` has full support. -/
theorem fullSupport_of_density {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 < f t) :
    FullSupport ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) := by
  intro a b c d ha hab hb hc hcd hd
  have hm : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ typeSquare := fun t ht =>
    ⟨⟨ha.trans ht.1.1.le, ht.1.2.le.trans hb⟩, ⟨hc.trans ht.2.1.le, ht.2.2.le.trans hd⟩⟩
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, Set.inter_eq_left.2 hsub]
  refine (setLIntegral_pos_iff hf.ennreal_ofReal).2 ?_ |>.ne'
  have : (Function.support fun t => ENNReal.ofReal (f t)) ∩ Set.Ioo a b ×ˢ Set.Ioo c d =
      Set.Ioo a b ×ˢ Set.Ioo c d := by
    refine Set.inter_eq_right.2 fun t ht => ?_
    exact (ENNReal.ofReal_pos.2 (hpos t ⟨⟨ha.trans_lt ht.1.1, ht.1.2.trans_le hb⟩,
      ⟨hc.trans_lt ht.2.1, ht.2.2.trans_le hd⟩⟩)).ne'
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
    (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne'

/-- **p. 45** (Krishna): `F^I(x) < F^II(x)` for all `x ∈ (0, 1)`. This needs types with full
support; in general the inequality is weak (`claim_4_2_g`). -/
theorem claim_4_2_h [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hfull : FullSupport μ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    β x < x ∧ outbidProb μ (firstBudgetBid β) x < outbidProb μ secondBudgetBid x := by
  have hP := hβ.budgetOptimal h
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hlow : ∀ z, 0 < z → μ {t | min t.1 t.2 < z} ≠ 0 := fun z hz h0 => by
    have hm : 0 < min z 1 := lt_min hz one_pos
    refine hfull 0 (min z 1) 0 1 le_rfl hm (min_le_right _ _) le_rfl one_pos le_rfl
      (measure_mono_null (fun t ht => ?_) h0)
    exact (min_le_left t.1 t.2).trans_lt (ht.1.2.trans_le (min_le_left _ _))
  have hlt := ((claim_4_2_f h hβ hlow).2 x ⟨hx.1, hx.2.le⟩).2
  have hr : richBid β x < x := (min_le_left _ _).trans_lt hlt
  refine ⟨hlt, ?_⟩
  set R := Set.Ioo x 1 ×ˢ Set.Ioo (richBid β x) x with hR
  have hRm : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRpos : 0 < μ.real R := ENNReal.toReal_pos
    (hfull x 1 _ x hx.1.le hx.2 le_rfl (hP.rich_mem hxI).1 hr hx.2.le) (measure_ne_top _ _)
  have hdisj : Disjoint (typesBelow (firstBudgetBid β) x) R := by
    refine Set.disjoint_left.2 fun t ht htR => ?_
    have h1 : min (β t.1) t.2 < richBid β x := ht
    have h2 : richBid β x < richBid β t.1 :=
      hP.rich_strictMono hxI ⟨hx.1.le.trans htR.1.1.le, htR.1.2.le⟩ htR.1.1
    exact absurd h1 (not_lt.2 (le_min (h2.le.trans (min_le_left _ _)) htR.2.1.le))
  have hsub : ∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) x ∪ R →
      t ∈ typesBelow secondBudgetBid x := by
    filter_upwards [(claim_4_2_g h hβ hxI).1] with t ht htu
    rcases htu with h1 | h1
    · exact ht h1
    · rw [equation_4_9 hx.2.le]
      exact (min_le_right t.1 t.2).trans_lt h1.2.2
  have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have h2 := measureReal_union (μ := μ) hdisj hRm
  rw [measureReal_def] at h2
  rw [h2] at h1
  change outbidProb μ (firstBudgetBid β) x + μ.real R ≤ outbidProb μ secondBudgetBid x at h1
  linarith

/-! ### When the comparison is strict -/

/-- If `F^I = F^II` almost everywhere on `(0, 1)`, budgets are almost surely at least as large as
values. -/
theorem budget_not_binding [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β)
    (hae : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Set.Ioo (0 : ℝ) 1 →
      outbidProb μ (firstBudgetBid β) z = outbidProb μ secondBudgetBid z) :
    μ {t | t.2 < t.1} = 0 := by
  have hP := hβ.budgetOptimal h
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  -- a point of equality between any two rational numbers
  have hex : ∀ p q : ℚ, 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 → ∃ z ∈ Set.Ioo (p : ℝ) q,
      outbidProb μ (firstBudgetBid β) z = outbidProb μ secondBudgetBid z := by
    rintro p q ⟨hp, hpq, hq⟩
    by_contra hn
    push Not at hn
    have h0 : volume (Set.Ioo (p : ℝ) q) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun z hz hz' => ?_)
      exact hn z hz' (hz ⟨hp.trans_lt hz'.1, hz'.2.trans_le hq⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
    exact absurd hpq (not_lt.2 (by exact_mod_cast h0))
  choose τ hτ hτe using hex
  have hτI : ∀ p q hpq, τ p q hpq ∈ Set.Icc (0 : ℝ) 1 := fun p q hpq =>
    ⟨hpq.1.trans (hτ p q hpq).1.le, (hτ p q hpq).2.le.trans hpq.2.2⟩
  have hB := aemeasurable_firstBudgetBid h hβ.strictMono.monotoneOn
  -- there the two sets of types agree almost surely
  have h1 : ∀ᵐ t ∂μ, ∀ p q hpq, t ∈ typesBelow secondBudgetBid (τ p q hpq) →
      t ∈ typesBelow (firstBudgetBid β) (τ p q hpq) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 fun hpq => ?_
    have h2 := (claim_4_2_g h hβ (hτI p q hpq)).1
    have h3 : μ (typesBelow secondBudgetBid (τ p q hpq)) ≤
        μ (typesBelow (firstBudgetBid β) (τ p q hpq)) :=
      ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (hτe p q hpq)).ge
    have h4 : NullMeasurableSet (typesBelow (firstBudgetBid β) (τ p q hpq)) μ :=
      hB.nullMeasurableSet_preimage measurableSet_Iio
    filter_upwards [ae_eq_of_ae_subset_of_measure_ge (s := typesBelow (firstBudgetBid β) _)
      h2 h3 h4 (measure_ne_top _ _)] with t ht ht'
    exact ht.mpr ht'
  have h2 : ∀ᵐ t ∂μ, ∀ r : ℚ, (r : ℝ) ≤ 1 → outbidProb μ secondBudgetBid r = 0 →
      ¬ min t.1 t.2 < (r : ℝ) := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun hr => ae_all_iff.2 fun h0 => ?_
    have := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0)
    rwa [equation_4_9 hr] at this
  -- all binding budgets are equal to one number
  set S : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ outbidProb μ secondBudgetBid s = 0} with hS
  have hSb : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h.mem, h1, h2, measure_eq_zero_iff_ae_notMem.1 (h.budget_null (sSup S))]
    with t ht ht1 ht2 ht3 hwx
  have hwx' : t.2 < t.1 := hwx
  have hmin : min t.1 t.2 = t.2 := min_eq_right hwx'.le
  -- the type `(w, 1)` has the payoff `0`
  have hU : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β t.2)) ^ (Fintype.card ι - 1) *
      (t.2 - richBid β t.2) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_min hwx' (show t.2 < t.2 + ε by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    have hpq : 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 :=
      ⟨ht.2.1.trans hp1.le, by exact_mod_cast hq1, (hq2.le.trans (min_le_left _ _)).trans ht.1.2⟩
    have hz := hτ p q hpq
    have hzI := hτI p q hpq
    set z := τ p q hpq
    have hwz : t.2 < z := hp1.trans hz.1
    have hzx : z < t.1 := hz.2.trans (hq2.trans_le (min_le_left _ _))
    have hzε : z < t.2 + ε := hz.2.trans (hq2.trans_le (min_le_right _ _))
    have h3 : min (β t.1) t.2 < richBid β z :=
      ht1 p q hpq (by rw [equation_4_9 hzI.2]; exact hmin.trans_lt hwz)
    have h4 : t.2 < richBid β z := (min_lt_iff.1 h3).resolve_left fun h5 =>
      absurd (hP.rich_strictMono hzI ht.1 hzx) (not_lt.2 ((min_le_left _ _).trans h5.le))
    have h5 := hP.payoff_increment ht.2 hzI
    have h6 := mul_nonneg (hP.nonneg (richBid β t.2)) (sub_nonneg.2 hwz.le)
    have h7 : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) *
        (z - richBid β z) ≤ ε := by
      rcases le_total 0 (z - richBid β z) with h8 | h8
      · exact (mul_le_of_le_one_left h8 (hP.le_one _)).trans (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hP.nonneg _) h8).trans hε.le
    linarith
  -- so no type has `min{X, W}` below `w`
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, s < t.2 → outbidProb μ secondBudgetBid s = 0 := by
    intro s hs hsw
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hsw
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    have hpq : 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 :=
      ⟨hs.1.trans hp1.le, by exact_mod_cast hq1, hq2.le.trans ht.2.2⟩
    have hz := hτ p q hpq
    have hzI := hτI p q hpq
    have hze := hτe p q hpq
    set z := τ p q hpq
    have h3 := hP.payoff_increment hzI ht.2
    have h4 := hP.payoff_nonneg hzI
    have h5 : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) =
        0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_left (b := t.2 - z) (by linarith) ?_) (hP.nonneg _)
      exact sub_pos.2 (hz.2.trans hq2)
    rw [hβ.prob_eq h hzI, pow_eq_zero_iff hN, hze] at h5
    exact le_antisymm (h5 ▸ outbidProb_second_mono (hp1.trans hz.1).le hzI.2) measureReal_nonneg
  refine ht3 (le_antisymm ?_ ?_)
  · by_contra hn
    push Not at hn
    have h0 : 0 ≤ sSup S := Real.sSup_nonneg fun s hs => hs.1.1
    have hm : (sSup S + t.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have := le_csSup hSb (show (sSup S + t.2) / 2 ∈ S from ⟨hm, hzero _ hm (by linarith)⟩)
    linarith
  · by_contra hn
    push Not at hn
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty] at hn
      linarith [ht.2.1]
    · obtain ⟨s, hs, hws⟩ := exists_lt_of_lt_csSup hne hn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hws
      refine ht2 r (hr2.le.trans hs.1.2) (le_antisymm ?_ measureReal_nonneg) (hmin.trans_lt hr1)
      exact hs.2 ▸ outbidProb_second_mono hr2.le hs.1.2

/-! ### Proposition 4.3 -/

/-- The expected revenue of the second-price auction in terms of `F^II`. -/
theorem secondPrice_budgetRevenue [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
      ∫ t in (0 : ℝ)..1, secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t) := by
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  rw [(equation_4_12 h).1, integral_second_eq h2.mem Fintype.one_lt_card]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [h2.real_Iic, (claim_4_2_b h ht.2).1]

/-- **Proposition 4.3** (Krishna, p. 45), with the exact condition for a strict inequality. If the
first-price auction has a symmetric equilibrium of the form `B^I(x, w) = min{β(x), w}`, its expected
revenue is at least that of the second-price auction. It is greater if and only if budgets are below
values with positive probability. -/
theorem proposition_4_3_iff [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid ≤
        budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) ∧
      (budgetRevenue (secondPrice ι 0) μ secondBudgetBid <
        budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) ↔ μ {t | t.2 < t.1} ≠ 0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hP := hβ.budgetOptimal h
  have hF1 : ∀ z, outbidProb μ (firstBudgetBid β) z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hF2 : ∀ z, outbidProb μ secondBudgetBid z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hanti := secondTail_strictAntiOn hN
  have hm1 : MonotoneOn (outbidProb μ (firstBudgetBid β)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro a ha b hb hab
    exact measureReal_mono fun t (ht : _ < richBid β a) =>
      ht.trans_le (hP.rich_strictMono.monotoneOn ha hb hab)
  have hm2 : MonotoneOn (outbidProb μ secondBudgetBid) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun a _ b hb hab => outbidProb_second_mono hab hb.2
  have hi1 : IntervalIntegrable (fun t => secondTail (Fintype.card ι)
      (outbidProb μ (firstBudgetBid β) t)) volume 0 1 :=
    AntitoneOn.intervalIntegrable fun a ha b hb hab =>
      hanti.antitoneOn (hF1 a) (hF1 b) (hm1 ha hb hab)
  have hi2 : IntervalIntegrable (fun t => secondTail (Fintype.card ι)
      (outbidProb μ secondBudgetBid t)) volume 0 1 :=
    AntitoneOn.intervalIntegrable fun a ha b hb hab =>
      hanti.antitoneOn (hF2 a) (hF2 b) (hm2 ha hb hab)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t) ≤
      secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) := fun t ht =>
    hanti.antitoneOn (hF1 t) (hF2 t) (claim_4_2_g h hβ ht).2
  rw [secondPrice_budgetRevenue h, (equation_4_15 h hβ).2]
  have hle' := intervalIntegral.integral_mono_on zero_le_one hi2 hi1 hle
  refine ⟨hle', fun hlt h0 => ?_, fun h0 => lt_of_le_of_ne hle' fun e => h0 ?_⟩
  · -- without binding budgets the two distribution functions agree
    refine hlt.ne (intervalIntegral.integral_congr fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine congrArg (secondTail _) (le_antisymm ?_ (claim_4_2_g h hβ ht).2)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    change ∀ᵐ s ∂μ, s ∈ typesBelow secondBudgetBid t → s ∈ typesBelow (firstBudgetBid β) t
    filter_upwards [h.mem, measure_eq_zero_iff_ae_notMem.1 h0] with s hs hs0 hst
    rw [equation_4_9 ht.2] at hst
    have h1 : min s.1 s.2 = s.1 := min_eq_left (not_lt.1 hs0)
    have h2 : s.1 < t := h1 ▸ (show min s.1 s.2 < t from hst)
    exact (firstBudgetBid_le_rich hs).trans_lt (hP.rich_strictMono hs.1 ht h2)
  · refine budget_not_binding h hβ ?_
    have h1 : ∫ t in (0 : ℝ)..1, (secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) -
        secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t)) = 0 := by
      rw [intervalIntegral.integral_sub hi1 hi2, e, sub_self]
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        sub_nonneg.2 (hle t ⟨ht.1.le, ht.2⟩))) (hi1.sub hi2).1).1 h1
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h2] with t ht htI
    have h3 := sub_eq_zero.1 (ht ⟨htI.1, htI.2.le⟩)
    exact hanti.injOn (hF1 t) (hF2 t) h3

/-- **Proposition 4.3** (Krishna, p. 45). Suppose that budgets bind with positive probability:
`Prob[W < X] > 0`. If the first-price auction has a symmetric equilibrium of the form
`B^I(x, w) = min{β(x), w}`, with an increasing `β`, then its expected revenue is greater than the
expected revenue of the second-price auction. The number of bidders, the law of the types on
`[0, 1]²` with a density, and the size of the penalty are arbitrary; `β` need not be continuous. -/
theorem proposition_4_3 [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hbind : μ {t | t.2 < t.1} ≠ 0) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid <
      budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) :=
  (proposition_4_3_iff h hβ).2.2 hbind

end Krishna.Extensions
