/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DemandReduction
import KrishnaMultiunitPrivate.UniformPricePayoffs
import KrishnaMultiunitPrivate.WeakEquivalences

/-!
# The expected payoff in the uniform-price auction and its derivative

Krishna, *Auction Theory*, §13.4.1 (pp. 192-193).

* `claim_13_payoff_units`: the interim payoff in the uniform-price auction for any number of units
  and bidders, in terms of the distribution functions of the competing bids; no densities are
  needed.
* `claim_13_payoff_regions`: with two units, the payoff `Π(b, x)` as the sum of the two integrals on
  p. 192, over the events that two units and that one unit are won.
* `claim_13_payoff_density`: the formula for `Π(b, x)` on p. 193, if `c_1` and `c_2` have densities.
* `equation_13_5`: the derivative of `Π` with respect to `b_2`. Only `H_1` has to be differentiable.
* `claim_13_derivative_at_value`: at `b_2 = x_2` the derivative is `-(H_2(x_2) - H_1(x_2))`, that is
  `-P(c_2 ≤ x_2 < c_1)`. It is never positive, and it is negative if and only if this probability is
  positive. Stochastic dominance of `H_1` over `H_2` alone does not imply this, see `problem_13_3`,
  where `H_1 = H_2` is possible. `claim_13_derivative_neg`: the probability is positive if the first
  bids of the rivals are truthful and the values have full support.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-! ### The interim payoff -/

/-- The `(k + 1)`-th highest of the bids of the rivals of bidder `i` at the signals `x`. -/
noncomputable def rivalBid (β : ∀ i, X i → BidVec K) (i : ι) (k : Fin K) (x : ∀ j, X j) : ℝ :=
  competing (fun j => (β j (x j)).1) i k

omit [Nontrivial ι] [(i : ι) → MeasurableSpace (X i)] in
theorem competing_bidsWith (β : ∀ i, X i → BidVec K) (i : ι) (a : BidVec K) (x : ∀ j, X j)
    (k : Fin K) : competing (bidsWith (playAt β x) i a) i k = rivalBid β i k x :=
  congrFun (competing_congr fun _ hj => bidsWith_of_ne _ hj a) k

omit [(i : ι) → MeasurableSpace (X i)] in
theorem rivalBid_nonneg (β : ∀ i, X i → BidVec K) (i : ι) (k : Fin K) (x : ∀ j, X j) :
    0 ≤ rivalBid β i k x := competing_nonneg (fun j => (β j (x j)).2.2) i k

omit [Nontrivial ι] in
theorem measurable_rivalBid {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) (i : ι)
    (k : Fin K) : Measurable (rivalBid β i k) :=
  (measurable_competing i k).comp (measurable_pi_iff.2 fun j =>
    measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j)))

variable [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} {β : ∀ i, X i → BidVec K}

/-- **p. 193** (Krishna), for any number of units and bidders and without densities: suppose that a
bidder of type `t` submits the bids `a`, and that almost surely there are no ties. With the units
numbered from `0`, his expected payoff is the sum over the units `l` of
`P(c^l < a_l) (x_l - a_l) + (l + 1) ∫₀^{a_l} P(c^l ≤ z) dz - l ∫₀^{a_l} P(c^{l-1} ≤ z) dz`,
where `c^l` is the competing bid to be defeated for unit `l`. -/
theorem claim_13_payoff_units (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (i : ι) (t : X i) (a : BidVec K)
    (hties : ∀ᵐ x ∂(Measure.pi μ), ∀ l, rivalBid β i (Fin.rev l) x ≠ a.1 l) :
    ((uniformPrice ι K).privateGame (SignalStructure.indep μ) val).interim β i t a =
      ∑ l : Fin K, ((Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} *
        ((val i t).1 l - a.1 l) +
        ((l : ℕ) + 1) * (∫ z in (0 : ℝ)..a.1 l,
          (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ z}) -
        (l : ℕ) * ∫ z in (0 : ℝ)..a.1 l, (Measure.pi μ).real
          {x | rivalBid β i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩) x ≤ z}) := by
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ]
  have h1 := fun l : Fin K => integral_unitSurplus (P := Measure.pi μ)
    (measurable_rivalBid hβ i (Fin.rev l))
    (measurable_rivalBid hβ i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩))
    (Filter.Eventually.of_forall (rivalBid_nonneg β i _))
    (Filter.Eventually.of_forall (rivalBid_nonneg β i _)) l ((val i t).1 l) (a.2.2 l)
  have h2 : ∀ᵐ x ∂(Measure.pi μ), (uniformPrice ι K).payoff (bidsWith (playAt β x) i a) i
      (totalValue (val i t).1) = ∑ l : Fin K, unitSurplus l ((val i t).1 l) (a.1 l)
        (rivalBid β i (Fin.rev l) x)
        (rivalBid β i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩) x) := by
    filter_upwards [hties] with x hx
    rw [uniformPrice_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
      rw [competing_bidsWith, bidsWith_self]; exact hx l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [competing_bidsWith, bidsWith_self]
    unfold unitSurplus
    congr 1
    by_cases hl : (l : ℕ) = 0
    · simp [hl]
    · simp only [prevBid, hl, ↓reduceIte, competing_bidsWith]
  rw [integral_congr_ae h2, integral_finsetSum _ fun l _ => (h1 l).1]
  exact Finset.sum_congr rfl fun l _ => (h1 l).2

/-! ### Two units -/

/-- The expected payoff from the bids `(b₁, b₂)` for two units with the values `(x₁, x₂)` in terms
of the distribution functions `H₁` and `H₂` of the competing bids `c_1 ≥ c_2`. -/
noncomputable def twoUnitPayoff (H₁ H₂ : ℝ → ℝ) (x₁ x₂ b₁ b₂ : ℝ) : ℝ :=
  H₂ b₁ * (x₁ - b₁) + (∫ z in (0 : ℝ)..b₁, H₂ z) + H₁ b₂ * (x₂ - b₂) +
    2 * (∫ z in (0 : ℝ)..b₂, H₁ z) - ∫ z in (0 : ℝ)..b₂, H₂ z

variable {val₂ : ∀ i, X i → BidVec 2} {β₂ : ∀ i, X i → BidVec 2}

/-- **p. 192** (Krishna): with two units, the expected payoff is the sum of
`∫ (x_1 + x_2 - 2 c_1)` over the event `c_1 < b_2` and of `∫ (x_1 - max {b_2, c_2})` over the event
`c_2 < b_1`, `c_1 > b_2`. -/
theorem claim_13_payoff_regions (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      ∫ x, ({x | rivalBid β₂ i 0 x < a.1 1}.indicator (fun x =>
          (val₂ i t).1 0 + (val₂ i t).1 1 - 2 * rivalBid β₂ i 0 x) x +
        {x | rivalBid β₂ i 1 x < a.1 0 ∧ a.1 1 < rivalBid β₂ i 0 x}.indicator (fun x =>
          (val₂ i t).1 0 - max (a.1 1) (rivalBid β₂ i 1 x)) x) ∂(Measure.pi μ) := by
  rw [interim_eq_integral uniformPrice_isMeasurable μ hval hβ]
  refine integral_congr_ae ?_
  filter_upwards [hties] with x hx
  have h10 : rivalBid β₂ i 1 x ≤ rivalBid β₂ i 0 x := competing_antitone _ i (by decide)
  have ha : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  rw [uniformPrice_payoff_eq_units (bidsWith_antitone _ i a) i _ fun l => by
    rw [competing_bidsWith, bidsWith_self]
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
    · exact hx.2
    · exact hx.1]
  rw [Fin.sum_univ_two, competing_bidsWith, competing_bidsWith, bidsWith_self]
  have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have hp : prevBid (bidsWith (playAt β₂ x) i a) i 1 = rivalBid β₂ i 1 x := by
    rw [← competing_bidsWith β₂ i a x]; rfl
  rw [hr0, hr1, hp]
  unfold unitSurplus
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one]
  push_cast
  rcases lt_or_gt_of_ne hx.1 with h1 | h1
  · have h2 : rivalBid β₂ i 1 x < a.1 0 := (h10.trans_lt h1).trans_le ha
    have h3 : max (a.1 1 - rivalBid β₂ i 1 x) 0 = a.1 1 - rivalBid β₂ i 1 x :=
      max_eq_left (by linarith)
    simp only [h1, h2, not_lt.2 h1.le, and_false, ↓reduceIte, h3]
    ring
  · rcases lt_or_gt_of_ne hx.2 with h2 | h2
    · have h3 : max (a.1 1) (rivalBid β₂ i 1 x) =
          rivalBid β₂ i 1 x + max (a.1 1 - rivalBid β₂ i 1 x) 0 := by
        rw [← max_add_add_left]; simp
      simp only [h1, h2, not_lt.2 h1.le, and_self, ↓reduceIte, h3]
      ring
    · have h3 : max (a.1 1 - rivalBid β₂ i 1 x) 0 = 0 := max_eq_right (by linarith)
      simp only [not_lt.2 h1.le, not_lt.2 h2.le, false_and, ↓reduceIte, h3]
      ring

/-- **p. 193** (Krishna), without densities: with two units the expected payoff is `twoUnitPayoff`,
where `H₁` and `H₂` are the distribution functions of the competing bids `c_1` and `c_2`. -/
theorem claim_13_payoff_two (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2)
    (hties : ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i 0 x ≠ a.1 1 ∧ rivalBid β₂ i 1 x ≠ a.1 0) :
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      twoUnitPayoff (fun z => (Measure.pi μ).real {x | rivalBid β₂ i 0 x ≤ z})
        (fun z => (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ z})
        ((val₂ i t).1 0) ((val₂ i t).1 1) (a.1 0) (a.1 1) := by
  rw [claim_13_payoff_units μ hval hβ i t a (by
    filter_upwards [hties] with x hx l
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
    · exact hx.2
    · exact hx.1), Fin.sum_univ_two]
  have h1 : (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} =
      (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ a.1 0} := measureReal_congr (by
    filter_upwards [hties] with x hx
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.2⟩)
  have h2 : (Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} =
      (Measure.pi μ).real {x | rivalBid β₂ i 0 x ≤ a.1 1} := measureReal_congr (by
    filter_upwards [hties] with x hx
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hx.1⟩)
  change (Measure.pi μ).real {x | rivalBid β₂ i 1 x < a.1 0} * _ + (((0 : ℕ) : ℝ) + 1) * _ -
    ((0 : ℕ) : ℝ) * _ + ((Measure.pi μ).real {x | rivalBid β₂ i 0 x < a.1 1} * _ +
      (((1 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..a.1 1, (Measure.pi μ).real
        {x | rivalBid β₂ i 0 x ≤ z}) - ((1 : ℕ) : ℝ) * ∫ z in (0 : ℝ)..a.1 1,
          (Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ z}) = _
  rw [h1, h2]
  unfold twoUnitPayoff
  push_cast
  ring

/-! ### Densities -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- The distribution function `H` of a nonnegative random variable with the density `h`, and
`∫₀ᵇ H(z) dz = b H(b) - ∫₀ᵇ y h(y) dy`. -/
theorem density_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) {h : ℝ → ℝ} (hh : Measurable h)
    (hh0 : ∀ y, 0 ≤ h y) (hd : P.map Y = volume.withDensity fun y => ENNReal.ofReal (h y))
    {b : ℝ} (hb : 0 ≤ b) :
    P.real {w | Y w ≤ b} = (∫ y in (0 : ℝ)..b, h y) ∧
      ∫ z in (0 : ℝ)..b, P.real {w | Y w ≤ z} =
        b * (∫ y in (0 : ℝ)..b, h y) - ∫ y in (0 : ℝ)..b, y * h y := by
  -- integrals over the event `Y ≤ b`
  have key : ∀ g : ℝ → ℝ, Measurable g →
      ∫ w, {w | Y w ≤ b}.indicator (fun w => g (Y w)) w ∂P = ∫ y in (0 : ℝ)..b, h y * g y := by
    intro g hg
    have h1 : ∫ w, {w | Y w ≤ b}.indicator (fun w => g (Y w)) w ∂P =
        ∫ y, (Set.Iic b).indicator g y ∂(P.map Y) := by
      rw [integral_map hY.aemeasurable
        (hg.indicator measurableSet_Iic).aestronglyMeasurable]
      rfl
    have h2 : ∀ᵐ y ∂(P.map Y), (Set.Iic b).indicator g y = (Set.Ioc 0 b).indicator g y := by
      have h3 : ∀ᵐ y ∂(P.map Y), 0 ≤ y :=
        (ae_map_iff hY.aemeasurable (measurableSet_le measurable_const measurable_id)).2 h0
      have h4 : ∀ᵐ y ∂(P.map Y), y ≠ 0 := by
        rw [hd]
        exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)
      filter_upwards [h3, h4] with y h5 h6
      have h7 : 0 < y := lt_of_le_of_ne h5 h6.symm
      simp [Set.indicator_apply, h7]
    rw [h1, integral_congr_ae h2, hd, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hb,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hh.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    simp only [ENNReal.toReal_ofReal (hh0 y), smul_eq_mul]
  have hint : IntervalIntegrable h volume 0 b := by
    have h1 : Integrable h volume := by
      refine ⟨hh.aestronglyMeasurable, ?_⟩
      have h2 : ∫⁻ y, ENNReal.ofReal (h y) = 1 := by
        have h3 : IsProbabilityMeasure (P.map Y) := 
          (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
        have h4 := h3.measure_univ
        rwa [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h4
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hh0), h2]
      exact ENNReal.one_lt_top
    exact h1.intervalIntegrable
  constructor
  · have h1 := key (fun _ => 1) measurable_const
    rw [integral_indicator_const _ (measurableSet_le hY measurable_const), smul_eq_mul,
      mul_one] at h1
    simpa using h1
  · rw [← (integral_max_sub hY h0 hb).2]
    have h1 := key (fun y => b - y) (measurable_const.sub measurable_id)
    have h2 : ∀ w, max (b - Y w) 0 = {w | Y w ≤ b}.indicator (fun w => b - Y w) w := fun w => by
      by_cases hw : Y w ≤ b
      · rw [Set.indicator_of_mem (show w ∈ {w | Y w ≤ b} from hw), max_eq_left (by linarith)]
      · rw [Set.indicator_of_notMem (show w ∉ {w | Y w ≤ b} from hw),
          max_eq_right (by linarith)]
    simp only [h2]
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hint.const_mul b) (hint.continuousOn_mul (g := fun y => y) continuousOn_id)]
    exact intervalIntegral.integral_congr fun y _ => by ring

/-- **p. 193** (Krishna): if the competing bids `c_1` and `c_2` have the densities `h_1` and `h_2`
and the distribution functions `H_1` and `H_2`, the expected payoff from the bids `(b_1, b_2)` is
`H_1(b_2) (x_1 + x_2) - 2 ∫₀^{b_2} c h_1(c) dc + [H_2(b_1) - H_1(b_2)] x_1`
`- [H_2(b_2) - H_1(b_2)] b_2 - ∫_{b_2}^{b_1} c h_2(c) dc`. -/
theorem claim_13_payoff_density (hval : ∀ i, Measurable (val₂ i)) (hβ : ∀ i, Measurable (β₂ i))
    (i : ι) (t : X i) (a : BidVec 2) {h₁ h₂ : ℝ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (h₁0 : ∀ y, 0 ≤ h₁ y) (h₂0 : ∀ y, 0 ≤ h₂ y)
    (hd₁ : (Measure.pi μ).map (rivalBid β₂ i 0) =
      volume.withDensity fun y => ENNReal.ofReal (h₁ y))
    (hd₂ : (Measure.pi μ).map (rivalBid β₂ i 1) =
      volume.withDensity fun y => ENNReal.ofReal (h₂ y)) :
    let H₁ := fun z => ∫ y in (0 : ℝ)..z, h₁ y
    let H₂ := fun z => ∫ y in (0 : ℝ)..z, h₂ y
    let x := (val₂ i t).1
    let b := a.1
    ((uniformPrice ι 2).privateGame (SignalStructure.indep μ) val₂).interim β₂ i t a =
      H₁ (b 1) * (x 0 + x 1) - 2 * (∫ c in (0 : ℝ)..b 1, c * h₁ c) +
        (H₂ (b 0) - H₁ (b 1)) * x 0 - (H₂ (b 1) - H₁ (b 1)) * b 1 -
          ∫ c in b 1..b 0, c * h₂ c := by
  intro H₁ H₂ x b
  have hm := fun k => measurable_rivalBid hβ i k
  have hnt : ∀ (k : Fin 2) (h : ℝ → ℝ), (Measure.pi μ).map (rivalBid β₂ i k) =
      volume.withDensity (fun y => ENNReal.ofReal (h y)) → ∀ v,
        ∀ᵐ x ∂(Measure.pi μ), rivalBid β₂ i k x ≠ v := fun k h hd v => by
    have h1 : ∀ᵐ y ∂((Measure.pi μ).map (rivalBid β₂ i k)), y ≠ v := by
      rw [hd]
      exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume v)
    exact ae_of_ae_map (hm k).aemeasurable h1
  rw [claim_13_payoff_two μ hval hβ i t a ((hnt 0 h₁ hd₁ _).and (hnt 1 h₂ hd₂ _))]
  have hn := fun k => Filter.Eventually.of_forall (f := ae (Measure.pi μ)) (rivalBid_nonneg β₂ i k)
  have f1 := density_facts (hm 0) (hn 0) hh₁ h₁0 hd₁ (a.2.2 1)
  have f2 := density_facts (hm 1) (hn 1) hh₂ h₂0 hd₂ (a.2.2 1)
  have f3 := density_facts (hm 1) (hn 1) hh₂ h₂0 hd₂ (a.2.2 0)
  have hint : ∀ u v, 0 ≤ u → 0 ≤ v → IntervalIntegrable (fun c => c * h₂ c) volume u v := by
    have h1 : Integrable h₂ volume := by
      refine ⟨hh₂.aestronglyMeasurable, ?_⟩
      have h3 : IsProbabilityMeasure ((Measure.pi μ).map (rivalBid β₂ i 1)) :=
        (Measure.isProbabilityMeasure_map_iff (hm 1).aemeasurable).2 inferInstance
      have h4 := h3.measure_univ
      rw [hd₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h4
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h₂0), h4]
      exact ENNReal.one_lt_top
    exact fun u v _ _ => h1.intervalIntegrable.continuousOn_mul (g := fun c => c)
      continuousOn_id
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (b 1) le_rfl (a.2.2 1)) (hint (b 1) (b 0) (a.2.2 1) (a.2.2 0))
  unfold twoUnitPayoff
  dsimp only
  rw [f1.1, f3.1, f1.2, f2.2, f3.2, ← h4]
  change H₂ (b 0) * (x 0 - b 0) + (b 0 * H₂ (b 0) - _) + H₁ (b 1) * (x 1 - b 1) +
    2 * (b 1 * H₁ (b 1) - _) - (b 1 * H₂ (b 1) - _) = _
  ring

/-! ### The derivative -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- **Equation (13.5)** (Krishna, p. 193): the derivative of the expected payoff with respect to the
bid for the second unit is `h_1(b_2) (x_2 - b_2) - [H_2(b_2) - H_1(b_2)]`. Here `h_1(b_2)` is the
derivative of `H_1` at `b_2`; it is enough that `H_2` is continuous there, so that `c_2` may have
atoms elsewhere. -/
theorem equation_13_5 {H₁ H₂ : ℝ → ℝ} (hm₁ : Monotone H₁) (hm₂ : Monotone H₂) {b₂ h₁ : ℝ}
    (hd : HasDerivAt H₁ h₁ b₂) (hc : ContinuousAt H₂ b₂) (x₁ x₂ b₁ : ℝ) :
    HasDerivAt (fun b => twoUnitPayoff H₁ H₂ x₁ x₂ b₁ b)
      (h₁ * (x₂ - b₂) - (H₂ b₂ - H₁ b₂)) b₂ := by
  have d1 := intervalIntegral.integral_hasDerivAt_right (a := 0) hm₁.intervalIntegrable
    (hm₁.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hd.continuousAt
  have d2 := intervalIntegral.integral_hasDerivAt_right (a := 0) hm₂.intervalIntegrable
    (hm₂.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hc
  have d3 := hd.mul ((hasDerivAt_const b₂ x₂).sub (hasDerivAt_id b₂))
  have d4 := (((d3.const_add (H₂ b₁ * (x₁ - b₁) + ∫ z in (0 : ℝ)..b₁, H₂ z)).add
    (d1.const_mul 2)).sub d2)
  refine (d4.congr_deriv ?_)
  simp only [Pi.sub_apply, id]
  ring

omit [∀ (i : ι), MeasurableSingletonClass (X i)] in
/-- **p. 193** (Krishna): at `b_2 = x_2` the derivative (13.5) is `-[H_2(x_2) - H_1(x_2)]`, which is
`-P(c_2 ≤ x_2 < c_1)`. It is at most zero, and it is negative if and only if this probability is
positive. -/
theorem claim_13_derivative_at_value (hβ : ∀ i, Measurable (β₂ i)) (i : ι) (h₁ x₂ : ℝ) :
    let H := fun (k : Fin 2) z => (Measure.pi μ).real {x | rivalBid β₂ i k x ≤ z}
    h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) =
        -(Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} ∧
      H 0 x₂ ≤ H 1 x₂ ∧ (h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) < 0 ↔
        0 < Measure.pi μ {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x}) := by
  intro H
  have h1 : {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} =
      {x | rivalBid β₂ i 1 x ≤ x₂} \ {x | rivalBid β₂ i 0 x ≤ x₂} := by
    ext x; simp
  have h2 : {x | rivalBid β₂ i 0 x ≤ x₂} ⊆ {x | rivalBid β₂ i 1 x ≤ x₂} := fun x hx =>
    (competing_antitone _ i (by decide)).trans hx
  have h3 := measureReal_sdiff (μ := Measure.pi μ) h2
    (measurableSet_le (measurable_rivalBid hβ i 0) measurable_const)
  have h4 : h₁ * (x₂ - x₂) - (H 1 x₂ - H 0 x₂) =
      -(Measure.pi μ).real {x | rivalBid β₂ i 1 x ≤ x₂ ∧ x₂ < rivalBid β₂ i 0 x} := by
    rw [h1, h3]; ring
  refine ⟨h4, measureReal_mono h2, ?_⟩
  rw [h4, neg_lt_zero, measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top _ _⟩⟩

/-- **p. 193** (Krishna): in an equilibrium in which the first bids are truthful and no bid exceeds
the marginal value, `H_1(x_2) < H_2(x_2)` for `0 < x_2 < ω`: with positive probability exactly one
rival bid exceeds `x_2`. Hence the derivative (13.5) is negative at `b_2 = x_2`. -/
theorem claim_13_derivative_neg {ω : ℝ} {ν : ι → Measure (valueSet ω 2)}
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, IsValueLaw ω 2 ((ν i).map (↑)))
    {β : ι → valueSet ω 2 → BidVec 2} (hfirst : ∀ i t, (β i t).1 0 = t.1 0)
    (hle : ∀ i t, (β i t).1 1 ≤ t.1 1) (i : ι) {v : ℝ} (hv : 0 < v) (hvω : v < ω) :
    0 < Measure.pi ν {x | rivalBid β i 1 x ≤ v ∧ v < rivalBid β i 0 x} := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine (pos_one_high (K := 2) (by decide) hν hv hvω {j}).trans_le (measure_mono fun x hx => ?_)
  have hx1 : ∀ l, l ≠ j → (x l).1 0 < v := fun l hl => by
    have := (hx l).1
    simpa [hl] using this
  have hx2 : v < (x j).1 0 := by
    have := (hx j).1
    simpa using this
  have hx3 : ∀ l, (x l).1 1 < v := fun l => (hx l).2 1 (by decide)
  constructor
  · refine not_lt.1 fun h => ?_
    unfold rivalBid at h
    rw [competing, lt_orderStat_iff (by omega)
      ((Nat.succ_le_of_lt (1 : Fin 2).2).trans (le_card_rivalBids i))] at h
    refine absurd h (not_le.2 (Nat.lt_succ_of_le (Finset.card_le_one.2 fun c hc d hd => ?_)))
    have h1 : ∀ c : {l // l ≠ i} × Fin 2, v < (β c.1 (x c.1)).1 c.2 →
        c = (⟨j, hj⟩, 0) := fun c hc => by
      rcases Fin.exists_fin_two.1 ⟨c.2, rfl⟩ with h2 | h2
      · rw [h2, hfirst] at hc
        refine Prod.ext (Subtype.ext ?_) h2
        by_contra h3
        linarith [hx1 _ h3]
      · rw [h2] at hc
        linarith [hle c.1 (x c.1), hx3 c.1]
    rw [h1 c (Finset.mem_filter.1 hc).2, h1 d (Finset.mem_filter.1 hd).2]
  · refine (hx2.trans_eq (hfirst j (x j)).symm).trans_le ?_
    exact le_competing_of_ne (b := fun l => (β l (x l)).1) hj (β j (x j)).2.1 0

end Krishna.MultiunitPrivate
