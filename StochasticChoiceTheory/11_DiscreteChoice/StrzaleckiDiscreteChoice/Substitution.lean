/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Support
import CEStochasticChoice.IndependentUtility
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiDiscreteChoice.WDZCounterexamples

/-!
# Patterns of substitution

Strzalecki, *Stochastic Choice Theory*, Section 10.6 (p. 145), footnote 9 and Appendix A.10.2
(p. 174): demand as a function of prices when utility is quasilinear, `v(x, p_x) = w(x) - p_x`.

* The conditions of Theorem 10.5 in terms of prices (footnote 9), and gross substitutes.
* Proportional substitution in logit.
* Proposition 10.7: with i.i.d. shocks two goods with equal shares have the same elasticity with
  respect to the price of any third good. The proposition is true, but its printed proof uses that
  equal shares imply equal net utilities, and this fails if both shares are zero
  (`proposition_10_7_step_printed_false`). The step is proved for positive shares, and zero shares
  are handled separately.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {ρ : DemandSystem X} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ε : Ω → X → ℝ}

/-! ### Quasilinear utility -/

/-- **Demand as a function of prices** when utility is quasilinear, `v(x, p_x) = w(x) - p_x`
(Strzalecki, p. 145): the shares at the prices `p` are the shares of `ρ` at the utilities
`w - p`. -/
def priceDemand (ρ : DemandSystem X) (w : X → ℝ) : DemandSystem X where
  P p := ρ.P (w - p)
  nonneg _ _ := ρ.nonneg _ _
  sum_eq_one _ := ρ.sum_eq_one _

/-- **Quasilinear demand is IARU**, with the price as the attribute (Strzalecki, p. 141, footnote 5
and p. 145). -/
theorem claim_10_6_quasilinear (h : SimpleIARURep P ε ρ) (w : X → ℝ) :
    IARURep P (fun x p => w x - p) ε (priceDemand ρ w) :=
  (claim_10_2_intermediate h _).2 fun _ _ => rfl

variable [DecidableEq X]

omit [Fintype X] in
/-- Changing a price changes one net utility. -/
theorem sub_update (w p : X → ℝ) (x : X) (t : ℝ) :
    w - Function.update p x t = Function.update (w - p) x (w x - t) := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [Function.update_of_ne hy]

omit [Fintype X] in
/-- Mixed partial derivatives in the prices: every derivative changes the sign. -/
theorem mixedPartial_price (f : (X → ℝ) → ℝ) (w : X → ℝ) : ∀ (l : List X) (p : X → ℝ),
    mixedPartial (fun q => f (w - q)) l p = (-1) ^ l.length * mixedPartial f l (w - p)
  | [], _ => by simp [mixedPartial]
  | x :: l, p => by
    simp only [mixedPartial, List.length_cons]
    have h1 : (fun t => mixedPartial (fun q => f (w - q)) l (Function.update p x t)) =
        fun t => (-1) ^ l.length *
          (fun s => mixedPartial f l (Function.update (w - p) x s)) (w x - t) := funext fun t => by
      rw [mixedPartial_price f w l, sub_update]
    have h2 := deriv_comp_const_sub (fun s => mixedPartial f l (Function.update (w - p) x s))
      (w x) (p x)
    beta_reduce at h2
    rw [h1, deriv_const_mul_field, h2, pow_succ]
    simp only [Pi.sub_apply]
    ring

/-- The partial derivative in a price is minus the partial derivative in the utility. -/
theorem sharePartial_price (w p : X → ℝ) (x y : X) :
    sharePartial (priceDemand ρ w) x y p = -sharePartial ρ x y (w - p) := by
  have h1 := mixedPartial_price (fun v => ρ.P v x) w [y] p
  rw [mixedPartial_singleton, List.length_singleton, pow_one, neg_one_mul] at h1
  exact h1

/-- **Footnote 9** (Strzalecki, p. 145): conditions (ii), (iv) and (v) of Theorem 10.5 in terms of
prices. Demand for `x` vanishes as its price goes to infinity, the partial derivatives in the
prices of other goods are positive, and all mixed partial derivatives in the prices of other goods
are positive: the factor `(-1)^k` disappears. -/
theorem claim_10_5_footnote_9 (w : X → ℝ) :
    (ZeroLimitDemand ρ ↔ ∀ (p : X → ℝ) (x : X),
      Tendsto (fun t => (priceDemand ρ w).P (Function.update p x t) x) atTop (𝓝 0)) ∧
    (GrossSubstitutes ρ ↔ ∀ (p : X → ℝ) (x y : X), x ≠ y →
      0 < sharePartial (priceDemand ρ w) x y p) ∧
    (AlternatingSigns ρ ↔ ∀ (p : X → ℝ) (x₀ : X) (l : List X), (x₀ :: l).Nodup → 2 ≤ l.length →
      l.length ≤ Fintype.card X - 1 →
        0 < mixedPartial (fun q => (priceDemand ρ w).P q x₀) l p) := by
  refine ⟨⟨fun h p x => ?_, fun h v x => ?_⟩, ⟨fun h p x y hxy => ?_, fun h v x y hxy => ?_⟩,
    ⟨fun h p x₀ l h1 h2 h3 => ?_, fun h v x₀ l h1 h2 h3 => ?_⟩⟩
  · have h1 := (h (w - p) x).comp
      (tendsto_atBot_add_const_left atTop (w x) tendsto_neg_atTop_atBot)
    refine h1.congr fun t => ?_
    simp only [priceDemand, sub_update]
    rfl
  · have h1 := (h (w - v) x).comp
      (tendsto_atTop_add_const_left atBot (w x) tendsto_neg_atBot_atTop)
    refine h1.congr fun t => ?_
    simp only [priceDemand, sub_update, Function.comp_apply, sub_sub_cancel, ← sub_eq_add_neg]
  · rw [sharePartial_price]
    linarith [h (w - p) x y hxy]
  · have h1 := h (w - v) x y hxy
    rw [sharePartial_price, sub_sub_cancel] at h1
    linarith
  · have h4 := h (w - p) x₀ l h1 h2 h3
    rwa [← mixedPartial_price (fun v => ρ.P v x₀) w l p] at h4
  · have h4 := h (w - v) x₀ l h1 h2 h3
    have h5 := mixedPartial_price (fun v => ρ.P v x₀) w l (w - v)
    rw [sub_sub_cancel] at h5
    exact h4.trans_eq h5

/-- **All goods are gross substitutes** (Strzalecki, p. 145): in a quasilinear IARU a higher price
of `z` does not lower the demand for the other goods and does not raise the demand for `z`. -/
theorem claim_10_6_substitutes (h : SimpleIARURep P ε ρ) (w p : X → ℝ) (z : X) :
    (∀ y, y ≠ z → Monotone fun t => (priceDemand ρ w).P (Function.update p z t) y) ∧
      Antitone fun t => (priceDemand ρ w).P (Function.update p z t) z := by
  refine ⟨fun y hy s t hst => ?_, fun s t hst => ?_⟩
  · simp only [priceDemand, sub_update]
    exact h.antitone_other (w - p) hy (sub_le_sub_left hst (w z))
  · simp only [priceDemand, sub_update]
    exact h.monotone_own (w - p) z (sub_le_sub_left hst (w z))

/-- **Strict gross substitutes** (Strzalecki, p. 145): if the shocks have a continuous positive
density, demand rises strictly in the prices of the other goods. By condition (iv) the derivative of
the demand for `x` in the price of `y` is positive (p. 147, where "negative" is printed). -/
theorem claim_10_6_strict_substitutes (h : SimpleIARURep P ε ρ)
    (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (w p : X → ℝ) {x y : X}
    (hxy : x ≠ y) : 0 < sharePartial (priceDemand ρ w) x y p :=
  (claim_10_5_footnote_9 w).2.1.1 (h.strict_signs hf hC).1 p x y hxy

/-! ### Logit -/

/-- **The elasticity** of the demand for `x` with respect to the price of `z`. -/
noncomputable def elasticity (ρ : DemandSystem X) (x z : X) (p : X → ℝ) : ℝ :=
  p z / ρ.P p x * sharePartial ρ x z p

/-- **Proportional substitution in logit** (Strzalecki, p. 145): for `x ≠ z` the derivative of the
demand for `x` in the price of `z` is `ρ(x, p) ρ(z, p)`. -/
theorem claim_10_6_logit [Nonempty X] (w p : X → ℝ) {x z : X} (hxz : x ≠ z) :
    sharePartial (priceDemand (logitDemand X) w) x z p =
      (priceDemand (logitDemand X) w).P p x * (priceDemand (logitDemand X) w).P p z := by
  rw [sharePartial_price]
  have h1 := (softmax_hasDerivAt (w - p) (Finset.mem_univ x) (Finset.mem_univ z) hxz).deriv
  change -deriv (fun t => softmax (Function.update (w - p) z t) Finset.univ x) ((w - p) z) = _
  rw [h1, neg_neg]
  rfl

/-- **In logit all goods have the same elasticity with respect to the price of `z`** (Strzalecki,
p. 145), whatever their characteristics: it equals `p_z ρ(z, p)`. -/
theorem claim_10_6_logit_elasticity [Nonempty X] (w p : X → ℝ) {x z : X} (hxz : x ≠ z) :
    elasticity (priceDemand (logitDemand X) w) x z p =
      p z * (priceDemand (logitDemand X) w).P p z := by
  have h1 : 0 < (priceDemand (logitDemand X) w).P p x := softmax_pos _ (Finset.mem_univ x)
  rw [elasticity, claim_10_6_logit w p hxz]
  field_simp

/-! ### Independent and identically distributed shocks -/

/-- **The formula of Appendix A.10.2** (Strzalecki, p. 174): with i.i.d. shocks with distribution
`μ` the share of `x` at the net utilities `u` is `∫ ∏_{z ≠ x} G(u_x - u_z + e) dμ(e)`, where `G` is
the distribution function. No density is needed. -/
theorem claim_A_10_2_formula {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    (u : X → ℝ) (x : X) : ρ.P u x =
      ∫ e, ∏ z ∈ Finset.univ.erase x, μ.real (Set.Iic (u x - u z + e)) ∂μ := by
  have := hi.isProb
  have hT : ∀ y, MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Iic (u x - u y + q.1)} := fun y =>
    measurableSet_le measurable_snd (measurable_fst.const_add _)
  rw [h.prob_eq, ← CE.StochasticChoice.iid_probability hi.indep (measurable_pi_iff.1 h.measurable)
    hi.law _ hT]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true,
    true_implies, Set.mem_Iic]
  refine ⟨fun h1 y _ => by linarith [h1 y], fun h1 y => ?_⟩
  by_cases hy : y = x
  · rw [hy]
  · linarith [h1 y hy]

/-- The probability that a good beats all others, given its shock `e`. -/
noncomputable def winProb (μ : Measure ℝ) (u : X → ℝ) (x : X) (e : ℝ) : ℝ :=
  ∏ z ∈ Finset.univ.erase x, μ.real (Set.Iic (u x - u z + e))

/-- The conditional probability is integrable. -/
theorem integrable_winProb (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : X → ℝ) (x : X) :
    Integrable (winProb μ u x) μ := by
  have h1 : ∀ z, Measurable fun e => μ.real (Set.Iic (u x - u z + e)) := fun z =>
    Monotone.measurable fun s t hst =>
      measureReal_mono (Set.Iic_subset_Iic.2 (add_le_add_right hst _))
  refine Integrable.of_bound (Finset.measurable_prod _ fun z _ => h1 z).aestronglyMeasurable 1
    (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, winProb, abs_of_nonneg (Finset.prod_nonneg fun z _ => measureReal_nonneg)]
  exact Finset.prod_le_one₀ (fun z _ => measureReal_nonneg) fun z _ => measureReal_le_one

omit [DecidableEq X] in
/-- **With i.i.d. shocks a higher net utility means a strictly higher share**, unless the share of
the worse good is zero. -/
theorem iid_share_lt {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y : X} (hu : u y < u x) (hy : 0 < ρ.P u y) : ρ.P u y < ρ.P u x := by
  classical
  have := hi.isProb
  have hxy : x ≠ y := fun e => by
    rw [e] at hu
    exact lt_irrefl _ hu
  set R := (Finset.univ.erase x).erase y with hR
  have hR' : (Finset.univ.erase y).erase x = R := Finset.erase_right_comm
  have ex : ∀ e, winProb μ u x e = μ.real (Set.Iic (u x - u y + e)) *
      ∏ z ∈ R, μ.real (Set.Iic (u x - u z + e)) := fun e =>
    (Finset.mul_prod_erase _ _ (by simp [hxy.symm])).symm
  have ey : ∀ e, winProb μ u y e = μ.real (Set.Iic (u y - u x + e)) *
      ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) := fun e => by
    rw [← hR']
    exact (Finset.mul_prod_erase _ _ (by simp [hxy])).symm
  have hprod : ∀ e, ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) ≤
      ∏ z ∈ R, μ.real (Set.Iic (u x - u z + e)) := fun e =>
    Finset.prod_le_prod₀ (fun z _ => measureReal_nonneg) fun z _ =>
      measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))
  have hle : ∀ e, winProb μ u y e ≤ winProb μ u x e := fun e => by
    rw [ex, ey]
    exact mul_le_mul (measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))) (hprod e)
      (Finset.prod_nonneg fun z _ => measureReal_nonneg) measureReal_nonneg
  have h1 : ρ.P u x = ∫ e, winProb μ u x e ∂μ := claim_A_10_2_formula h hi u x
  have h2 : ρ.P u y = ∫ e, winProb μ u y e ∂μ := claim_A_10_2_formula h hi u y
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rw [h1, h2]
    exact integral_mono (integrable_winProb μ u y) (integrable_winProb μ u x) hle
  · rw [h1, h2] at heq
    have h3 := (integral_eq_iff_of_ae_le (integrable_winProb μ u y) (integrable_winProb μ u x)
      (Eventually.of_forall hle)).1 heq
    have h4 : winProb μ u y =ᵐ[μ] 0 := by
      filter_upwards [h3, Measure.support_mem_ae (μ := μ)] with e he hs
      by_contra hne
      have h5 : 0 < winProb μ u y e := lt_of_le_of_ne
        (Finset.prod_nonneg fun z _ => measureReal_nonneg) (Ne.symm hne)
      have h6 : 0 < ∏ z ∈ R, μ.real (Set.Iic (u y - u z + e)) := by
        rw [ey] at h5
        exact pos_of_mul_pos_right h5 measureReal_nonneg
      have h7 : μ.real (Set.Iic (u y - u x + e)) < μ.real (Set.Iic (u x - u y + e)) := by
        have h8 : 0 < μ.real (Set.Ioc (u y - u x + e) (u x - u y + e)) := by
          rw [measureReal_def]
          refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
          exact (Measure.mem_support_iff_forall e).1 hs _
            (Ioc_mem_nhds (by linarith) (by linarith))
        have h9 : Set.Iic (u x - u y + e) =
            Set.Iic (u y - u x + e) ∪ Set.Ioc (u y - u x + e) (u x - u y + e) :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [h9, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
        linarith
      rw [ex, ey] at he
      have h10 := mul_lt_mul_of_pos_right h7 h6
      have h11 := mul_le_mul_of_nonneg_left (hprod e)
        (measureReal_nonneg (μ := μ) (s := Set.Iic (u x - u y + e)))
      linarith
    rw [h2, integral_congr_ae h4] at hy
    simp at hy

omit [DecidableEq X] in
/-- **Equal positive shares imply equal net utilities** (Strzalecki, Appendix A.10.2, p. 174), if
the shocks are i.i.d.; the printed text omits "positive". -/
theorem claim_A_10_2_equal_utilities {μ : Measure ℝ} (h : SimpleIARURep P ε ρ)
    (hi : IIDShocks P μ ε) {u : X → ℝ} {x y : X} (hxy : ρ.P u x = ρ.P u y) (hpos : 0 < ρ.P u x) :
    u x = u y := by
  rcases lt_trichotomy (u x) (u y) with h1 | h1 | h1
  · exact absurd hxy (iid_share_lt h hi h1 hpos).ne
  · exact h1
  · exact absurd hxy (iid_share_lt h hi h1 (hxy ▸ hpos)).ne'

omit [DecidableEq X] in
/-- With i.i.d. shocks goods with equal net utilities have equal shares. -/
theorem iid_share_eq {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y : X} (hu : u x = u y) : ρ.P u x = ρ.P u y := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · rw [claim_A_10_2_formula h hi, claim_A_10_2_formula h hi]
    congr 1
    funext e
    rw [← Finset.mul_prod_erase (Finset.univ.erase x) _ (show y ∈ _ by simp [Ne.symm hxy]),
      ← Finset.mul_prod_erase (Finset.univ.erase y) _ (show x ∈ _ by simp [hxy]),
      Finset.erase_right_comm, hu]

/-- Equal shares of `x` and `y` imply equal derivatives in the price of a third good. -/
theorem iid_sharePartial_eq {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    {u : X → ℝ} {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z) (hxy : ρ.P u x = ρ.P u y) :
    sharePartial ρ x z u = sharePartial ρ y z u := by
  rcases (ρ.nonneg u x).lt_or_eq with hpos | h0
  · have h1 := claim_A_10_2_equal_utilities h hi hxy hpos
    refine congrArg (fun f => deriv f (u z)) (funext fun t => iid_share_eq h hi ?_)
    rw [Function.update_of_ne hxz, Function.update_of_ne hyz, h1]
  · have h1 : ∀ a, ρ.P u a = 0 → sharePartial ρ a z u = 0 := fun a ha => by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => ?_)
      beta_reduce
      rw [Function.update_eq_self, ha]
      exact ρ.nonneg _ _
    rw [h1 x h0.symm, h1 y (hxy ▸ h0.symm)]

/-- **Proposition 10.7** (Strzalecki, p. 145). In a quasilinear IARU with i.i.d. shocks, two goods
`x` and `y` with equal demand at the prices `p` have the same derivative, and hence the same
elasticity, with respect to the price of any third good `z`. -/
theorem proposition_10_7 {μ : Measure ℝ} (h : SimpleIARURep P ε ρ) (hi : IIDShocks P μ ε)
    (w p : X → ℝ) {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy : (priceDemand ρ w).P p x = (priceDemand ρ w).P p y) :
    sharePartial (priceDemand ρ w) x z p = sharePartial (priceDemand ρ w) y z p ∧
      elasticity (priceDemand ρ w) x z p = elasticity (priceDemand ρ w) y z p := by
  have h1 : sharePartial (priceDemand ρ w) x z p = sharePartial (priceDemand ρ w) y z p := by
    rw [sharePartial_price, sharePartial_price, iid_sharePartial_eq h hi hxz hyz hxy]
  exact ⟨h1, by rw [elasticity, elasticity, h1, hxy]⟩

omit [DecidableEq X] in
/-- If the shocks lie in `[0, 1]`, a good that is worse by more than one is never chosen. -/
theorem bounded_share_zero (h : SimpleIARURep P ε ρ)
    (hb : ∀ x, ∀ᵐ ω ∂P, ε ω x ∈ Set.Icc (0 : ℝ) 1) {u : X → ℝ} {x y : X} (hu : u x + 1 < u y) :
    ρ.P u x = 0 := by
  rw [h.prob_eq, measureReal_def, measure_eq_zero_iff_ae_notMem.2 ?_, ENNReal.toReal_zero]
  filter_upwards [hb x, hb y] with ω h1 h2 h3
  have h4 := h3 y (Finset.mem_univ y)
  beta_reduce at h4
  linarith [h1.2, h2.1]

/-- **The step in the printed proof of Proposition 10.7 fails for zero shares** (Strzalecki,
p. 174). With i.i.d. shocks that are uniform on `[0, 1]` and three goods with net utilities
`(5, 0, 2)` the goods `1` and `2` have the same share, zero, but different net utilities; and when
the net utility of good `0` falls to `-5`, their shares are `0` and `1`. -/
theorem proposition_10_7_step_printed_false : ∃ (μ : Measure ℝ) (P : Measure (Fin 3 → ℝ))
    (ε : (Fin 3 → ℝ) → Fin 3 → ℝ) (ρ : DemandSystem (Fin 3)), SimpleIARURep P ε ρ ∧
      IIDShocks P μ ε ∧ ∃ u : Fin 3 → ℝ, ρ.P u 1 = ρ.P u 2 ∧ u 1 ≠ u 2 ∧
        ρ.P (Function.update u 0 (-5)) 1 ≠ ρ.P (Function.update u 0 (-5)) 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let P : Measure (Fin 3 → ℝ) := Measure.infinitePi fun _ : Fin 3 => μ
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Fin 3) μ
  have hs : IsSmooth P (fun (e : Fin 3 → ℝ) x => e x) :=
    isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by
      rw [hlaw x]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hm : Measurable fun (e : Fin 3 → ℝ) x => e x := measurable_id
  have h := simpleDemand_rep P hm hs
  have hb : ∀ x, ∀ᵐ e ∂P, e x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    have h1 : ∀ᵐ t ∂(P.map fun e => e x), t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlaw x]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (measurable_pi_apply x).aemeasurable h1
  refine ⟨μ, P, _, _, h, ⟨hμ, hind, hlaw⟩, ![5, 0, 2], ?_, by simp, fun he => ?_⟩
  · rw [bounded_share_zero h hb (x := 1) (y := 0) (by norm_num),
      bounded_share_zero h hb (x := 2) (y := 0) (by simp; norm_num)]
  · have e0 : Function.update ![(5 : ℝ), 0, 2] 0 (-5) = ![-5, 0, 2] := by
      funext i
      fin_cases i <;> rfl
    rw [e0] at he
    have h0 := bounded_share_zero h hb (u := ![-5, 0, 2]) (x := 0) (y := 1) (by norm_num)
    have h1 := bounded_share_zero h hb (u := ![-5, 0, 2]) (x := 1) (y := 2) (by norm_num)
    have h2 := (simpleDemand P hm hs).sum_eq_one ![-5, 0, 2]
    rw [Fin.sum_univ_three, h0, ← he, h1] at h2
    norm_num at h2

end Strzalecki.DiscreteChoice
