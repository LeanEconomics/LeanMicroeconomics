/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.SecondBest
import BorgersBayesianExamples.TradeImpossibility

/-!
# Second-best bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.3 (pp. 69-71).

* `Assumption33`: `ψ_S` and `ψ_B` are increasing, in the weak sense.
* `discountedTrade D l`: the rule (3.70) with the multiplier `l`; `discountedTrade_iff` relates it
  to `lagrangeRule`, `Assumption33.ties_multiplier` shows that its ties have probability zero.
* `IsFeasible`, `IsSecondBest`: the mechanism maximises expected welfare among all incentive
  compatible, individually rational and ex ante budget balanced mechanisms.
* `equation_3_69`, `claim_3_4_multiplier_pos`, `proposition_3_13_multiplier`: the Kuhn-Tucker
  conditions, and a positive multiplier for which the budget constraint binds.
* `proposition_3_13_if` ("if"), `proposition_3_13` (an exact characterisation, with the rule
  determined outside a set of probability zero), `proposition_3_13_exists`,
  `proposition_3_13_unique`; `proposition_3_13_printed_false`: "only if, for all `θ`" is false.
* `claim_3_4_less_trade_than_first_best`: the remark after the proposition.

The rules `q` may be random; the optimal rule is deterministic, so that the restriction
`q ∈ {0, 1}` of the book does not matter (`proposition_3_13_deterministic`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-! ### Regularity and monotone rules -/

/-- **Assumption 3.3** (Börgers, p. 70): the distributions are regular, that is,
`ψ_S(x) = x + F_S(x) / f_S(x)` and `ψ_B(x) = x - (1 - F_B(x)) / f_B(x)` are increasing. -/
structure Assumption33 (D : Fin 2 → TypeDensity) : Prop where
  seller : MonotoneOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi)
  buyer : MonotoneOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi)

theorem virtualValue_le (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    E.virtualValue x ≤ x := by
  have := div_nonneg (sub_nonneg.2 (MWG.MechanismDesign.mss_cdf_mem E x).2) (E.dens_pos x hx).le
  rw [TypeDensity.virtualValue]
  linarith

theorem le_virtualCost (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    x ≤ E.virtualCost x := by
  have := div_nonneg (MWG.MechanismDesign.mss_cdf_mem E x).1 (E.dens_pos x hx).le
  rw [TypeDensity.virtualCost]
  linarith

/-- The gains from trade in terms of virtual values are at most the true gains. -/
theorem virtualGain_le {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) : virtualGain D θ ≤ tradeGain θ :=
  sub_le_sub (virtualValue_le _ (hθ 1)) (le_virtualCost _ (hθ 0))

/-- If trade at `(s, b)` implies trade for every lower type of the seller and every higher type of
the buyer, `Q_S` is decreasing and `Q_B` is increasing. -/
theorem monotone_trade_set {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (h : ∀ s ∈ Set.Icc (D 0).lo (D 0).hi, ∀ s' ∈ Set.Icc (D 0).lo (D 0).hi,
      ∀ b ∈ Set.Icc (D 1).lo (D 1).hi, ∀ b' ∈ Set.Icc (D 1).lo (D 1).hi, s' ≤ s → b ≤ b' →
        ![s, b] ∈ S → ![s', b'] ∈ S) :
    AntitoneOn (interimMean D 0 (S.indicator 1)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (S.indicator 1)) (Set.Icc (D 1).lo (D 1).hi) := by
  have hr := (isTradeRule_indicator (D := D) hS).1
  have key : ∀ θ θ' : Fin 2 → ℝ, (θ ∈ S → θ' ∈ S) →
      S.indicator (1 : (Fin 2 → ℝ) → ℝ) θ ≤ S.indicator 1 θ' := by
    intro θ θ' h1
    by_cases h2 : θ ∈ S
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1 h2)]; simp
    · rw [Set.indicator_of_notMem h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  exact ⟨hr.antitoneOn_seller fun b hb x hx y hy hxy => key _ _ (h y hy x hx b hb b hb hxy le_rfl),
    hr.monotoneOn_buyer fun s hs x hx y hy hxy => key _ _ (h s hs s hs x hx y hy le_rfl hxy)⟩

/-- If `f` is strictly increasing in the buyer's type, `f(θ_B)` almost surely differs from every
function of the seller's type. -/
theorem ae_ne_of_strictMonoOn {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : StrictMonoOn f (Set.Icc (D 1).lo (D 1).hi)) : ∀ᵐ θ ∂prior D, f (θ 1) ≠ g (θ 0) := by
  refine ae_notMem_of_sections D 1 (S := {θ | f (θ 1) = g (θ 0)})
    (measurableSet_eq_fun (hf.comp (measurable_pi_apply 1)) (hg.comp (measurable_pi_apply 0)))
    (Eventually.of_forall fun y => ?_)
  have h1 : {z | Function.update y 1 z ∈ {θ : Fin 2 → ℝ | f (θ 1) = g (θ 0)}} ⊆
      (Set.Icc (D 1).lo (D 1).hi)ᶜ ∪ {z ∈ Set.Icc (D 1).lo (D 1).hi | f z = g (y 0)} := by
    intro z hz
    by_cases h : z ∈ Set.Icc (D 1).lo (D 1).hi
    · exact Or.inr ⟨h, by simpa [update_one] using hz⟩
    · exact Or.inl h
  refine measure_mono_null h1 (measure_union_null (D 1).measure_compl_Icc ?_)
  have h2 : {z ∈ Set.Icc (D 1).lo (D 1).hi | f z = g (y 0)}.Subsingleton :=
    fun a ha b hb => hs.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  rcases h2.eq_empty_or_singleton with h3 | ⟨a, h3⟩
  · rw [h3, measure_empty]
  · rw [h3, (D 1).measure_singleton]

/-! ### The rule (3.70) -/

/-- **(3.70)** (Börgers, p. 70): with `k = l / (1 + l)`, trade iff
`θ_B - k (1 - F_B(θ_B)) / f_B(θ_B) ≥ θ_S + k F_S(θ_S) / f_S(θ_S)`. -/
noncomputable def discountedTrade (D : Fin 2 → TypeDensity) (l : ℝ) : (Fin 2 → ℝ) → ℝ :=
  {θ | θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))}.indicator 1

/-- The condition in (3.70) says that `(θ_B - θ_S) + l (ψ_B(θ_B) - ψ_S(θ_S)) ≥ 0`. -/
theorem discountedTrade_iff (D : Fin 2 → TypeDensity) {l : ℝ} (hl : 0 < l) (θ : Fin 2 → ℝ) :
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
        θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1)) ↔
      0 ≤ tradeGain θ + l * virtualGain D θ := by
  have hp : 0 < 1 + l := by linarith
  have e : tradeGain θ + l * virtualGain D θ = (1 + l) *
      (θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1)) -
        (θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)))) := by
    simp only [tradeGain, virtualGain, TypeDensity.virtualValue, TypeDensity.virtualCost]
    generalize (D 0).cdf (θ 0) / (D 0).dens (θ 0) = x
    generalize (1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1) = y
    field_simp
    ring
  rw [e, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

theorem discountedTrade_of_nonneg {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ}
    (h : 0 ≤ tradeGain θ + l * virtualGain D θ) : discountedTrade D l θ = 1 :=
  Set.indicator_of_mem (s := {θ : Fin 2 → ℝ |
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))})
    ((discountedTrade_iff D hl θ).2 h) 1

theorem discountedTrade_of_neg {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ}
    (h : tradeGain θ + l * virtualGain D θ < 0) : discountedTrade D l θ = 0 :=
  Set.indicator_of_notMem (s := {θ : Fin 2 → ℝ |
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))})
    (fun h' => absurd ((discountedTrade_iff D hl θ).1 h') (not_le.2 h)) 1

theorem discountedTrade_measurableSet (D : Fin 2 → TypeDensity) (l : ℝ) :
    MeasurableSet {θ : Fin 2 → ℝ | θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
      θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))} := by
  have h0 : Measurable fun x => x + l / (1 + l) * ((D 0).cdf x / (D 0).dens x) :=
    measurable_id.add (((D 0).continuous_cdf.measurable.div (D 0).measurable_dens).const_mul _)
  have h1 : Measurable fun x => x - l / (1 + l) * ((1 - (D 1).cdf x) / (D 1).dens x) :=
    measurable_id.sub ((((continuous_const.sub (D 1).continuous_cdf).measurable).div
      (D 1).measurable_dens).const_mul _)
  exact measurableSet_le (h0.comp (measurable_pi_apply 0)) (h1.comp (measurable_pi_apply 1))

theorem discountedTrade_isTradeRule (D : Fin 2 → TypeDensity) (l : ℝ) :
    IsTradeRule D (discountedTrade D l) ∧ IsYesNo D (discountedTrade D l) :=
  isTradeRule_indicator (discountedTrade_measurableSet D l)

namespace Assumption33

/-- With weights `1 - m > 0` and `m ≥ 0` the mixture of `θ_B` and `ψ_B` is strictly increasing. -/
theorem buyer_strictMonoOn (h : Assumption33 D) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    StrictMonoOn (fun x => (1 - m) * x + m * (D 1).virtualValue x)
      (Set.Icc (D 1).lo (D 1).hi) := fun _ hx _ hy hxy =>
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h1))
    (mul_le_mul_of_nonneg_left (h.buyer hx hy hxy.le) h0)

/-- For a weight `m < 1` the event `(1 - m) (θ_B - θ_S) + m (ψ_B(θ_B) - ψ_S(θ_S)) = 0` has
probability zero. -/
theorem ties (h : Assumption33 D) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    ∀ᵐ θ ∂prior D, (1 - m) * tradeGain θ + m * virtualGain D θ ≠ 0 := by
  have hf : Measurable fun x => (1 - m) * x + m * (D 1).virtualValue x :=
    (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).const_mul m)
  have hg : Measurable fun x => (1 - m) * x + m * (D 0).virtualCost x :=
    (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).const_mul m)
  filter_upwards [ae_ne_of_strictMonoOn hf hg (h.buyer_strictMonoOn h0 h1)] with θ hθ h2
  refine hθ ?_
  simp only [tradeGain, virtualGain] at h2
  linarith

theorem ties_multiplier (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ θ ∂prior D, tradeGain θ + l * virtualGain D θ ≠ 0 := by
  have hp : 0 < 1 + l := by linarith
  filter_upwards [h.ties (div_pos hl hp).le ((div_lt_one hp).2 (by linarith))] with θ hθ h2
  refine hθ ?_
  have : (1 - l / (1 + l)) * tradeGain θ + l / (1 + l) * virtualGain D θ =
      (tradeGain θ + l * virtualGain D θ) / (1 + l) := by field_simp; ring
  rw [this, h2, zero_div]

/-- The rule (3.70) differs from the rule with a strict inequality only with probability zero. -/
theorem discountedTrade_ae_eq (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    discountedTrade D l =ᵐ[prior D] lagrangeRule tradeGain (virtualGain D) l := by
  filter_upwards [h.ties_multiplier hl] with θ hθ
  rcases lt_or_gt_of_ne hθ with h1 | h1
  · rw [discountedTrade_of_neg hl h1, lagrangeRule_of_nonpos h1.le]
  · rw [discountedTrade_of_nonneg hl h1.le, lagrangeRule_of_pos h1]

/-- **(3.71)** (Börgers, p. 71): under Assumption 3.3 the two sides of (3.70) are increasing in the
types, so that the rule has a decreasing `Q_S` and an increasing `Q_B`. -/
theorem discountedTrade_monotone (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    AntitoneOn (interimMean D 0 (discountedTrade D l)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (discountedTrade D l)) (Set.Icc (D 1).lo (D 1).hi) := by
  refine monotone_trade_set (discountedTrade_measurableSet D l)
    fun s hs s' hs' b hb b' hb' h1 h2 h3 => ?_
  have h4 := (discountedTrade_iff D hl _).1 h3
  refine (discountedTrade_iff D hl _).2 (h4.trans ?_)
  have h5 := h.seller hs' hs h1
  have h6 := h.buyer hb hb' h2
  simp only [tradeGain, virtualGain, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h7 : (D 1).virtualValue b - (D 0).virtualCost s ≤
      (D 1).virtualValue b' - (D 0).virtualCost s' := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hl.le
  linarith

end Assumption33

/-- **(3.71)** (Börgers, p. 71), as printed: with `k = l / (1 + l)` and `l > 0` both functions are
increasing under Assumption 3.3. -/
theorem equation_3_71 (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    MonotoneOn (fun x => x + l / (1 + l) * ((D 0).cdf x / (D 0).dens x))
        (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (fun x => x - l / (1 + l) * ((1 - (D 1).cdf x) / (D 1).dens x))
        (Set.Icc (D 1).lo (D 1).hi) := by
  have hp : 0 < 1 + l := by linarith
  have h0 : 0 ≤ l / (1 + l) := (div_pos hl hp).le
  have h1 : 0 ≤ 1 - l / (1 + l) := sub_nonneg.2 ((div_le_one hp).2 (by linarith))
  constructor <;> intro x hx y hy hxy
  · have e : ∀ z, z + l / (1 + l) * ((D 0).cdf z / (D 0).dens z) =
        (1 - l / (1 + l)) * z + l / (1 + l) * (D 0).virtualCost z := fun z => by
      rw [TypeDensity.virtualCost]; ring
    simp only [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy h1)
      (mul_le_mul_of_nonneg_left (h.seller hx hy hxy) h0)
  · have e : ∀ z, z - l / (1 + l) * ((1 - (D 1).cdf z) / (D 1).dens z) =
        (1 - l / (1 + l)) * z + l / (1 + l) * (D 1).virtualValue z := fun z => by
      rw [TypeDensity.virtualValue]; ring
    simp only [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy h1)
      (mul_le_mul_of_nonneg_left (h.buyer hx hy hxy) h0)

/-! ### The multiplier -/

theorem IsTradeRule.isUnitRule {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    IsUnitRule (prior D) g := ⟨hg.measurable, (ae_isProfile D).mono hg.mem_Icc⟩

/-- With overlapping intervals some mechanism leaves the designer a strict surplus: she buys at a
price `p` and sells at a price `r > p`. -/
theorem exists_strict_surplus (h2 : (D 0).lo < (D 1).hi) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D ∧ 0 < M.surplus D := by
  obtain ⟨a, ha1, ha2⟩ := exists_between h2
  obtain ⟨r, hr1, hr2⟩ := exists_between ha2
  obtain ⟨hA, -, -, -, hIC, hIR⟩ := tradePrices_spec D a r
  refine ⟨tradePrices a r, hA, hIC, hIR, ?_⟩
  have h0 : ∀ θ, 0 ≤ (tradePrices a r).tB θ - (tradePrices a r).tS θ := fun θ => by
    rw [(tradePrices_t a r θ).1, (tradePrices_t a r θ).2]
    split_ifs
    · linarith
    · simp
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => ?_
  have h3 := (integral_eq_zero_iff_of_nonneg h0 (hA.integrable_tB.sub hA.integrable_tS)).1 h.symm
  obtain ⟨θ, h4, h5, h6⟩ := exists_types_in_rect (D := D) (a := (D 0).lo) (b := min a (D 0).hi)
    (c := max r (D 1).lo) (d := (D 1).hi) le_rfl (lt_min ha1 (D 0).lo_lt_hi) (min_le_right _ _)
    (le_max_right _ _) (max_lt hr2 (D 1).lo_lt_hi) le_rfl h3
  have h7 : θ 0 ≤ a ∧ r ≤ θ 1 :=
    ⟨h4.2.le.trans (min_le_left _ _), (le_max_left _ _).trans h5.1.le⟩
  simp only [Pi.zero_apply, (tradePrices_t a r θ).1, (tradePrices_t a r θ).2, h7, and_self,
    ↓reduceIte] at h6
  linarith

theorem trade_slater (h2 : (D 0).lo < (D 1).hi) :
    ∃ g₀, IsUnitRule (prior D) g₀ ∧ 0 < ∫ θ, g₀ θ * virtualGain D θ ∂prior D := by
  obtain ⟨M, hA, hIC, hIR, hs⟩ := exists_strict_surplus h2
  exact ⟨M.q, hA.rule.isUnitRule, hs.trans_le (TradeMechanism.surplus_le hA hIC hIR).1⟩

/-- **(3.69)** (Börgers, p. 70), the conditions of Kuhn and Tucker, where `K = 0`. If
`lo_S < hi_B`, a trading rule maximises the gains from trade subject to the budget constraint
(3.68), the monotonicity constraints being neglected, iff it is feasible and for some `l ≥ 0` it
maximises the Lagrange function, where `l > 0` only if the budget constraint holds with equality. -/
theorem equation_3_69 (h2 : (D 0).lo < (D 1).hi) {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    IsConstrainedMax (prior D) tradeGain (virtualGain D) g ↔
      0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D ∧ ∃ l : ℝ, 0 ≤ l ∧
        (∀ g', IsUnitRule (prior D) g' →
          ∫ θ, g' θ * tradeGain θ ∂prior D + l * ∫ θ, g' θ * virtualGain D θ ∂prior D ≤
            ∫ θ, g θ * tradeGain θ ∂prior D + l * ∫ θ, g θ * virtualGain D θ ∂prior D) ∧
        (0 < l → ∫ θ, g θ * virtualGain D θ ∂prior D = 0) :=
  kkt_iff (integrable_tradeGain D) (integrable_virtualGain D) (trade_slater h2) hg.isUnitRule

/-- Börgers, p. 70: the multiplier is not zero. With `l = 0` the rule would be the first-best rule,
which violates the budget constraint. -/
theorem claim_3_4_multiplier_pos (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g)
    (hfeas : 0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D) {l : ℝ} (hl : 0 ≤ l)
    (hmax : ∀ g', IsUnitRule (prior D) g' →
      ∫ θ, g' θ * tradeGain θ ∂prior D + l * ∫ θ, g' θ * virtualGain D θ ∂prior D ≤
        ∫ θ, g θ * tradeGain θ ∂prior D + l * ∫ θ, g θ * virtualGain D θ ∂prior D) : 0 < l := by
  refine lt_of_le_of_ne hl fun h0 => ?_
  subst h0
  have h3 := hmax _ (efficientTrade_isTradeRule D).1.isUnitRule
  rw [zero_mul, zero_mul, add_zero, add_zero] at h3
  obtain ⟨h4, h5⟩ := efficientTrade_max hg
  have h6 := h5.1 (le_antisymm h4 h3)
  have h7 : ∫ θ, g θ * virtualGain D θ ∂prior D =
      ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h6.mono fun θ hθ => by simp only [hθ])
  have h8 := efficientTrade_virtual_neg h1 h2
  linarith

/-- **The multiplier of Proposition 3.13** (Börgers, pp. 70-71). If the intervals overlap and the
distributions are regular, there is `l > 0` for which the rule (3.70) satisfies the budget
constraint with equality. The book takes this from the general theory of Lagrange multipliers. -/
theorem proposition_3_13_multiplier (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) :
    ∃ l : ℝ, 0 < l ∧ ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0 := by
  have hBm := measurable_virtualGain D
  have hWm := measurable_tradeGain
  -- states with `ψ_B = ψ_S` do not matter for the constraint
  set A : Set (Fin 2 → ℝ) := {θ | virtualGain D θ ≠ 0} with hA
  have hAm : MeasurableSet A := (measurableSet_eq_fun hBm measurable_const).compl
  have hres : ∀ g : (Fin 2 → ℝ) → ℝ, ∫ θ, g θ * virtualGain D θ ∂(prior D).restrict A =
      ∫ θ, g θ * virtualGain D θ ∂prior D := fun g =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => by
      have : virtualGain D θ = 0 := by simpa [hA] using hθ
      rw [this, mul_zero]
  have hfirst : lagrangeRule tradeGain (virtualGain D) 0 =ᵐ[prior D] efficientTrade := by
    filter_upwards [ae_values_ne D] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [efficientTrade_of_lt h, lagrangeRule_of_nonpos (by
        rw [zero_mul, add_zero]; exact (sub_neg.2 h).le)]
    · rw [efficientTrade_of_le h.le, lagrangeRule_of_pos (by
        rw [zero_mul, add_zero]; exact sub_pos.2 h)]
  obtain ⟨g₀, hg₀, hpos⟩ := trade_slater h2
  obtain ⟨l, hl, hbind⟩ := exists_multiplier (μ := (prior D).restrict A) hWm hBm
    (integrable_virtualGain D).restrict
    (by
      rw [hres]
      refine lt_of_eq_of_lt ?_ (efficientTrade_virtual_neg h1 h2)
      exact integral_congr_ae (hfirst.mono fun θ hθ => by simp only [hθ]))
    ⟨g₀, ⟨hg₀.measurable, ae_restrict_of_ae hg₀.mem_Icc⟩, by rwa [hres]⟩
    (fun m hm => by
      rcases hm.2.eq_or_lt with h | h
      · filter_upwards [ae_restrict_mem hAm] with θ hθ
        rw [h, sub_self, zero_mul, zero_add, one_mul]
        exact hθ
      · exact ae_restrict_of_ae (hD.ties hm.1 h))
  refine ⟨l, hl, ?_⟩
  rw [hres] at hbind
  rw [← hbind]
  exact integral_congr_ae ((hD.discountedTrade_ae_eq hl).mono fun θ hθ => by simp only [hθ])

/-- **The Lagrange argument for trade.** If the budget constraint binds at the rule (3.70) with
`l > 0`, this rule has the largest gains from trade among all rules that satisfy the constraint, and
every other rule with the same gains agrees with it almost surely. -/
theorem discountedTrade_optimal (hD : Assumption33 D) {l : ℝ} (hl : 0 < l)
    (hbind : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0) {g : (Fin 2 → ℝ) → ℝ}
    (hg : IsTradeRule D g) (hfeas : 0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D) :
    ∫ θ, g θ * tradeGain θ ∂prior D ≤ ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D ∧
      (∫ θ, g θ * tradeGain θ ∂prior D = ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D →
        g =ᵐ[prior D] discountedTrade D l) := by
  have he := hD.discountedTrade_ae_eq hl
  have e1 : ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D =
      ∫ θ, lagrangeRule tradeGain (virtualGain D) l θ * tradeGain θ ∂prior D :=
    integral_congr_ae (he.mono fun θ hθ => by simp only [hθ])
  have e2 : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D =
      ∫ θ, lagrangeRule tradeGain (virtualGain D) l θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (he.mono fun θ hθ => by simp only [hθ])
  rw [e2] at hbind
  obtain ⟨h1, h2⟩ := lagrangeRule_optimal measurable_tradeGain (measurable_virtualGain D)
    (integrable_tradeGain D) (integrable_virtualGain D) hl hbind hg.isUnitRule hfeas
  rw [e1]
  refine ⟨h1, fun h => ?_⟩
  filter_upwards [h2 h, hD.ties_multiplier hl, he] with θ h3 h4 h5
  rw [h3 h4, h5]

/-! ### Proposition 3.13 -/

/-- Rules that agree at the possible types have the same interim expectations. -/
theorem interimMean_congr {g g' : (Fin 2 → ℝ) → ℝ} (h : ∀ θ, IsProfile D θ → g θ = g' θ)
    (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    interimMean D i g z = interimMean D i g' z :=
  integral_congr_ae ((ae_isProfile_update D hz).mono fun _ hy => h _ hy)

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- The mechanisms among which the designer of Section 3.4.3 chooses. -/
structure IsFeasible (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop where
  admissible : M.IsAdmissible D
  isIC : M.IsIC D
  isIR : M.IsIR D
  balanced : M.IsExAnteBalanced D

/-- A second-best mechanism (Börgers, p. 69): it maximises expected welfare among all incentive
compatible, individually rational and ex ante budget balanced mechanisms. -/
def IsSecondBest (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  M.IsFeasible D ∧ ∀ M' : TradeMechanism, M'.IsFeasible D → M'.welfare D ≤ M.welfare D

theorem IsFeasible.surplus_eq_zero (h : M.IsFeasible D) : M.surplus D = 0 :=
  (isExAnteBalanced_iff h.admissible).1 h.balanced

/-- **(3.63)** (Börgers, p. 69): up to the constant `E[θ_S]` the designer maximises
`E[q(θ) (θ_B - θ_S)]`. -/
theorem equation_3_63 (h : M.IsFeasible D) :
    M.welfare D = ∫ θ, θ 0 ∂prior D + ∫ θ, M.q θ * tradeGain θ ∂prior D := by
  rw [welfare_eq h.admissible, h.surplus_eq_zero, sub_zero]

/-- The budget constraint in the form (3.68) with `K = 0`. -/
theorem IsFeasible.virtual_nonneg (h : M.IsFeasible D) :
    0 ≤ ∫ θ, M.q θ * virtualGain D θ ∂prior D := by
  rw [← h.surplus_eq_zero]
  exact (surplus_le h.admissible h.isIC h.isIR).1

/-- An incentive compatible mechanism with the payments (iii) and an exactly binding constraint
(ii) is feasible. -/
theorem HasTightPayments.isFeasible (hM : M.IsAdmissible D) (hIC : M.IsIC D)
    (h : M.HasTightPayments D) (hb : ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0) :
    M.IsFeasible D := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 h
  have hIR := (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩
  refine ⟨hM, hIC, hIR, (isExAnteBalanced_iff hM).2 ?_⟩
  rw [(surplus_le hM hIC hIR).2.2 ⟨h1, h2⟩, hb]

/-- **Proposition 3.13**, the "if" part as printed (Börgers, p. 71). Let the distributions be
regular and let `(q, t_S, t_B)` satisfy (i) the rule (3.70) for some `l > 0` at every type vector,
(ii) the budget constraint with equality, (iii) the payment formulas. Then the mechanism is
incentive compatible, individually rational and ex ante budget balanced, and it maximises expected
welfare among all such mechanisms. This direction does not need overlapping intervals. -/
theorem proposition_3_13_if (hD : Assumption33 D) (hM : M.IsAdmissible D) {l : ℝ} (hl : 0 < l)
    (hq : ∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ)
    (hb : ∫ θ, M.q θ * virtualGain D θ ∂prior D =
      (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D)
    (hT : M.HasTightPayments D) : M.IsSecondBest D := by
  rw [claim_3_4_K_zero] at hb
  have hqa : M.q =ᵐ[prior D] discountedTrade D l := (ae_isProfile D).mono hq
  obtain ⟨m1, m2⟩ := hD.discountedTrade_monotone hl
  have hIC : M.IsIC D := by
    refine hT.isIC (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · rw [QS, interimMean_congr hq 0 hx, interimMean_congr hq 0 hy]
      exact m1 hx hy hxy
    · rw [QB, interimMean_congr hq 1 hx, interimMean_congr hq 1 hy]
      exact m2 hx hy hxy
  have hF := hT.isFeasible hM hIC hb
  refine ⟨hF, fun M' h' => ?_⟩
  have e : ∀ W : (Fin 2 → ℝ) → ℝ, ∫ θ, M.q θ * W θ ∂prior D =
      ∫ θ, discountedTrade D l θ * W θ ∂prior D := fun W =>
    integral_congr_ae (hqa.mono fun θ hθ => by simp only [hθ])
  rw [equation_3_63 hF, equation_3_63 h', e]
  rw [e] at hb
  have := (discountedTrade_optimal hD hl hb h'.admissible.rule h'.virtual_nonneg).1
  linarith

/-- **Proposition 3.13, existence.** With overlapping intervals and regular distributions a
second-best mechanism exists. It has the rule (3.70) at every type vector, for some `l > 0`; the
budget constraint (3.68) binds; and its transfers can be chosen to balance the budget at every type
vector. -/
theorem proposition_3_13_exists (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : ∃ (l : ℝ) (M : TradeMechanism), 0 < l ∧ M.IsSecondBest D ∧
      M.q = discountedTrade D l ∧ ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0 ∧
      M.HasTightPayments D ∧ ∀ θ, M.tS θ = M.tB θ := by
  obtain ⟨l, hl, hbind⟩ := proposition_3_13_multiplier h1 h2 hD
  obtain ⟨m1, m2⟩ := hD.discountedTrade_monotone hl
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec (discountedTrade_isTradeRule D l).1 m1 m2
  have hs := (surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩
  have hbal : (tradeCanonical D (discountedTrade D l)).IsExAnteBalanced D := by
    rw [isExAnteBalanced_iff a1, hs]
    exact hbind
  obtain ⟨M', b1, b2, b3, b4, b5, b6, -⟩ := claim_3_4_exante_to_expost a1 hbal
  have hq : M'.q = discountedTrade D l := b2
  have hIC := b6.2 a2
  have hT : M'.HasTightPayments D := by
    have hc := (hasTightPayments_iff a2).2 ⟨a4, a5⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [b5 x hx, hc.1 x hx, QB, QB, b2]
    · rw [b4 x hx, hc.2 x hx, QS, QS, b2]
  refine ⟨l, M', hl, proposition_3_13_if hD b1 hl (fun θ _ => by rw [hq]) ?_ hT, hq, ?_, hT, b3⟩
  · rw [claim_3_4_K_zero, hq]; exact hbind
  · rw [hq]; exact hbind

/-- **Proposition 3.13** (Börgers, p. 71), in exact form. Let the intervals overlap and the
distributions be regular. An incentive compatible mechanism is individually rational and ex ante
budget balanced and maximises expected welfare among all such mechanisms iff
(i) for some `l > 0` its rule agrees with (3.70) outside a set of probability zero,
(ii) the budget constraint (3.68) holds with equality, and
(iii) the payment formulas hold at all types. -/
theorem proposition_3_13 (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsSecondBest D ↔ (∃ l : ℝ, 0 < l ∧ M.q =ᵐ[prior D] discountedTrade D l) ∧
      ∫ θ, M.q θ * virtualGain D θ ∂prior D =
        (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D ∧
      M.HasTightPayments D := by
  rw [claim_3_4_K_zero]
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨l, M₀, hl, ⟨hF₀, -⟩, hq₀, hb₀, -, -⟩ := proposition_3_13_exists h1 h2 hD
    have h3 := hmax M₀ hF₀
    rw [equation_3_63 hF, equation_3_63 hF₀, hq₀] at h3
    rw [hq₀] at hb₀
    obtain ⟨h4, h5⟩ := discountedTrade_optimal hD hl hb₀ hM.rule hF.virtual_nonneg
    have h6 := h5 (le_antisymm h4 (by linarith))
    have h7 : ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0 := by
      rw [← hb₀]
      exact integral_congr_ae (h6.mono fun θ hθ => by simp only [hθ])
    refine ⟨⟨l, hl, h6⟩, h7, (hasTightPayments_iff hIC).2 ?_⟩
    exact (surplus_le hM hIC hF.isIR).2.1 (by rw [hF.surplus_eq_zero, h7])
  · rintro ⟨⟨l, hl, hq⟩, hb, hT⟩
    have hF := hT.isFeasible hM hIC hb
    refine ⟨hF, fun M' h' => ?_⟩
    have e : ∀ W : (Fin 2 → ℝ) → ℝ, ∫ θ, M.q θ * W θ ∂prior D =
        ∫ θ, discountedTrade D l θ * W θ ∂prior D := fun W =>
      integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
    rw [equation_3_63 hF, equation_3_63 h', e]
    rw [e] at hb
    have := (discountedTrade_optimal hD hl hb h'.admissible.rule h'.virtual_nonneg).1
    linarith

/-- **Proposition 3.13, uniqueness**: two second-best mechanisms have the same rule outside a set of
probability zero. -/
theorem proposition_3_13_unique (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) (h : M.IsSecondBest D) (h' : M'.IsSecondBest D) :
    M.q =ᵐ[prior D] M'.q := by
  obtain ⟨l, M₀, hl, hM₀, hq₀, hb₀, -, -⟩ := proposition_3_13_exists h1 h2 hD
  rw [hq₀] at hb₀
  have key : ∀ {N : TradeMechanism}, N.IsSecondBest D → N.q =ᵐ[prior D] discountedTrade D l := by
    intro N hN
    have h3 := hN.2 M₀ hM₀.1
    rw [equation_3_63 hN.1, equation_3_63 hM₀.1, hq₀] at h3
    obtain ⟨h4, h5⟩ := discountedTrade_optimal hD hl hb₀ hN.1.admissible.rule hN.1.virtual_nonneg
    exact h5 (le_antisymm h4 (by linarith))
  exact (key h).trans (key h').symm

/-- The restriction to deterministic rules `q ∈ {0, 1}` of Definition 3.9 does not matter: a
deterministic mechanism is second best iff no feasible deterministic mechanism is better. -/
theorem proposition_3_13_deterministic (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : M.IsSecondBest D ↔ M.IsFeasible D ∧
      ∀ M' : TradeMechanism, M'.IsFeasible D → IsYesNo D M'.q → M'.welfare D ≤ M.welfare D := by
  refine ⟨fun h => ⟨h.1, fun M' h' _ => h.2 M' h'⟩, fun h => ⟨h.1, fun M' h' => ?_⟩⟩
  obtain ⟨l, M₀, -, hM₀, hq₀, -, -, -⟩ := proposition_3_13_exists h1 h2 hD
  exact (hM₀.2 M' h').trans (h.2 M₀ hM₀.1 (by rw [hq₀]; exact (discountedTrade_isTradeRule D l).2))

/-- Börgers, p. 69: it is no loss to balance the budget exactly. A second-best mechanism yields at
least the welfare of every incentive compatible and individually rational mechanism whose expected
receipts do not exceed the expected payments. -/
theorem claim_3_4_exact_balance (h : M.IsSecondBest D) (hM' : M'.IsAdmissible D)
    (hIC : M'.IsIC D) (hIR : M'.IsIR D) (hs : 0 ≤ M'.surplus D) :
    M'.welfare D ≤ M.welfare D := by
  obtain ⟨N, a1, -, a3, a4, a5, a6⟩ := claim_3_4_surplus_to_expost hM' hIC hIR hs
  have := h.2 N ⟨a1, a4, a5, IsBalanced.exAnte fun θ _ => a3 θ⟩
  linarith

/-- Changing the rule at one type vector changes no interim expectation. -/
theorem interimMean_toggle (g : (Fin 2 → ℝ) → ℝ) (c : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) (z : ℝ) :
    interimMean D i (Function.update g c x) z = interimMean D i g z := by
  refine integral_congr_ae ?_
  have h : ∀ j : Fin 2, ∀ᵐ y ∂prior D, y j ≠ c j := fun j =>
    ae_type_ne D j (g := fun _ => c j) measurable_const fun _ _ => rfl
  filter_upwards [h 0, h 1] with y h0 h1
  have h2 : Function.update y i z ≠ c := by
    intro h3
    fin_cases i
    · exact h1 (by simpa using congrFun h3 1)
    · exact h0 (by simpa using congrFun h3 0)
  simp only [Function.update_of_ne h2]

/-- Changing the rule of a mechanism at one type vector to another decision in `{0, 1}`. -/
theorem toggle_spec (hM : M.IsAdmissible D) (c : Fin 2 → ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    (⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsAdmissible D ∧
      ((⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsIC D ↔ M.IsIC D) ∧
      ((⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsIR D ↔ M.IsIR D) ∧
      Function.update M.q c x =ᵐ[prior D] M.q := by
  have hrule : IsTradeRule D (Function.update M.q c x) := by
    refine ⟨?_, fun θ hθ => ?_⟩
    · have : Function.update M.q c x = fun θ => if θ = c then x else M.q θ := by
        funext θ; simp [Function.update_apply]
      rw [this]
      exact Measurable.ite (measurableSet_singleton c) measurable_const hM.rule.measurable
    · rw [Function.update_apply]
      split_ifs
      · rcases hx with h | h <;> simp [h]
      · exact hM.rule.mem_Icc θ hθ
  have e0 : ∀ z, interimMean D 0 (Function.update M.q c x) z = interimMean D 0 M.q z :=
    interimMean_toggle M.q c x 0
  have e1 : ∀ z, interimMean D 1 (Function.update M.q c x) z = interimMean D 1 M.q z :=
    interimMean_toggle M.q c x 1
  refine ⟨isAdmissible_mk hrule hM.measurable_tS hM.measurable_tB hM.integrable_tS
    hM.integrable_tB (fun z hz => hM.interim_tS hz) fun z hz => hM.interim_tB hz, ?_, ?_, ?_⟩
  · simp only [IsIC, IsSellerIC, IsBuyerIC, US, UB, QS, QB, TS, TB, e0, e1]
  · simp only [IsIR, US, UB, QS, QB, TS, TB, e0, e1]
  · filter_upwards [ae_type_ne D 0 (g := fun _ => c 0) measurable_const fun _ _ => rfl] with θ hθ
    exact Function.update_of_ne (fun h => hθ (by rw [h])) _ _

/-- **Proposition 3.13, "only if" with condition (i) for all `θ`, is false** as printed (Börgers,
p. 71), for all overlapping intervals and regular distributions. Take a second-best mechanism and
let trade take place also at the single type vector `(hi_S, lo_B)`: it is still second best, but
(3.70) prescribes no trade there, whatever `l > 0`. -/
theorem proposition_3_13_printed_false (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : ∃ M : TradeMechanism, M.IsSecondBest D ∧ IsYesNo D M.q ∧
      ¬∃ l : ℝ, 0 < l ∧ ∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ := by
  obtain ⟨l₀, M, hl₀, hM, hq, -, -, -⟩ := proposition_3_13_exists h1 h2 hD
  set c : Fin 2 → ℝ := ![(D 0).hi, (D 1).lo] with hc
  obtain ⟨a1, a2, a3, a4⟩ := toggle_spec hM.1.admissible c (Or.inr rfl : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1)
  set N : TradeMechanism := ⟨Function.update M.q c 1, M.tS, M.tB⟩ with hN
  have hF : N.IsFeasible D := ⟨a1, a2.2 hM.1.isIC, a3.2 hM.1.isIR, hM.1.balanced⟩
  have hcp : IsProfile D c := isProfile_two.2 ⟨hi_mem _, lo_mem _⟩
  refine ⟨N, ⟨hF, fun M' h' => (hM.2 M' h').trans (le_of_eq ?_)⟩, fun θ hθ => ?_, ?_⟩
  · rw [equation_3_63 hM.1, equation_3_63 hF]
    congr 1
    exact integral_congr_ae (a4.mono fun θ hθ => by simp only [hN, hθ])
  · simp only [hN, Function.update_apply]
    split_ifs
    · exact Or.inr rfl
    · rw [hq]; exact (discountedTrade_isTradeRule D l₀).2 θ hθ
  · rintro ⟨l, hl, h⟩
    have h3 := h c hcp
    have h4 : N.q c = 1 := by simp [hN]
    have h5 : tradeGain c < 0 := by simp only [tradeGain, hc]; simpa using h1
    have h6 : virtualGain D c < 0 := (virtualGain_le hcp).trans_lt h5
    rw [h4, discountedTrade_of_neg hl (by nlinarith)] at h3
    exact one_ne_zero h3

end TradeMechanism

/-- Börgers, p. 71: under the rule (3.70) trade takes place only if it is efficient; and if the
intervals overlap and the budget constraint holds, it has a smaller probability than in the first
best. -/
theorem claim_3_4_less_trade_than_first_best {l : ℝ} (hl : 0 < l) :
    (∀ θ, IsProfile D θ → discountedTrade D l θ ≤ efficientTrade θ) ∧
      ((D 1).lo < (D 0).hi → (D 0).lo < (D 1).hi →
        0 ≤ ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D →
        ∫ θ, discountedTrade D l θ ∂prior D < ∫ θ, efficientTrade θ ∂prior D) := by
  have h0 : ∀ θ, IsProfile D θ → discountedTrade D l θ ≤ efficientTrade θ := fun θ hθ => by
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · rw [efficientTrade_of_le h]
      exact ((discountedTrade_isTradeRule D l).1.mem_Icc θ hθ).2
    · have h5 : tradeGain θ < 0 := sub_neg.2 h
      have h6 : virtualGain D θ < 0 := (virtualGain_le hθ).trans_lt h5
      rw [discountedTrade_of_neg hl (by nlinarith)]
      exact (efficientTrade_mem θ).1
  refine ⟨h0, fun h1 h2 hb => ?_⟩
  have i1 := (discountedTrade_isTradeRule D l).1.integrable
  have i2 := (efficientTrade_isTradeRule D).1.integrable
  have h3 := (ae_isProfile D).mono h0
  refine lt_of_le_of_ne (integral_mono_ae i1 i2 h3) fun h4 => ?_
  have h5 := (integral_eq_iff_of_ae_le i1 i2 h3).1 h4
  have h6 := efficientTrade_virtual_neg h1 h2
  have h7 : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D =
      ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h5.mono fun θ hθ => by simp only [hθ])
  linarith

end Borgers.BayesianExamples
