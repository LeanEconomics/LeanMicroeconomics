/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisDynamicStochastic.InventoryHoldingCosts

/-!
# Concrete inventory problems (Topkis, Subsection 3.10.2, pp. 170-174)

Data with any number `m` of periods that satisfy all hypotheses of the theorems of the subsection,
so that none of them is vacuous. The parameter `t ≥ 0` is the size of a possible order: demand is
`0` or `t` with probability one half each, and the penalty cost `5 + t` increases with `t`.

* `theorem_3_10_2_instance`: a single product with the production cost `y²`.
* `theorem_3_10_3_instance`: a single product with the unit production cost `1` and discount factor
  `1 / 2`. In the last period the only critical level is `t`
  (`theorem_3_10_3_instance_critical`), so the optimal decisions do depend on the parameter.
* `theorem_3_10_4_instance`: two products whose costs interact, with a distribution of demand that
  does not depend on `t`.

Each instance is given for production levels in any closed interval (box) of nonnegative levels that
contains `0`, so that it also covers the upper bounds on production.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Demand is `0` or `v`, with probability one half each. -/
noncomputable def coinDemand {E : Type*} [MeasurableSpace E] [Zero E] (v : E) : Measure E :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac v

/-- `coinDemand v` is a probability measure. -/
theorem coinDemand_probability {E : Type*} [MeasurableSpace E] [Zero E] (v : E) :
    IsProbabilityMeasure (coinDemand v) := by
  refine ⟨?_⟩
  simp [coinDemand, ENNReal.inv_two_add_inv_two]

/-- Every function is integrable with respect to `coinDemand v`. -/
theorem coinDemand_integrable {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Zero E] [NormedAddCommGroup F] (v : E) (φ : E → F) : Integrable φ (coinDemand v) := by
  have h : ∀ a : E, Integrable φ ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  exact (h 0).add_measure (h v)

/-- The expectation with respect to `coinDemand v`. -/
theorem coinDemand_integral {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Zero E]
    (v : E) (φ : E → ℝ) : ∫ w, φ w ∂coinDemand v = (φ 0 + φ v) / 2 := by
  have h : ∀ a : E, Integrable φ ((2⁻¹ : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [coinDemand, integral_add_measure (h 0) (h v), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Demand is stochastically increasing in the size of the possible order. -/
theorem coinDemand_increasing (T : Set ℝ) : StochIncreasingOn (fun t : ℝ => coinDemand t) T := by
  intro S hS hm s _ t _ hst
  have h : ∀ v : ℝ, (coinDemand v).real S =
      ((S.indicator 1 (0 : ℝ) : ℝ) + S.indicator 1 v) / 2 := by
    intro v
    have := coinDemand_probability v
    rw [← integral_indicator_one hm, coinDemand_integral]
  simp only [h]
  have h1 : (S.indicator 1 s : ℝ) ≤ S.indicator 1 t := by
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hS hst hs)]
      simp
    · rw [Set.indicator_of_notMem hs]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  linarith

/-- The absolute value is convex. -/
theorem coin_abs_convex : ConvexOn ℝ Set.univ fun y : ℝ => |y| :=
  (convexOn_id convex_univ).sup (concaveOn_id convex_univ).neg

/-- The conditions of Lemma 3.10.1 for the penalty cost `5 + t`, the holding cost `1` and the
demand `0` or `t`. -/
theorem coin_holdingConditions (m : ℕ) : HoldingConditions (fun _ t => 5 + t) (fun _ _ => 1)
    (fun _ t => coinDemand t) (Set.Ici (0 : ℝ)) m where
  probability := fun _ _ _ t _ => coinDemand_probability t
  mean := fun _ _ _ t _ => coinDemand_integrable t _
  penalty_nonneg := fun _ _ _ t ht => add_nonneg (by norm_num) ht
  penalty_increasing := fun _ _ _ s _ t _ hst => add_le_add le_rfl hst
  holding_nonneg := fun _ _ _ _ _ => zero_le_one
  holding_decreasing := fun _ _ _ _ _ _ _ _ => le_rfl
  demand_increasing := fun _ _ _ => coinDemand_increasing _

/-- **An instance of Theorem 3.10.2** (Topkis, p. 172) with `m` periods and the production cost
`y²`. -/
theorem theorem_3_10_2_instance (m : ℕ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    let M := holdingModel (fun _ y _ => y ^ 2) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    WellPosed M Y (Set.Ici 0) m ∧ MinimaAttained M Y (Set.Ici 0) m ∧
      ConvexCostConditions M Y (Set.Ici 0) m :=
  claim_3_10_conditions_convex (κ := fun _ y => y ^ 2) (coin_holdingConditions m) (by norm_num) h0
    hY' (fun _ h1 h2 => (even_two.convexOn_pow).subset (Set.subset_univ _) (hY h1 h2))
    (fun _ _ _ => (continuous_pow 2).continuousOn)
    (fun _ _ _ => ⟨0, fun y _ => by simpa using sq_nonneg y⟩) (fun _ _ _ _ _ => zero_lt_one)
    fun _ _ _ t ht => add_pos_of_pos_of_nonneg (by norm_num) ht

/-- The unit production cost of the periods `1, …, m` is one, and `c_{t,m+1} = 0`. -/
noncomputable def coinCost (m : ℕ) : ℕ → ℝ → ℝ := fun i _ => if i ≤ m then 1 else 0

/-- The difference `c_{t,i} - γ c_{t,i+1}` for `coinCost` and `γ = 1 / 2`. -/
theorem coinCost_bounds {m i : ℕ} (h2 : i ≤ m) (t : ℝ) :
    1 / 2 ≤ coinCost m i t - 1 / 2 * coinCost m (i + 1) t ∧
      coinCost m i t - 1 / 2 * coinCost m (i + 1) t ≤ 1 := by
  simp only [coinCost, h2, ↓reduceIte]
  split_ifs <;> norm_num

/-- **An instance of Theorem 3.10.3** (Topkis, p. 172) and of the statements on critical levels
(p. 173), with `m` periods and the unit production cost one. -/
theorem theorem_3_10_3_instance (m : ℕ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    let M := holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    WellPosed M Y (Set.Ici 0) m ∧ MinimaAttained M Y (Set.Ici 0) m ∧
      SingleProductConditions M Y (Set.Ici 0) m (coinCost m) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ),
        (criticalLevels M Y (coinCost m) m i t).Nonempty :=
  claim_3_10_conditions_single (coin_holdingConditions m) (by norm_num) h0 hY hY'
    (fun t _ => by simp [coinCost]) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ h2 t _ => by linarith [(coinCost_bounds h2 t).1])
    fun _ _ h2 t ht => by
      have h3 : (0 : ℝ) ≤ t := ht
      linarith [(coinCost_bounds h2 t).2]

/-- In the instance of Theorem 3.10.3 the critical level of the last period is `t`: the optimal
decisions depend on the parameter. -/
theorem theorem_3_10_3_instance_critical {m : ℕ} (Y : ℕ → Set ℝ) {t : ℝ} (ht : 0 ≤ t) :
    criticalLevels (holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t)
      (fun _ _ => 1) (fun _ t => coinDemand t) (1 / 2)) Y (coinCost m) m m t = {t} := by
  set G : ℝ → ℝ := fun z => z + ((5 + t) * (((0 - z) ⊔ 0 + (t - z) ⊔ 0) / 2) +
    1 * (((z - 0) ⊔ 0 + (z - t) ⊔ 0) / 2)) with hG
  have he : criticalLevels (holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t)
      (fun _ _ => 1) (fun _ t => coinDemand t) (1 / 2)) Y (coinCost m) m m t =
        argminOn G Set.univ := by
    rw [criticalLevels]
    congr 1
    funext z
    simp only [InventoryModel.optCost_last, integral_zero, mul_zero, add_zero, holdingModel,
      holdingPenaltyCost, coinDemand_integral, coinCost, le_refl, ↓reduceIte, one_mul, hG]
  have hGt : G t = t + t / 2 := by
    simp only [hG, sub_self, sup_idem, sub_zero, sup_eq_left.2 ht,
      sup_eq_right.2 (show 0 - t ≤ 0 by linarith)]
    ring
  have hlt : ∀ z, z ≠ t → G t < G z := by
    intro z hz
    rw [hGt]
    simp only [hG]
    rcases le_total z 0 with h1 | h1
    · rw [sup_eq_left.2 (show 0 ≤ 0 - z by linarith), sup_eq_left.2 (show 0 ≤ t - z by linarith),
        sup_eq_right.2 (show z - 0 ≤ 0 by linarith), sup_eq_right.2 (show z - t ≤ 0 by linarith)]
      have h2 := mul_nonneg ht (neg_nonneg.2 h1)
      rcases h1.eq_or_lt with rfl | h3
      · have h4 : 0 < t := lt_of_le_of_ne ht hz
        nlinarith [mul_pos h4 h4]
      · nlinarith [mul_nonneg ht ht]
    · rcases le_total z t with h2 | h2
      · have h3 : z < t := lt_of_le_of_ne h2 hz
        rw [sup_eq_right.2 (show 0 - z ≤ 0 by linarith),
          sup_eq_left.2 (show 0 ≤ t - z by linarith), sup_eq_left.2 (show 0 ≤ z - 0 by linarith),
          sup_eq_right.2 (show z - t ≤ 0 by linarith)]
        nlinarith [mul_nonneg ht (sub_nonneg.2 h2)]
      · have h3 : t < z := lt_of_le_of_ne h2 (Ne.symm hz)
        rw [sup_eq_right.2 (show 0 - z ≤ 0 by linarith),
          sup_eq_right.2 (show t - z ≤ 0 by linarith), sup_eq_left.2 (show 0 ≤ z - 0 by linarith),
          sup_eq_left.2 (show 0 ≤ z - t by linarith)]
        linarith
  rw [he]
  ext z
  constructor
  · intro hz
    by_contra hne
    exact absurd (hz.2 t trivial) (not_le.2 (hlt z hne))
  · rintro rfl
    refine ⟨trivial, fun y _ => ?_⟩
    rcases eq_or_ne y z with rfl | h
    · exact le_rfl
    · exact (hlt y h).le

/-! ### Two products -/

/-- The possible orders for the two products are `1` and `2`. -/
def twoOrders : Fin 2 → ℝ := ![1, 2]

/-- Two products with unit production costs one. The holding and penalty costs are the expected
costs of the two products, with the penalty cost `5 + t` and the holding cost `1`, plus the
difference `|z₁ - z₂|` of the two levels. Demand is the vector `0` or `(1, 2)`. -/
noncomputable def twoProductModel (m : ℕ) : InventoryModel (Fin 2 → ℝ) ℝ where
  cost := fun i y t => ∑ j, coinCost m i t * y j
  hold := fun _ z t => ∑ j, ((5 + t) * ∫ w, (w j - z j) ⊔ 0 ∂coinDemand twoOrders +
    1 * ∫ w, (z j - w j) ⊔ 0 ∂coinDemand twoOrders) + |z 0 - z 1|
  demand := fun _ _ => coinDemand twoOrders
  γ := 1 / 2

/-- The holding and penalty costs of the two products in terms of `holdingPenaltyCost`. -/
theorem twoProductModel_hold (m i : ℕ) (z : Fin 2 → ℝ) (t : ℝ) : (twoProductModel m).hold i z t =
    ∑ j, holdingPenaltyCost (5 + t) 1 (coinDemand (twoOrders j)) (z j) + |z 0 - z 1| := by
  simp only [twoProductModel, holdingPenaltyCost, coinDemand_integral, Pi.zero_apply]

/-- The holding and penalty costs of the two products are submodular in the levels and the
parameter. -/
theorem twoProductModel_submodular (m i : ℕ) : SubmodularOn
    (fun p : (Fin 2 → ℝ) × ℝ => (twoProductModel m).hold i p.1 p.2) (Set.univ ×ˢ Set.Ici 0) := by
  simp only [twoProductModel_hold]
  refine lemma_2_6_1_b_submodular (submodularOn_sum _ fun j _ => ?_) ?_
  · have h := (lemma_3_10_1 (T := Set.Ici (0 : ℝ)) (p := fun t => 5 + t) (h := fun _ => 1)
      (μ := fun _ => coinDemand (twoOrders j)) (fun _ _ => coinDemand_probability _)
      (fun _ _ => coinDemand_integrable _ _) (fun t ht => add_nonneg (by norm_num) ht)
      (fun s _ t _ hst => add_le_add le_rfl hst) (fun _ _ => zero_le_one)
      (fun _ _ _ _ _ => le_rfl) fun _ _ _ _ _ _ _ _ => le_rfl).2
    rintro ⟨a, s⟩ ⟨-, hs⟩ ⟨b, t⟩ ⟨-, ht⟩
    exact h (x := (a j, s)) ⟨trivial, hs⟩ (y := (b j, t)) ⟨trivial, ht⟩
  · have h := inventory_cost_submodular (Y := Set.univ) (c := fun y : ℝ => |y|) coin_abs_convex
    rintro ⟨a, s⟩ - ⟨b, t⟩ -
    exact h (x := (a 0, a 1)) trivial (y := (b 0, b 1)) trivial

/-- The growth conditions for the two products. -/
theorem twoProductModel_growth (m : ℕ) {Y : ℕ → Set (Fin 2 → ℝ)}
    (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) :
    GrowthConditions (twoProductModel m) Y (Set.Ici 0) m
        (fun i t => LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t)) ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε K, 0 < ε ∧ ∀ z : Fin 2 → ℝ, ε * ‖z‖ - K ≤
        LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t) z -
          (twoProductModel m).γ *
            LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m (i + 1) t) z +
          (twoProductModel m).hold i z t := by
  have hn : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ |z 0| + |z 1| := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hn' : ∀ (z : Fin 2 → ℝ) j, |z j| ≤ ‖z‖ := fun z j => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z j
  have hp : ∀ v : ℝ, IsProbabilityMeasure (coinDemand v) := coinDemand_probability
  have hco : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ Set.Ici (0 : ℝ), ∃ ε K, 0 < ε ∧
      ∀ z : Fin 2 → ℝ, ε * ‖z‖ - K ≤
        LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m i t) z -
          (twoProductModel m).γ *
            LinearMap.toContinuousLinearMap (unitCosts fun _ => coinCost m (i + 1) t) z +
          (twoProductModel m).hold i z t := by
    intro i _ h2 t ht
    have ht' : (0 : ℝ) ≤ t := ht
    obtain ⟨b1, b2⟩ := coinCost_bounds h2 t
    have hK := fun j => holding_coercive (p := 5 + t) (h := 1) (ε := 1)
      (k := coinCost m i t - 1 / 2 * coinCost m (i + 1) t) (by linarith) zero_le_one
      (by linarith) (by linarith) (coinDemand_integrable (twoOrders j) fun w => w)
    choose K hK using hK
    refine ⟨1, K 0 + K 1, one_pos, fun z => ?_⟩
    have e0 := hK 0 (z 0)
    have e1 := hK 1 (z 1)
    have e2 := hn z
    have e3 := abs_nonneg (z 0 - z 1)
    rw [twoProductModel_hold]
    simp only [LinearMap.coe_toContinuousLinearMap', unitCosts_apply, Fin.sum_univ_two,
      twoProductModel]
    linarith
  refine ⟨⟨by norm_num [twoProductModel], fun _ _ _ _ _ => coinDemand_probability _, ?_, h0, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hco⟩
  · intro i _ _ t _
    exact coinDemand_integrable _ _
  · intro i h1 h2 t _
    refine ((unitCosts fun _ => coinCost m i t).convexOn (hY h1 h2)).congr fun y _ => ?_
    rw [unitCosts_apply]
    rfl
  · intro i _ _ t ht
    have hj : ∀ j : Fin 2, ConvexOn ℝ Set.univ fun z : Fin 2 → ℝ =>
        holdingPenaltyCost (5 + t) 1 (coinDemand (twoOrders j)) (z j) := fun j =>
      (lemma_3_10_1_convex (add_nonneg (by norm_num) ht) zero_le_one
        (coinDemand_integrable (twoOrders j) fun w => w)).comp_linearMap
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j)
    have ha : ConvexOn ℝ Set.univ fun z : Fin 2 → ℝ => |z 0 - z 1| :=
      coin_abs_convex.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    refine (((hj 0).add (hj 1)).add ha).congr fun z _ => ?_
    rw [twoProductModel_hold, Fin.sum_univ_two]
    rfl
  · intro t _
    ext z
    simp [coinCost]
  · intro i _ _ t _
    refine ⟨0, fun y _ => ?_⟩
    simp [twoProductModel]
  · intro i h1 h2 t ht
    obtain ⟨ε, K, hε, hK⟩ := hco h1 h2 t ht
    refine ⟨K, fun z => ?_⟩
    have h4 : 0 ≤ ε * ‖z‖ := by positivity
    have h5 : -K ≤ ε * ‖z‖ - K := by linarith
    exact h5.trans (hK z)
  · intro i _ _ t ht
    have hK := fun j => holding_upper (p := 5 + t) (h := 1) (add_nonneg (by norm_num) ht)
      zero_le_one (coinDemand_integrable (twoOrders j) fun w => w)
    choose K hK0 hK using hK
    refine ⟨K 0 + K 1 + 2, fun z => ?_⟩
    have e0 := (hK 0 (z 0)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hn' z 0)) (hK0 0))
    have e1 := (hK 1 (z 1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hn' z 1)) (hK0 1))
    have e2 := abs_sub (z 0) (z 1)
    have e3 := hn' z 0
    have e4 := hn' z 1
    rw [twoProductModel_hold, Fin.sum_univ_two]
    linarith

/-- **An instance of Theorem 3.10.4** (Topkis, p. 174) with two products and `m` periods. -/
theorem theorem_3_10_4_instance (m : ℕ) {Y : ℕ → Set (Fin 2 → ℝ)}
    (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i))
    (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) :
    WellPosed (twoProductModel m) Y (Set.Ici 0) m ∧
    MinimaAttained (twoProductModel m) Y (Set.Ici 0) m ∧
    SeveralProductsConditions (twoProductModel m) Y (Set.Ici 0) m
      (fun i t _ => coinCost m i t) := by
  obtain ⟨hG, hco⟩ := twoProductModel_growth m h0 hY
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i _ _ t _ => ?_) hco, ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [twoProductModel]
    fun_prop
  · exact ⟨fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun _ _ _ _ _ _ _ => rfl,
      fun t _ => funext fun j => by simp [coinCost], fun _ _ _ _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ j => coinDemand_integrable _ _, fun i _ _ => twoProductModel_submodular m i,
      fun _ _ _ _ _ _ _ => rfl⟩

/-- The book's sets of production levels satisfy the hypotheses of the three instances. -/
theorem freeProduction_admissible (ι : Type*) :
    (0 ∈ Set.Ici (0 : ι → ℝ) ∧ Convex ℝ (Set.Ici (0 : ι → ℝ)) ∧ IsClosed (Set.Ici (0 : ι → ℝ))) ∧
      0 ∈ Set.Ici (0 : ℝ) ∧ Convex ℝ (Set.Ici (0 : ℝ)) ∧ IsClosed (Set.Ici (0 : ℝ)) :=
  ⟨⟨Set.mem_Ici.2 le_rfl, convex_Ici 0, isClosed_Ici⟩, Set.mem_Ici.2 le_rfl, convex_Ici 0,
    isClosed_Ici⟩

/-- **The conclusions for a concrete problem** (Topkis, pp. 172-173): for the data of
`theorem_3_10_3_instance` with free production and any number of periods, there are critical levels
that increase in the parameter, and the plan that uses them has the least expected cost. -/
theorem claim_3_10_instance_conclusion (m : ℕ) :
    let M := holdingModel (fun i y t => coinCost m i t * y) (fun _ t => 5 + t) (fun _ _ => 1)
      (fun _ t => coinDemand t) (1 / 2)
    ∃ x' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ m → MonotoneOn (x' i) (Set.Ici 0)) ∧
      ∀ t, 0 ≤ t → IsPlan M freeProduction m t (fun i _ x => x ⊔ x' i t) ∧
        ∀ δ, IsPlan M freeProduction m t δ → ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
          M.planCost (fun i _ x => x ⊔ x' i t) m i h x t ≤ M.planCost δ m i h x t := by
  intro M
  obtain ⟨hW, -, hC, hne⟩ := theorem_3_10_3_instance m (Y := freeProduction)
    (fun _ _ _ => Set.mem_Ici.2 le_rfl) (fun _ _ _ => convex_Ici 0) fun _ _ _ => isClosed_Ici
  obtain ⟨x', hx'⟩ := claim_3_10_critical_levels_increasing hW hC hne
  refine ⟨x', fun i h1 h2 => (hx' i h1 h2).1, fun t ht => ?_⟩
  obtain ⟨hp, ho⟩ := claim_3_10_order_up_to_optimal hW hC ht (x' := fun i => x' i t)
    fun i h1 h2 => (hx' i h1 h2).2 t ht
  exact ⟨hp, fun δ hδ i h1 h2 h x => (ho i h1 h2 h x).2 δ hδ⟩

end Topkis.DynamicStochastic
