/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisDynamicStochastic.InventoryCriticalLevels
import TopkisDynamicStochastic.InventoryExistence

/-!
# Linear holding and penalty costs (Topkis, Lemma 3.10.1, p. 173)

* `holdingPenaltyCost`: the function
  `L(z) = p ∫ ((w - z) ∨ 0) dF(w) + h ∫ ((z - w) ∨ 0) dF(w)`.
* `lemma_3_10_1`: with a penalty cost `p_t` increasing in `t`, a holding cost `h_t` decreasing in
  `t` and stochastically increasing demand, `L(z, t)` is convex in `z` and submodular in `(z, t)`.
* `claim_3_10_conditions_single`: with these costs all hypotheses of Theorem 3.10.3 and of the
  statements on critical levels hold, including the assumptions that expected values exist and that
  minima are attained, if `-h_{t,i} < c_{t,i} - γ c_{t,i+1} < p_{t,i}`.
* `claim_3_10_conditions_convex`: the same for Theorem 3.10.2, for a continuous convex production
  cost that is bounded below, and positive holding and penalty costs.

Demand has a finite mean.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The expected holding and penalty cost with the penalty `p` for each unit of unsatisfied demand
and the cost `h` of each unit of stock at the end of the period (Topkis, p. 173). -/
noncomputable def holdingPenaltyCost (p h : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  p * ∫ w, (w - z) ⊔ 0 ∂μ + h * ∫ w, (z - w) ⊔ 0 ∂μ

/-- The cost of a net inventory level `y` at the end of a period. -/
theorem holding_eq_integral {p h : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) (z : ℝ) :
    Integrable (fun w => p * (-(z - w) ⊔ 0) + h * ((z - w) ⊔ 0)) μ ∧
      holdingPenaltyCost p h μ z = ∫ w, (p * (-(z - w) ⊔ 0) + h * ((z - w) ⊔ 0)) ∂μ := by
  have h1 : Integrable (fun w => (z - w) ⊔ 0) μ := ((integrable_const z).sub hμ).pos_part
  have h2 : Integrable (fun w => (w - z) ⊔ 0) μ := (hμ.sub (integrable_const z)).pos_part
  simp only [neg_sub]
  refine ⟨(h2.const_mul p).add (h1.const_mul h), ?_⟩
  refine Eq.symm ((integral_add (h2.const_mul p) (h1.const_mul h)).trans ?_)
  rw [integral_const_mul p, integral_const_mul h, holdingPenaltyCost]

/-- The cost of a net inventory level is convex in the level. -/
theorem holding_level_convex {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) :
    ConvexOn ℝ Set.univ fun y : ℝ => p * (-y ⊔ 0) + h * (y ⊔ 0) := by
  have h1 : ConvexOn ℝ Set.univ fun y : ℝ => y ⊔ 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have h2 : ConvexOn ℝ Set.univ fun y : ℝ => -y ⊔ 0 :=
    (concaveOn_id convex_univ).neg.sup (convexOn_const 0 convex_univ)
  exact (h2.smul hp).add (h1.smul hh)

/-- **Lemma 3.10.1**, convexity (Topkis, p. 173). -/
theorem lemma_3_10_1_convex {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ConvexOn ℝ Set.univ (holdingPenaltyCost p h μ) := by
  have := inventory_future_convex (holding_level_convex hp hh)
    fun z => (holding_eq_integral hμ z).1
  exact this.congr fun z _ => (holding_eq_integral hμ z).2.symm

/-- **Lemma 3.10.1** (Topkis, p. 173): if the penalty cost `p_t ≥ 0` is increasing in `t`, the
holding cost `h_t ≥ 0` is decreasing in `t` and demand is stochastically increasing in `t`, then the
expected holding and penalty cost is convex in the level `z` and submodular in `(z, t)`. -/
theorem lemma_3_10_1 {τ : Type*} [LinearOrder τ] {T : Set τ} {p h : τ → ℝ} {μ : τ → Measure ℝ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (hi : ∀ t ∈ T, Integrable (fun w => w) (μ t))
    (hp : ∀ t ∈ T, 0 ≤ p t) (hp' : MonotoneOn p T) (hh : ∀ t ∈ T, 0 ≤ h t) (hh' : AntitoneOn h T)
    (hS : StochIncreasingOn μ T) :
    (∀ t ∈ T, ConvexOn ℝ Set.univ fun z => holdingPenaltyCost (p t) (h t) (μ t) z) ∧
      SubmodularOn (fun q : ℝ × τ => holdingPenaltyCost (p q.2) (h q.2) (μ q.2) q.1)
        (Set.univ ×ˢ T) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have := hμ t ht
    exact lemma_3_10_1_convex (hp t ht) (hh t ht) (hi t ht)
  · have hf : SubmodularOn (fun q : ℝ × τ => p q.2 * (-q.1 ⊔ 0) + h q.2 * (q.1 ⊔ 0))
        (Set.univ ×ˢ T) := by
      refine (corollary_2_6_1_prod_submodular
        (f := fun y t => p t * (-y ⊔ 0) + h t * (y ⊔ 0))).2 ?_
      intro x y s t hxy hst hs _ ht _
      have h1 : -y ⊔ 0 ≤ -x ⊔ 0 := sup_le_sup_right (neg_le_neg hxy) 0
      have h2 : x ⊔ 0 ≤ y ⊔ 0 := sup_le_sup_right hxy 0
      have h3 := mul_nonneg (sub_nonneg.2 (hp' hs.2 ht.2 hst)) (sub_nonneg.2 h1)
      have h4 := mul_nonneg (sub_nonneg.2 (hh' hs.2 ht.2 hst)) (sub_nonneg.2 h2)
      simp only
      linarith
    have h1 := corollary_3_10_1_submodular (f := fun y t => p t * (-y ⊔ 0) + h t * (y ⊔ 0)) hμ hS hf
      (fun t ht => holding_level_convex (hp t ht) (hh t ht)) fun x t ht => by
        have := hμ t ht
        exact (holding_eq_integral (hi t ht) x).1
    have he : ∀ q ∈ (Set.univ ×ˢ T : Set (ℝ × τ)),
        holdingPenaltyCost (p q.2) (h q.2) (μ q.2) q.1 = _ := fun q hq => by
      have := hμ q.2 hq.2
      exact (holding_eq_integral (hi q.2 hq.2) q.1).2
    intro q hq r hr
    have hj : q ⊔ r ∈ (Set.univ ×ˢ T : Set (ℝ × τ)) := ⟨trivial, LinearOrder.supClosed T hq.2 hr.2⟩
    have hm : q ⊓ r ∈ (Set.univ ×ˢ T : Set (ℝ × τ)) := ⟨trivial, LinearOrder.infClosed T hq.2 hr.2⟩
    have := h1 hq hr
    simp only [he q hq, he r hr, he _ hj, he _ hm] at this ⊢
    exact this

/-- The holding and penalty cost outweighs a linear cost `k z` with `-h < k < p`. -/
theorem holding_coercive {p h k ε : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (h1 : ε ≤ p - k)
    (h2 : ε ≤ h + k) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ∃ K, ∀ z, ε * |z| - K ≤ k * z + holdingPenaltyCost p h μ z := by
  have hsub : ∀ z, ∫ w, (z - w) ∂μ = z - ∫ w, w ∂μ := fun z => by
    refine (integral_sub (integrable_const z) hμ).trans ?_
    simp
  have hsub' : ∀ z, ∫ w, (w - z) ∂μ = ∫ w, w ∂μ - z := fun z => by
    refine (integral_sub hμ (integrable_const z)).trans ?_
    simp
  refine ⟨|h * ∫ w, w ∂μ| + |p * ∫ w, w ∂μ|, fun z => ?_⟩
  have i1 : Integrable (fun w => (z - w) ⊔ 0) μ := ((integrable_const z).sub hμ).pos_part
  have i2 : Integrable (fun w => (w - z) ⊔ 0) μ := (hμ.sub (integrable_const z)).pos_part
  have e1 : z - ∫ w, w ∂μ ≤ ∫ w, (z - w) ⊔ 0 ∂μ := by
    rw [← hsub]
    exact integral_mono ((integrable_const z).sub hμ) i1 fun w => le_sup_left
  have e2 : ∫ w, w ∂μ - z ≤ ∫ w, (w - z) ⊔ 0 ∂μ := by
    rw [← hsub']
    exact integral_mono (hμ.sub (integrable_const z)) i2 fun w => le_sup_left
  have e3 : 0 ≤ ∫ w, (z - w) ⊔ 0 ∂μ := integral_nonneg fun w => le_sup_right
  have e4 : 0 ≤ ∫ w, (w - z) ⊔ 0 ∂μ := integral_nonneg fun w => le_sup_right
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  have f3 := mul_nonneg hh e3
  have f4 := mul_nonneg hp e4
  have g1 := neg_abs_le (h * ∫ w, w ∂μ)
  have g2 := neg_abs_le (p * ∫ w, w ∂μ)
  have g3 := le_abs_self (h * ∫ w, w ∂μ)
  have g4 := abs_nonneg (p * ∫ w, w ∂μ)
  have g5 := abs_nonneg (h * ∫ w, w ∂μ)
  rw [holdingPenaltyCost]
  rcases le_total 0 z with hz | hz
  · have h3 := mul_le_mul_of_nonneg_right h2 hz
    rw [abs_of_nonneg hz]
    linarith
  · have h3 := mul_le_mul_of_nonneg_right h1 (neg_nonneg.2 hz)
    rw [abs_of_nonpos hz]
    linarith

/-- The holding and penalty cost grows at most linearly. -/
theorem holding_upper {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun w => w) μ) :
    ∃ K, 0 ≤ K ∧ ∀ z, holdingPenaltyCost p h μ z ≤ K * (1 + |z|) := by
  have hI : 0 ≤ ∫ w, |w| ∂μ := integral_nonneg fun w => abs_nonneg w
  have hadd : ∀ z, ∫ w, (|z| + |w|) ∂μ = |z| + ∫ w, |w| ∂μ := fun z => by
    refine (integral_add (integrable_const |z|) hμ.abs).trans ?_
    simp
  refine ⟨(p + h) * (1 + ∫ w, |w| ∂μ), by positivity, fun z => ?_⟩
  have hb : Integrable (fun w => |z| + |w|) μ := (integrable_const |z|).add hμ.abs
  have e1 : ∫ w, (z - w) ⊔ 0 ∂μ ≤ |z| + ∫ w, |w| ∂μ := by
    rw [← hadd]
    refine integral_mono ((integrable_const z).sub hμ).pos_part hb fun w => ?_
    exact sup_le ((le_abs_self _).trans (abs_sub z w)) (by positivity)
  have e2 : ∫ w, (w - z) ⊔ 0 ∂μ ≤ |z| + ∫ w, |w| ∂μ := by
    rw [← hadd]
    refine integral_mono (hμ.sub (integrable_const z)).pos_part hb fun w => ?_
    exact sup_le ((le_abs_self _).trans ((abs_sub w z).trans (add_comm _ _).le)) (by positivity)
  have f1 := mul_le_mul_of_nonneg_left e1 hh
  have f2 := mul_le_mul_of_nonneg_left e2 hp
  have f3 : 0 ≤ (p + h) * (1 + (∫ w, |w| ∂μ) * |z|) := by positivity
  rw [holdingPenaltyCost]
  linarith

/-- The inventory problem with the holding and penalty costs of Lemma 3.10.1 and the production
costs `κ`. -/
noncomputable def holdingModel {τ : Type*} (κ : ℕ → ℝ → τ → ℝ) (p h : ℕ → τ → ℝ)
    (μ : ℕ → τ → Measure ℝ) (γ : ℝ) : InventoryModel ℝ τ where
  cost := κ
  hold := fun i z t => holdingPenaltyCost (p i t) (h i t) (μ i t) z
  demand := μ
  γ := γ

variable {τ : Type*} [LinearOrder τ] (p h : ℕ → τ → ℝ) (μ : ℕ → τ → Measure ℝ) in
/-- The **conditions of Lemma 3.10.1** in each of the periods `1, …, m`, with demand of finite
mean. -/
structure HoldingConditions (T : Set τ) (m : ℕ) : Prop where
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (μ i t)
  mean : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, Integrable (fun w => w) (μ i t)
  penalty_nonneg : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 ≤ p i t
  penalty_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → MonotoneOn (p i) T
  holding_nonneg : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 ≤ h i t
  holding_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (h i) T
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (μ i) T

/-- The growth conditions for the costs of Lemma 3.10.1. -/
theorem holding_growth {τ : Type*} [LinearOrder τ] {κ : ℕ → ℝ → τ → ℝ} {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i) {c : ℕ → τ → ℝ}
    (hκ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => κ i y t)
    (hκ' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ y ∈ Y i, c i t * y - K ≤ κ i y t)
    (hc : ∀ t ∈ T, c (m + 1) t = 0)
    (hlow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, -h i t < c i t - γ * c (i + 1) t)
    (hupp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, c i t - γ * c (i + 1) t < p i t) :
    GrowthConditions (holdingModel κ p h μ γ) Y T m
        (fun i t => c i t • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z : ℝ, ε * ‖z‖ - K ≤
        (c i t • ContinuousLinearMap.id ℝ ℝ) z - γ * (c (i + 1) t • ContinuousLinearMap.id ℝ ℝ) z +
          (holdingModel κ p h μ γ).hold i z t := by
  have hco : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z : ℝ, ε * ‖z‖ - K ≤
      (c i t • ContinuousLinearMap.id ℝ ℝ) z - γ * (c (i + 1) t • ContinuousLinearMap.id ℝ ℝ) z +
        (holdingModel κ p h μ γ).hold i z t := by
    intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    have e1 := hlow h1 h2 t ht
    have e2 := hupp h1 h2 t ht
    obtain ⟨K, hK⟩ := holding_coercive (hH.penalty_nonneg h1 h2 t ht)
      (hH.holding_nonneg h1 h2 t ht) (min_le_left (p i t - (c i t - γ * c (i + 1) t))
        (h i t + (c i t - γ * c (i + 1) t))) (min_le_right _ _) (hH.mean h1 h2 t ht)
    have e3 : 0 < h i t + (c i t - γ * c (i + 1) t) := by linarith
    refine ⟨_, K, lt_min (sub_pos.2 e2) e3, fun z => ?_⟩
    have := hK z
    simp only [Real.norm_eq_abs, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, holdingModel]
    linarith
  refine ⟨⟨hγ, hH.probability, hH.mean, h0, hκ, ?_, ?_, ?_, ?_, ?_⟩, hco⟩
  · intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    exact lemma_3_10_1_convex (hH.penalty_nonneg h1 h2 t ht) (hH.holding_nonneg h1 h2 t ht)
      (hH.mean h1 h2 t ht)
  · intro t ht
    simp [hc t ht]
  · intro i h1 h2 t ht
    obtain ⟨K, hK⟩ := hκ' h1 h2 t ht
    exact ⟨K, fun y hy => hK y hy⟩
  · intro i h1 h2 t ht
    obtain ⟨ε, K, hε, hK⟩ := hco h1 h2 t ht
    refine ⟨K, fun z => ?_⟩
    have h3 := hK z
    have h4 : 0 ≤ ε * ‖z‖ := by positivity
    have h5 : -K ≤ ε * ‖z‖ - K := by linarith
    exact h5.trans h3
  · intro i h1 h2 t ht
    have := hH.probability h1 h2 t ht
    obtain ⟨K, -, hK⟩ := holding_upper (hH.penalty_nonneg h1 h2 t ht)
      (hH.holding_nonneg h1 h2 t ht) (hH.mean h1 h2 t ht)
    exact ⟨K, hK⟩

/-- **The hypotheses of Theorem 3.10.3 hold** for the holding and penalty costs of Lemma 3.10.1
(Topkis, p. 173), if the unit costs satisfy `-h_{t,i} < c_{t,i} - γ c_{t,i+1} < p_{t,i}`: expected
values exist, all minima are attained, the conditions of the theorem hold, and critical levels
exist. The sets of production levels are closed intervals that contain `0`. -/
theorem claim_3_10_conditions_single {τ : Type*} [LinearOrder τ] {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)) (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i))
    {c : ℕ → τ → ℝ} (hc : ∀ t ∈ T, c (m + 1) t = 0)
    (hd : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (fun t => c i t - γ * c (i + 1) t) T)
    (hlow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, -h i t < c i t - γ * c (i + 1) t)
    (hupp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, c i t - γ * c (i + 1) t < p i t) :
    WellPosed (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m ∧
    MinimaAttained (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m ∧
    SingleProductConditions (holdingModel (fun i y t => c i t * y) p h μ γ) Y T m c ∧
    ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T,
      (criticalLevels (holdingModel (fun i y t => c i t * y) p h μ γ) Y c m i t).Nonempty := by
  obtain ⟨hG, hco⟩ := holding_growth (κ := fun i y t => c i t * y) hH hγ h0
    (fun i h1 h2 t _ => (unitCost (c i t)).convexOn (hY h1 h2))
    (fun i _ _ t _ => ⟨0, fun y _ => by simp⟩) hc hlow hupp
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i _ _ t _ =>
    (continuous_const.mul continuous_id).continuousOn) hco, ?_, fun i h1 h2 t ht => ?_⟩
  · have hL := fun i (h1 : 1 ≤ i) (h2 : i ≤ m) => lemma_3_10_1 (hH.probability h1 h2)
      (hH.mean h1 h2) (hH.penalty_nonneg h1 h2) (hH.penalty_increasing h1 h2)
      (hH.holding_nonneg h1 h2) (hH.holding_decreasing h1 h2) (hH.demand_increasing h1 h2)
    exact ⟨hY, fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun _ _ _ _ _ _ _ => rfl, hc, hd,
      fun i h1 h2 => hH.mean h1 h2.le, fun i h1 h2 => (hL i h1 h2).1,
      fun i h1 h2 => (hL i h1 h2).2, hH.demand_increasing⟩
  · have := growth_critical_attained hG h1 h2 ht (hco h1 h2 t ht)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at this
    exact this

/-- **The hypotheses of Theorem 3.10.2 hold** for the holding and penalty costs of Lemma 3.10.1
(Topkis, p. 173), if these costs are positive and the production cost `κ_i(y)` is convex, continuous
and bounded below: expected values exist, all minima are attained, and the conditions of the theorem
hold. -/
theorem claim_3_10_conditions_convex {τ : Type*} [LinearOrder τ] {p h : ℕ → τ → ℝ}
    {μ : ℕ → τ → Measure ℝ} {γ : ℝ} {T : Set τ} {m : ℕ} (hH : HoldingConditions p h μ T m)
    (hγ : 0 ≤ γ) {Y : ℕ → Set ℝ} (h0 : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i)
    (hY' : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i)) {κ : ℕ → ℝ → ℝ}
    (hκ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ (Y i) (κ i))
    (hκc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ContinuousOn (κ i) (Y i))
    (hκb : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∃ K, ∀ y ∈ Y i, -K ≤ κ i y)
    (hh : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 < h i t)
    (hp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, 0 < p i t) :
    WellPosed (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m ∧
    MinimaAttained (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m ∧
    ConvexCostConditions (holdingModel (fun i y _ => κ i y) p h μ γ) Y T m := by
  obtain ⟨hG, hco⟩ := holding_growth (κ := fun i y _ => κ i y) (c := fun _ _ => 0) hH hγ h0
    (fun i h1 h2 t _ => hκ h1 h2) (fun i h1 h2 t _ => by
      obtain ⟨K, hK⟩ := hκb h1 h2
      exact ⟨K, fun y hy => by simpa using hK y hy⟩) (fun _ _ => rfl)
    (fun i h1 h2 t ht => by simpa using hh h1 h2 t ht)
    (fun i h1 h2 t ht => by simpa using hp h1 h2 t ht)
  refine ⟨growth_wellPosed hG, growth_minimaAttained hG hY' (fun i h1 h2 t _ => hκc h1 h2) hco, ?_⟩
  have hL := fun i (h1 : 1 ≤ i) (h2 : i ≤ m) => lemma_3_10_1 (hH.probability h1 h2)
    (hH.mean h1 h2) (hH.penalty_nonneg h1 h2) (hH.penalty_increasing h1 h2)
    (hH.holding_nonneg h1 h2) (hH.holding_decreasing h1 h2) (hH.demand_increasing h1 h2)
  exact ⟨fun i h1 h2 => ⟨0, h0 h1 h2⟩, fun i h1 h2 t _ => hκ h1 h2, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun i h1 h2 => (hL i h1 h2).1, fun i h1 h2 => (hL i h1 h2).2, hH.demand_increasing⟩

end Topkis.DynamicStochastic
