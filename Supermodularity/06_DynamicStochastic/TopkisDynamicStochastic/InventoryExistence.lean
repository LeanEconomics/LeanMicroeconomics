/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Compact
import TopkisDynamicStochastic.InventoryMonotone

/-!
# When the inventory problem is well posed (Topkis, pp. 169 and 171)

The book assumes that expected values exist and that "all minima are attained" in the inventory
problem. Here both follow from conditions on the data.

* `GrowthConditions`: production, holding and penalty costs are convex, demand has a finite mean,
  holding and penalty costs grow at most linearly, and production costs are bounded below by linear
  functions `a_i(y)` such that `(a_i - γ a_{i+1})(z) + L_i(z, t)` is bounded below. With `a_i = 0`
  this covers all costs that are bounded below; with `a_i(y) = c_{t,i} · y` it covers the linear
  production costs of pp. 172-174.
* `growth_wellPosed`: under these conditions the standing assumptions `WellPosed` hold.
* `growth_minimaAttained`: all minima in (3.10.1) are attained if in addition production costs are
  continuous on closed sets of production levels and `(a_i - γ a_{i+1})(z) + L_i(z, t)` grows at
  least linearly in the norm of `z`.
* `growth_critical_attained`: the minimum over all levels `z`, which defines the critical levels, is
  then attained too.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.ComparativeStatics

variable {E τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable (M : InventoryModel E τ) (Y : ℕ → Set E) in
/-- **Conditions on the data** under which the inventory problem is well posed. -/
structure GrowthConditions (T : Set τ) (m : ℕ) (a : ℕ → τ → E →L[ℝ] ℝ) : Prop where
  γ_nonneg : 0 ≤ M.γ
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t)
  mean : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, Integrable (fun w => w) (M.demand i t)
  zero_mem : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → 0 ∈ Y i
  cost_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => M.cost i y t
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  last : ∀ t ∈ T, a (m + 1) t = 0
  cost_lower : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ y ∈ Y i, a i t y - K ≤ M.cost i y t
  hold_lower : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ z,
    -K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t
  hold_upper : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ K, ∀ z, M.hold i z t ≤ K * (1 + ‖z‖)

/-- The growth of the function `f_i(x, t)` that is preserved by the backward induction. -/
def LinearGrowth (V : E → ℝ) (b : E →L[ℝ] ℝ) : Prop :=
  ConvexOn ℝ Set.univ V ∧ ∃ K, ∀ x, -b x - K ≤ V x ∧ V x ≤ K * (1 + ‖x‖)

omit [MeasurableSpace E] in
/-- A function of linear growth is bounded in absolute value by a multiple of `1 + ‖x‖`. -/
theorem LinearGrowth.abs_le {V : E → ℝ} {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) :
    ∃ K, 0 ≤ K ∧ ∀ x, |V x| ≤ K * (1 + ‖x‖) := by
  obtain ⟨-, K, hK⟩ := h
  refine ⟨|K| + ‖b‖, by positivity, fun x => ?_⟩
  have h1 := (hK x).1
  have h2 := (hK x).2
  have h3 := b.le_opNorm x
  rw [Real.norm_eq_abs] at h3
  have h4 := le_abs_self (b x)
  have h5 := le_abs_self K
  have h6 := norm_nonneg x
  have h7 := norm_nonneg b
  have h8 := abs_nonneg K
  have h9 : 0 ≤ |K| * ‖x‖ := by positivity
  have h10 : K * (1 + ‖x‖) ≤ |K| * (1 + ‖x‖) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have h11 : 0 ≤ ‖b‖ * ‖x‖ := by positivity
  rw [_root_.abs_le]
  constructor <;> nlinarith

/-- If `V` has linear growth and demand has a finite mean, then `V(z - w)` is integrable. -/
theorem LinearGrowth.integrable [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) (z : E) : Integrable (fun w => V (z - w)) μ := by
  have hc : Continuous V := by
    rw [← continuousOn_univ]
    exact h.1.continuousOn isOpen_univ
  obtain ⟨K, hK0, hK⟩ := LinearGrowth.abs_le h
  have hb : Integrable (fun w => K * (1 + ‖z‖) + K * ‖w‖) μ :=
    (integrable_const _).add (hμ.norm.const_mul K)
  refine hb.mono' (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hK _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_sub_le z w) hK0
  linarith

/-- The expected future cost is bounded below by a linear function. -/
theorem LinearGrowth.integral_lower [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) : ∃ K, ∀ z, -b z - K ≤ ∫ w, V (z - w) ∂μ := by
  obtain ⟨K, hK⟩ := h.2
  refine ⟨K - ∫ w, b w ∂μ, fun z => ?_⟩
  have hb : Integrable (fun w => b w) μ := b.integrable_comp hμ
  have h1 : ∫ w, ((-b z - K) + b w) ∂μ ≤ ∫ w, V (z - w) ∂μ := by
    refine integral_mono ((integrable_const _).add hb) (h.integrable hμ z) fun w => ?_
    have := (hK (z - w)).1
    rw [map_sub] at this
    simp only
    linarith
  have h2 : ∫ w, ((-b z - K) + b w) ∂μ = (-b z - K) + ∫ w, b w ∂μ := by
    refine (integral_add (integrable_const (-b z - K)) hb).trans ?_
    simp
  linarith

/-- The expected future cost grows at most linearly. -/
theorem LinearGrowth.integral_upper [FiniteDimensional ℝ E] [BorelSpace E] {V : E → ℝ}
    {b : E →L[ℝ] ℝ} (h : LinearGrowth V b) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w => w) μ) :
    ∃ K, 0 ≤ K ∧ ∀ z, ∫ w, V (z - w) ∂μ ≤ K * (1 + ‖z‖) := by
  obtain ⟨K, hK0, hK⟩ := h.abs_le
  have hI : 0 ≤ ∫ w, ‖w‖ ∂μ := integral_nonneg fun w => norm_nonneg w
  refine ⟨K + K * ∫ w, ‖w‖ ∂μ, by positivity, fun z => ?_⟩
  have h1 : ∫ w, V (z - w) ∂μ ≤ ∫ w, (K * (1 + ‖z‖) + K * ‖w‖) ∂μ := by
    refine integral_mono (h.integrable hμ z) ((integrable_const _).add (hμ.norm.const_mul K))
      fun w => ?_
    have h2 := (le_abs_self _).trans (hK (z - w))
    have h3 := mul_le_mul_of_nonneg_left (norm_sub_le z w) hK0
    simp only
    linarith
  have h2 : ∫ w, (K * (1 + ‖z‖) + K * ‖w‖) ∂μ = K * (1 + ‖z‖) + K * ∫ w, ‖w‖ ∂μ := by
    refine (integral_add (integrable_const _) (hμ.norm.const_mul K)).trans ?_
    rw [integral_const_mul K fun w : E => ‖w‖]
    simp
  have h3 : 0 ≤ K * (∫ w, ‖w‖ ∂μ) * ‖z‖ := by positivity
  linarith

/-- A lower bound for the cost of a level after production, if `f_{i+1}` has linear growth. -/
theorem growth_level_lower [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (h : LinearGrowth (fun x => M.optCost Y m (i + 1) x t) (a (i + 1) t)) :
    ∃ K, ∀ x z, z - x ∈ Y i → a i t z - M.γ * a (i + 1) t z + M.hold i z t - a i t x - K ≤
      M.levelCost Y m i z x t := by
  have := hG.probability h1 h2 t ht
  obtain ⟨K₁, hK₁⟩ := hG.cost_lower h1 h2 t ht
  obtain ⟨K₂, hK₂⟩ := h.integral_lower (hG.mean h1 h2 t ht)
  refine ⟨K₁ + M.γ * K₂, fun x z hz => ?_⟩
  have h3 := hK₁ _ hz
  have h4 := mul_le_mul_of_nonneg_left (hK₂ z) hG.γ_nonneg
  rw [map_sub] at h3
  rw [InventoryModel.levelCost]
  linarith

/-- The costs that are minimized are bounded below, if `f_{i+1}` has linear growth. -/
theorem growth_bddBelow [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (h : LinearGrowth (fun x => M.optCost Y m (i + 1) x t) (a (i + 1) t)) :
    ∃ K, ∀ x, ∀ b ∈ (fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}, -a i t x - K ≤ b := by
  obtain ⟨K₁, hK₁⟩ := growth_level_lower hG h1 h2 ht h
  obtain ⟨K₂, hK₂⟩ := hG.hold_lower h1 h2 t ht
  refine ⟨K₁ + K₂, fun x => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h3 := hK₁ x z hz
  have h4 := hK₂ z
  simp only
  linarith

/-- Under the growth conditions each `f_i(x, t)` is convex and of linear growth in `x`. -/
theorem growth_optCost [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {t : τ} (ht : t ∈ T) : ∀ i, 1 ≤ i → i ≤ m + 1 →
      LinearGrowth (fun x => M.optCost Y m i x t) (a i t) := by
  refine inventory_backward ?_ ?_
  · refine ⟨?_, 0, fun x => ?_⟩
    · simp only [M.optCost_last]
      exact convexOn_const 0 convex_univ
    · simp [M.optCost_last, hG.last t ht]
  · intro i h1 h2 ih
    have := hG.probability h1 h2 t ht
    obtain ⟨K₁, hK₁⟩ := growth_bddBelow hG h1 h2 ht ih
    obtain ⟨K₂, hK₂⟩ := hG.hold_upper h1 h2 t ht
    obtain ⟨K₃, hK₃, hK₃'⟩ := ih.integral_upper (hG.mean h1 h2 t ht)
    have hzero : ∀ x : E, x ∈ {z | z - x ∈ Y i} := fun x => by
      simpa using hG.zero_mem h1 h2
    refine ⟨inventory_convex_one h2 hG.γ_nonneg (ih.integrable (hG.mean h1 h2 t ht))
      (fun x => ⟨_, hK₁ x⟩) ⟨0, hG.zero_mem h1 h2⟩ (hG.cost_convex h1 h2 t ht)
      (hG.hold_convex h1 h2 t ht) ih.1, |K₁| + |M.cost i 0 t| + |K₂| + M.γ * K₃, fun x => ?_⟩
    have e1 : 0 ≤ |K₁| := abs_nonneg _
    have e2 : 0 ≤ |M.cost i 0 t| := abs_nonneg _
    have e3 : 0 ≤ |K₂| := abs_nonneg _
    have e4 : 0 ≤ M.γ * K₃ := mul_nonneg hG.γ_nonneg hK₃
    have e5 : 0 ≤ ‖x‖ := norm_nonneg x
    constructor
    · have h3 : -a i t x - K₁ ≤ M.optCost Y m i x t := by
        rw [M.optCost_eq Y h2]
        exact le_csInf ⟨_, x, hzero x, rfl⟩ (hK₁ x)
      have := le_abs_self K₁
      simp only
      linarith
    · have h3 : M.optCost Y m i x t ≤ M.levelCost Y m i x x t := by
        rw [M.optCost_eq Y h2]
        exact csInf_le ⟨_, hK₁ x⟩ ⟨x, hzero x, rfl⟩
      rw [InventoryModel.levelCost, sub_self] at h3
      have h4 := mul_le_mul_of_nonneg_left (hK₃' x) hG.γ_nonneg
      have h5 := hK₂ x
      have h6 := le_abs_self (M.cost i 0 t)
      have h7 : K₂ * (1 + ‖x‖) ≤ |K₂| * (1 + ‖x‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h8 : 0 ≤ (|K₁| + |M.cost i 0 t|) * ‖x‖ := by positivity
      simp only
      linarith

/-- **The standing assumptions follow from conditions on the data** (Topkis, pp. 169 and 171): the
expected future costs exist and the costs to be minimized are bounded below. -/
theorem growth_wellPosed [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) : WellPosed M Y T m := by
  refine ⟨hG.γ_nonneg, hG.probability, fun i h1 h2 t ht z => ?_, fun i h1 h2 t ht x => ?_⟩
  · have := hG.probability h1 h2 t ht
    exact (growth_optCost hG ht (i + 1) (by omega) (by omega)).integrable (hG.mean h1 h2 t ht) z
  · obtain ⟨K, hK⟩ :=
      growth_bddBelow hG h1 h2 ht (growth_optCost hG ht (i + 1) (by omega) (by omega))
    exact ⟨_, hK x⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] in
/-- A function that is continuous on a nonempty closed set and grows at least linearly in the norm
attains its minimum on the set. -/
theorem growth_attained [ProperSpace E] {φ : E → ℝ} {S : Set E} (hS : IsClosed S)
    (hne : S.Nonempty) (hφ : ContinuousOn φ S) {ε K : ℝ} (hε : 0 < ε)
    (h : ∀ z ∈ S, ε * ‖z‖ - K ≤ φ z) : (argminOn φ S).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨z, hz, hmin⟩ := hφ.exists_isMinOn' hS hz₀ (by
    rw [Filter.eventually_inf_principal]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop
      ((φ z₀ + K) / ε)] with z hz hzS
    have h1 := h z hzS
    have h2 := (div_le_iff₀ hε).1 hz
    linarith)
  exact ⟨z, hz, fun y hy => hmin hy⟩

/-- The cost of the level after production, apart from the production cost, is continuous. -/
theorem growth_continuous [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) :
    Continuous fun z => M.hold i z t +
      M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t := by
  have h := (hG.hold_convex h1 h2 t ht).add ((inventory_future_convex
    (growth_optCost hG ht (i + 1) (by omega) (by omega)).1
    ((growth_wellPosed hG).integrable h1 h2 t ht)).smul hG.γ_nonneg)
  rw [← continuousOn_univ]
  exact h.continuousOn isOpen_univ

/-- **All minima in (3.10.1) are attained** (Topkis, p. 171) if production costs are continuous on
closed sets of production levels and the holding and penalty costs outweigh the linear bounds. -/
theorem growth_minimaAttained [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsClosed (Y i))
    (hc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ContinuousOn (fun y => M.cost i y t) (Y i))
    (hL : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∃ ε K, 0 < ε ∧ ∀ z,
      ε * ‖z‖ - K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t) :
    MinimaAttained M Y T m := by
  intro i h1 h2 t ht x
  have := FiniteDimensional.proper ℝ E
  obtain ⟨K₁, hK₁⟩ :=
    growth_level_lower hG h1 h2 ht (growth_optCost hG ht (i + 1) (by omega) (by omega))
  obtain ⟨ε, K₂, hε, hK₂⟩ := hL h1 h2 t ht
  have hsub : Continuous fun z : E => z - x := continuous_id.sub continuous_const
  refine growth_attained ((hY h1 h2).preimage hsub)
    ⟨x, by simpa using hG.zero_mem h1 h2⟩ ?_ hε (K := K₂ + a i t x + K₁) fun z hz => ?_
  · have h3 : ContinuousOn (fun z => M.cost i (z - x) t) {z | z - x ∈ Y i} :=
      (hc h1 h2 t ht).comp hsub.continuousOn fun z hz => hz
    refine (h3.add (growth_continuous hG h1 h2 ht).continuousOn).congr fun z _ => ?_
    simp only [InventoryModel.levelCost, Pi.add_apply]
    ring
  · have h3 := hK₁ x z hz
    have h4 := hK₂ z
    linarith

/-- **The minimum over all levels is attained** (Topkis, p. 173): the function
`a_i(z) + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)` has a minimizer. -/
theorem growth_critical_attained [FiniteDimensional ℝ E] [BorelSpace E] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m : ℕ} {a : ℕ → τ → E →L[ℝ] ℝ}
    (hG : GrowthConditions M Y T m a) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (hL : ∃ ε K, 0 < ε ∧ ∀ z, ε * ‖z‖ - K ≤ a i t z - M.γ * a (i + 1) t z + M.hold i z t) :
    (argminOn (fun z => a i t z + M.hold i z t +
      M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) Set.univ).Nonempty := by
  have := FiniteDimensional.proper ℝ E
  have := hG.probability h1 h2 t ht
  obtain ⟨K₁, hK₁⟩ := (growth_optCost hG ht (i + 1) (by omega) (by omega)).integral_lower
    (hG.mean h1 h2 t ht)
  obtain ⟨ε, K₂, hε, hK₂⟩ := hL
  refine growth_attained isClosed_univ ⟨0, trivial⟩ ?_ hε (K := K₂ + M.γ * K₁) fun z _ => ?_
  · refine ((a i t).continuous.add (growth_continuous hG h1 h2 ht)).continuousOn.congr
      fun z _ => ?_
    simp only [add_assoc, Pi.add_apply]
  · have h3 := mul_le_mul_of_nonneg_left (hK₁ z) hG.γ_nonneg
    have h4 := hK₂ z
    linarith

end Topkis.DynamicStochastic
