/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationExamples
import KrishnaInterdependentValues.MineralRights
import KrishnaInterdependentValues.RevenueRanking
import KrishnaInterdependentValues.TwoBidders

/-!
# Example 6.1: three bidders with a common value

Krishna, *Auction Theory*, pp. 90-91. The common value `V` is uniform on `[0, 1]`; given `V = v` the
signals of the three bidders are independent and uniform on `[0, 2 v]`.

* `mineralLaw`: the joint law of `V` and the signals; its density is `1 / (8 v³)`.
* `example_6_1_density`: the signals have the density `(4 - z²) / (16 z²)`, where `z` is the highest
  signal, and `E[V | X = x] = 2 z / (2 + z)`.
* `mineralModel`: the example as an instance of the symmetric model.
* `example_6_1`: `v(x, y) = 2 max (x, y) / (2 + max (x, y))` and `β^II(x) = 2 x / (2 + x)`.
* `example_6_1_v_not_strict`: `v` is not strictly increasing in `x`, contrary to the assumption on
  p. 89. The weaker condition `StrictTogether` holds.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform density on `(0, 1]`. -/
noncomputable def unitDensity : ℝ → ℝ := (Set.Ioc 0 1).indicator fun _ => 1

/-- **The joint law of `(V, X)` in Example 6.1.** -/
noncomputable def mineralLaw : Measure (ℝ × (Fin 3 → ℝ)) := proportionalLaw 3 2 unitDensity

theorem measurable_unitDensity : Measurable unitDensity := measurable_const.indicator
  measurableSet_Ioc

theorem isProbabilityMeasure_mineralLaw : IsProbabilityMeasure mineralLaw := by
  have h1 := isProbabilityMeasure_unitCubeLaw 3
  have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
      ENNReal.ofReal (unitDensity v)) := ⟨by
    have e : (fun v => ENNReal.ofReal (unitDensity v)) = (Set.Ioc (0 : ℝ) 1).indicator 1 := by
      funext v
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
      · simp [unitDensity, Set.indicator_of_mem hv]
      · simp [unitDensity, Set.indicator_of_notMem hv]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, e,
      lintegral_indicator_one measurableSet_Ioc]
    simp⟩
  refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable ?_)).2 inferInstance
  exact measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_const.mul measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))

/-- The signals `(0, 2]³`. -/
def mineralBox : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioc 0 2

/-- **The joint density of the signals** (Krishna, p. 90): `(4 - z²) / (16 z²)` with
`z = max (x₁, x₂, x₃)`. -/
noncomputable def mineralDensity : (Fin 3 → ℝ) → ℝ :=
  mineralBox.indicator fun x => (4 - orderStat 1 x ^ 2) / (16 * orderStat 1 x ^ 2)

/-- `E[V | X = x] = 2 z / (2 + z)` (Krishna, p. 91). -/
noncomputable def mineralValue (x : Fin 3 → ℝ) : ℝ := 2 * orderStat 1 x / (2 + orderStat 1 x)

theorem measurable_mineralValue : Measurable mineralValue := by
  have := measurable_orderStat (ι := Fin 3) 1
  unfold mineralValue; fun_prop

theorem measurable_mineralDensity : Measurable mineralDensity := by
  have := measurable_orderStat (ι := Fin 3) 1
  refine Measurable.indicator (by fun_prop) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem orderStat_mem_of_box {x : Fin 3 → ℝ} (hx : x ∈ mineralBox) :
    0 < orderStat 1 x ∧ orderStat 1 x ≤ 2 := by
  have h := fun i => hx i (Set.mem_univ i)
  refine ⟨?_, (orderStat_one_le_iff _ _).2 fun i => (h i).2⟩
  exact (h 0).1.trans_le ((orderStat_one_le_iff _ _).1 le_rfl 0)

theorem mineralDensity_nonneg (x : Fin 3 → ℝ) : 0 ≤ mineralDensity x :=
  Set.indicator_nonneg (fun x hx => by
    obtain ⟨h1, h2⟩ := orderStat_mem_of_box hx
    exact div_nonneg (by nlinarith) (by positivity)) x

/-- The joint density of `(V, X)` on the relevant range of `v`. -/
theorem mineral_joint {x : Fin 3 → ℝ} (hx : x ∈ mineralBox) (v : ℝ) :
    proportionalDensity 3 2 unitDensity (v, x) =
      (Set.Icc (orderStat 1 x / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v := by
  have h := fun i => hx i (Set.mem_univ i)
  obtain ⟨hz, -⟩ := orderStat_mem_of_box hx
  have hiff : (∀ i, 0 < x i ∧ x i ≤ 2 * v) ↔ orderStat 1 x / 2 ≤ v := by
    rw [div_le_iff₀ two_pos, orderStat_one_le_iff]
    exact ⟨fun h i => by linarith [(h i).2], fun h' i => ⟨(h i).1, by linarith [h' i]⟩⟩
  by_cases h1 : orderStat 1 x / 2 ≤ v
  · have hv : 0 < v := (half_pos hz).trans_le h1
    have e1 : proportionalDensity 3 2 unitDensity (v, x) = unitDensity v / (2 * v) ^ 3 :=
      ite_eq_left (hiff.2 h1)
    rw [e1]
    by_cases h2 : v ≤ 1
    · rw [Set.indicator_of_mem (show v ∈ Set.Icc _ _ from ⟨h1, h2⟩), unitDensity,
        Set.indicator_of_mem (show v ∈ Set.Ioc _ _ from ⟨hv, h2⟩)]
      congr 1; ring
    · rw [Set.indicator_of_notMem fun h => h2 h.2, unitDensity,
        Set.indicator_of_notMem fun h => h2 h.2, zero_div]
  · have e1 : proportionalDensity 3 2 unitDensity (v, x) = 0 := ite_eq_right fun h => h1 (hiff.1 h)
    rw [e1, Set.indicator_of_notMem fun h => h1 h.1]

theorem mineral_integrals {z : ℝ} (hz : 0 < z) (h2 : z ≤ 2) :
    ∫ v, (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v = (4 - z ^ 2) / (16 * z ^ 2) ∧
      ∫ v, v * (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v =
        2 * z / (2 + z) * ((4 - z ^ 2) / (16 * z ^ 2)) := by
  have hz2 : z / 2 ≤ 1 := by linarith
  have hpos : ∀ v ∈ Set.Icc (z / 2) 1, v ≠ 0 := fun v hv => ((half_pos hz).trans_le hv.1).ne'
  have c1 : ContinuousOn (fun v : ℝ => 1 / (8 * v ^ 3)) (Set.Icc (z / 2) 1) :=
    continuousOn_const.div (by fun_prop) fun v hv => by have := hpos v hv; positivity
  have c2 : ContinuousOn (fun v : ℝ => 1 / (8 * v ^ 2)) (Set.Icc (z / 2) 1) :=
    continuousOn_const.div (by fun_prop) fun v hv => by have := hpos v hv; positivity
  constructor
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz2
        (f := fun v => -(16 * v ^ 2)⁻¹) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop)
          fun v hv => by have := hpos v hv; positivity)) (fun v hv => ?_)
        (c1.intervalIntegrable_of_Icc hz2)]
    · field_simp; ring
    · have hv0 := hpos v (Set.Ioo_subset_Icc_self hv)
      refine ((((hasDerivAt_pow 2 v).const_mul 16).inv (by positivity)).neg).congr_deriv ?_
      field_simp
      ring
  · have e : (fun v => v * (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v) =
        (Set.Icc (z / 2) 1).indicator fun v => 1 / (8 * v ^ 2) := by
      funext v
      by_cases hv : v ∈ Set.Icc (z / 2) 1
      · have := hpos v hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
        field_simp
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz2
        (f := fun v => -(8 * v)⁻¹) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop)
          fun v hv => by have := hpos v hv; positivity)) (fun v hv => ?_)
        (c2.intervalIntegrable_of_Icc hz2)]
    · have : 2 + z ≠ 0 := by positivity
      field_simp; ring
    · have hv0 := hpos v (Set.Ioo_subset_Icc_self hv)
      refine ((((hasDerivAt_id v).const_mul 8).inv (by simpa using hv0)).neg).congr_deriv ?_
      simp only [id]
      field_simp

/-- **Example 6.1: the density of the signals and the expected value** (Krishna, pp. 90-91). If `V`
is uniform on `[0, 1]` and given `V = v` the three signals are independent and uniform on `[0, 2
v]`, then the signals have the joint density `(4 - z²) / (16 z²)`, with `z` the highest signal, and
`E[V | X = x] = 2 z / (2 + z)`. The conditional density of `V` is
`f(v | x) = (1 / (8 v³)) (16 z² / (4 - z²))` on `[z / 2, 1]`. -/
theorem example_6_1_density :
    mineralLaw.map (fun p => p.2) =
        volume.withDensity (fun x => ENNReal.ofReal (mineralDensity x)) ∧
      IsEffectiveValue mineralLaw (fun p => p.2) (fun p => p.1) mineralValue ∧
      ∀ x ∈ mineralBox, orderStat 1 x < 2 → ∀ v,
        proportionalDensity 3 2 unitDensity (v, x) / mineralDensity x =
          (Set.Icc (orderStat 1 x / 2) 1).indicator (fun v =>
            1 / (8 * v ^ 3) * (16 * orderStat 1 x ^ 2 / (4 - orderStat 1 x ^ 2))) v := by
  have hP := isProbabilityMeasure_mineralLaw
  have h0 : ∀ v, 0 ≤ unitDensity v := Set.indicator_nonneg fun _ _ => zero_le_one
  have hz : ∀ v ≤ 0, unitDensity v = 0 := fun v hv =>
    Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 hv)) _
  have hL : mineralLaw = _ := proportionalLaw_eq 3 two_pos measurable_unitDensity hz
  have hjm := measurable_proportionalDensity 3 2 measurable_unitDensity
  have hj0 : ∀ p, 0 ≤ proportionalDensity 3 2 unitDensity p := fun p => by
    unfold proportionalDensity
    split_ifs with h
    · have : 0 < 2 * p.1 := (h 0).1.trans_le (h 0).2
      exact div_nonneg (h0 _) (pow_pos this _).le
    · exact le_rfl
  have hV : Integrable (fun p : ℝ × (Fin 3 → ℝ) => p.1) mineralLaw := by
    refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    rw [hL, ae_withDensity_iff hjm.ennreal_ofReal]
    refine .of_forall fun p hp => ?_
    have hp' : proportionalDensity 3 2 unitDensity p ≠ 0 := fun h => hp (by rw [h]; simp)
    unfold proportionalDensity at hp'
    split_ifs at hp' with h
    · have h1 : unitDensity p.1 ≠ 0 := fun h' => hp' (by rw [h', zero_div])
      have h2 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := Set.mem_of_indicator_ne_zero h1
      rw [Real.norm_of_nonneg h2.1.le]; exact h2.2
    · exact absurd rfl hp'
  have hout : ∀ x, x ∉ mineralBox → ∀ v, proportionalDensity 3 2 unitDensity (v, x) = 0 := by
    intro x hx v
    by_contra hc
    unfold proportionalDensity at hc
    split_ifs at hc with h
    · have h1 : unitDensity v ≠ 0 := fun h' => hc (by simp only [h', zero_div])
      have h2 : v ∈ Set.Ioc (0 : ℝ) 1 := Set.mem_of_indicator_ne_zero h1
      exact hx fun i _ => ⟨(h i).1, (h i).2.trans (by simp only; linarith [h2.2])⟩
    · exact hc rfl
  have e1 : ∀ x, mineralDensity x = ∫ v, proportionalDensity 3 2 unitDensity (v, x) := fun x => by
    by_cases hx : x ∈ mineralBox
    · obtain ⟨a, b⟩ := orderStat_mem_of_box hx
      simp only [mineral_joint hx]
      rw [(mineral_integrals a b).1, mineralDensity, Set.indicator_of_mem hx]
    · simp only [hout x hx, integral_zero]
      exact Set.indicator_of_notMem hx _
  have e2 : ∀ x, mineralValue x * mineralDensity x =
      ∫ v, v * proportionalDensity 3 2 unitDensity (v, x) := fun x => by
    by_cases hx : x ∈ mineralBox
    · obtain ⟨a, b⟩ := orderStat_mem_of_box hx
      simp only [mineral_joint hx]
      rw [(mineral_integrals a b).2, mineralDensity, Set.indicator_of_mem hx]
      rfl
    · simp only [hout x hx, mul_zero, integral_zero]
      rw [mineralDensity, Set.indicator_of_notMem hx, mul_zero]
  obtain ⟨h1, h2⟩ := bayes_effectiveValue hjm hj0 hL hV measurable_mineralDensity
    measurable_mineralValue (.of_forall e1) (.of_forall e2)
  refine ⟨h1, h2, fun x hx hx2 v => ?_⟩
  rw [mineral_joint hx, mineralDensity, Set.indicator_of_mem hx]
  by_cases hv : v ∈ Set.Icc (orderStat 1 x / 2) 1
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, div_eq_mul_inv, inv_div]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_div]

/-! ### The example as a symmetric model -/

theorem mineral_ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * a / (2 + a) ≤ 2 * b / (2 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem mineral_ratio_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    2 * a / (2 + a) < 2 * b / (2 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem orderStat_one_cons_eq {n : ℕ} (t : ℝ) (y : Fin (n + 1) → ℝ) :
    orderStat 1 (Fin.cons t y : Fin (n + 2) → ℝ) = max t (orderStat 1 y) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [orderStat_one_le_iff, max_le_iff, orderStat_one_le_iff, Fin.forall_fin_succ]
  simp

theorem mineralData : BoundedData 1 2 mineralDensity mineralValue where
  pos := two_pos
  f_meas := measurable_mineralDensity
  f_nonneg := mineralDensity_nonneg
  f_one := by
    have hP := isProbabilityMeasure_mineralLaw
    have h1 : IsProbabilityMeasure (mineralLaw.map fun p => p.2) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hP
    rw [example_6_1_density.1] at h1
    have h2 := h1.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall mineralDensity_nonneg)
      measurable_mineralDensity.aestronglyMeasurable, h2, ENNReal.toReal_one]
  f_symm σ x := by
    have h1 : orderStat 1 (fun i => x (σ i)) = orderStat 1 x := orderStat_comp_equiv σ 1 x
    have h2 : (fun i => x (σ i)) ∈ mineralBox ↔ x ∈ mineralBox :=
      ⟨fun h i _ => by simpa using h (σ.symm i) trivial, fun h i _ => h (σ i) trivial⟩
    unfold mineralDensity
    by_cases hx : x ∈ mineralBox
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.2 hx), h1]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (h2.not.2 hx)]
  f_aff := by
    have h := affiliated_mineralRights.indicator (isSublattice_pi_linearOrder _ _) fun x hx => by
      rw [← orderStat_one_eq_sup']
      obtain ⟨h1, h2⟩ := orderStat_mem_of_box hx
      exact div_nonneg (by nlinarith) (by positivity)
    simp only [← orderStat_one_eq_sup'] at h
    exact h
  f_zero x hx := by
    obtain ⟨i, hi⟩ := hx
    exact Set.indicator_of_notMem (fun h => hi (Set.Ioc_subset_Icc_self ((show x ∈ mineralBox from
        h) i trivial))) _
  u_meas := measurable_mineralValue
  u_symm σ x y := by
    simp only [mineralValue, orderStat_one_cons_eq]
    rw [show orderStat 1 (y ∘ σ) = orderStat 1 y from orderStat_comp_equiv σ 1 y]
  u_mono x y hx _ hxy := by
    have h1 : 0 ≤ orderStat 1 x := (hx 0).1.trans ((orderStat_one_le_iff _ _).1 le_rfl 0)
    exact mineral_ratio_mono h1 ((orderStat_one_le_iff _ _).2 fun i =>
      (hxy i).trans ((orderStat_one_le_iff _ _).1 le_rfl i))
  u_zero := by
    have : orderStat 1 (fun _ : Fin 3 => (0 : ℝ)) = 0 :=
      orderStat_one_eq_of_forall_le (i := 0) fun _ => le_rfl
    simp only [mineralValue, this]; simp

/-- **Example 6.1 as a symmetric model** with three bidders. -/
noncomputable def mineralModel : SymmetricModel 1 := boundedModel mineralData

theorem mineralModel_closed {x : ℝ} : x ∈ closedSupport mineralModel.ω ↔ 0 ≤ x ∧ x ≤ 2 := by
  change x ∈ closedSupport ((2 : ℝ) : EReal) ↔ _
  rw [closedSupport_coe]; rfl

/-- **`v(x, y) = 2 max (x, y) / (2 + max (x, y))`** (Krishna, p. 91). -/
theorem mineralModel_value :
    mineralModel.IsReducedValue fun x y => 2 * max x y / (2 + max x y) := by
  refine ⟨fun t s h => ?_, fun t ht t' _ s _ s' _ h1 h2 => ?_, by simp⟩
  · have h0 : 0 < mineralModel.pairMass t s := h
    have e : ∀ z ∈ Set.Iic (fun _ : Fin 1 => s),
        mineralModel.u (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) *
          mineralModel.f (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) =
        2 * max t s / (2 + max t s) *
          mineralModel.f (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) := fun z hz => by
      have : mineralModel.u (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) =
          2 * max t s / (2 + max t s) := by
        change mineralValue _ = _
        rw [mineralValue, orderStat_one_cons_eq, orderStat_one_cons hz]
      rw [this]
    rw [SymmetricModel.condVal, setIntegral_congr_fun measurableSet_Iic e, integral_const_mul]
    exact (mul_div_cancel_right₀ _ h0.ne').symm
  · exact mineral_ratio_mono ((mineralModel_closed.1 ht).1.trans (le_max_left _ _))
      (max_le_max h1 h2)

/-- Values rise when all signals rise together, although `V` does not depend on the own signal
unless it is the highest. -/
theorem mineralModel_strictTogether : mineralModel.StrictTogether ∧ ¬ mineralModel.StrictOwn := by
  constructor
  · intro w hw a ha b hb hab
    have h0 := (mineralModel_closed.1 ha).1
    have e : ∀ θ : ℝ, 0 ≤ θ → mineralModel.u (Fin.cons θ fun l => min (w l) θ) =
        2 * θ / (2 + θ) := fun θ _ => by
      change mineralValue _ = _
      rw [mineralValue, orderStat_one_cons_eq,
        max_eq_left ((orderStat_one_le_iff _ _).2 fun l => min_le_right _ _)]
    change mineralModel.u _ < mineralModel.u _
    rw [e a h0, e b (h0.trans hab.le)]
    exact mineral_ratio_strictMono h0 hab
  · intro h
    have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → (Fin.cons t fun _ => 2 : Fin 3 → ℝ) ∈
        cube 3 mineralModel.ω := fun t h1 h2 => cons_mem_cube.2
      ⟨mineralModel_closed.2 ⟨h1, h2⟩, mem_cube.2 fun _ => mineralModel_closed.2 ⟨by norm_num,
        le_rfl⟩⟩
    have h1 := h 0 1 (fun _ => 2) one_pos (hc 0 le_rfl (by norm_num)) (hc 1 (by norm_num)
      (by norm_num))
    have e : ∀ t : ℝ, t ≤ 2 → mineralModel.u (Fin.cons t fun _ => 2) = 2 * 2 / (2 + 2) :=
      fun t ht => by
        change mineralValue _ = _
        rw [mineralValue, orderStat_one_cons_eq,
          orderStat_one_eq_of_forall_le (i := 0) fun _ => le_rfl, max_eq_right ht]
    rw [e 0 (by norm_num), e 1 (by norm_num)] at h1
    exact lt_irrefl _ h1

/-- The joint density of `(X₁, Y₁)` is positive on the diagonal, so that the comparison of revenues
applies to this example, in which the signals are dependent and there are more than two bidders. -/
theorem mineralModel_hasPosDiag : mineralModel.HasPosDiag := by
  intro y hy
  obtain ⟨h0, h2⟩ : 0 < y ∧ y < 2 := ⟨hy.1, by
    have := hy.2; change (y : EReal) < ((2 : ℝ) : EReal) at this; exact_mod_cast this⟩
  change 0 < mineralModel.pairMass y y
  have e1 : ∀ z ∈ Set.Iic (fun _ : Fin 1 => y),
      mineralModel.f (Fin.cons y (Fin.cons y z : Fin 2 → ℝ)) =
        (Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) (z 0) := fun z hz => by
    have hz0 : z 0 ≤ y := hz 0
    have ho : orderStat 1 (Fin.cons y (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) = y := by
      rw [orderStat_one_cons_eq, orderStat_one_cons hz, max_self]
    have hb : (Fin.cons y (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) ∈ mineralBox ↔
        z 0 ∈ Set.Ioc 0 y := by
      constructor
      · intro h
        exact ⟨(h 2 trivial).1, hz0⟩
      · intro h i _
        refine Fin.cases ⟨h0, h2.le⟩ (fun i => Fin.cases ⟨h0, h2.le⟩ (fun i => ?_) i) i
        rw [show i = 0 from Fin.ext (by omega)]
        exact ⟨h.1, hz0.trans h2.le⟩
    change mineralDensity _ = _
    by_cases h : z 0 ∈ Set.Ioc 0 y
    · rw [mineralDensity, Set.indicator_of_mem (hb.2 h), Set.indicator_of_mem h, ho]
    · rw [mineralDensity, Set.indicator_of_notMem (hb.not.2 h), Set.indicator_of_notMem h]
  have e2 : ∫ z in Set.Iic (fun _ : Fin 1 => y), (Set.Ioc 0 y).indicator
      (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) (z 0) =
        ∫ s in Set.Iic y, (Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) s := by
    have := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      ((Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2))) (Set.Iic y)
    rw [← this]
    refine setIntegral_congr_set (Filter.EventuallyEq.of_eq ?_)
    ext z
    simp only [Set.mem_Iic, Set.mem_preimage]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [SymmetricModel.pairMass, setIntegral_congr_fun measurableSet_Iic e1, e2,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2
      (show Set.Ioc 0 y ⊆ Set.Iic y from fun s hs => hs.2), setIntegral_const]
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0.le, smul_eq_mul]
  have : 0 < 4 - y ^ 2 := by nlinarith
  positivity

/-- **`v` need not be strictly increasing in `x`.** The book (p. 89) assumes that it is, but in
Example 6.1 `v(x, y)` does not depend on `x` for `x ≤ y`. -/
theorem example_6_1_v_not_strict : ∃ v, mineralModel.IsReducedValue v ∧ v (1 / 2) 1 = v 1 1 :=
  ⟨_, mineralModel_value, by norm_num⟩

/-- **Example 6.1** (Krishna, pp. 90-91): `v(x, y) = 2 max (x, y) / (2 + max (x, y))`, and
`β^II(x) = v(x, x) = 2 x / (2 + x)` is a symmetric equilibrium strategy in the second-price auction,
against all alternative bids. The English auction yields at least as much expected revenue. -/
theorem example_6_1 :
    mineralModel.IsReducedValue (fun x y => 2 * max x y / (2 + max x y)) ∧
      mineralModel.IsSymmetricEq (secondPrice _ 0) (fun x => 2 * x / (2 + x)) ∧
      mineralModel.expRevenue (secondPrice _ 0) (fun x => 2 * x / (2 + x)) ≤
        mineralModel.englishRevenue := by
  refine ⟨mineralModel_value, ?_, ?_⟩
  swap
  · have h := SymmetricModel.proposition_6_4 mineralModel_strictTogether.1 mineralModel_hasPosDiag
      mineralModel_value
    simpa only [SymmetricModel.secondPriceRevenue, max_self] using h
  have h := SymmetricModel.proposition_6_1 mineralModel_value fun a ha b _ hab => by
    simp only [max_self]
    exact mineral_ratio_strictMono (mineralModel_closed.1 ha).1 hab
  simpa only [max_self] using h

end Krishna.InterdependentValues
