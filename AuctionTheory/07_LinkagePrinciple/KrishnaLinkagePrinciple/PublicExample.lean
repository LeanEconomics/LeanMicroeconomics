/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.HiddenModel
import KrishnaLinkagePrinciple.LinkageExamples
import KrishnaLinkagePrinciple.PublicFirstRevenue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An example with public information

Two bidders. The public signal `S` is uniform on `[0, 1]`, and given `S = s` the signals `X₁`, `X₂`
are independent with the density `1 - s + 2 s x` on `[0, 1]`. The value of a bidder with signal `x`
whose rival has the signal `y` is `x + α (y + s)` with `α ≥ 0`. Not conditional on `S` the signals
have the density `(1 + x + y + 4 x y) / 3` and are not independent.

* `publicExample α`: the model of §7.2 of Krishna, *Auction Theory*.
* `claim_7_public_example`: it satisfies all hypotheses of the results on public information, for
  the first-price, second-price and English auctions.
* `claim_7_publicPrice_printed_false`: for `α = 0` the expression `E[β̂^I(S, z) | X₁ = x]` printed
  for `Ŵ^I(z, x)` on p. 109 is larger than the expected price conditional on winning.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The density `1 - s + 2 s x` on `[0, 1]` of a signal given `S = s`, for `s` in `[0, 1]`. -/
noncomputable def stateKernel (p : ℝ × ℝ) : ℝ :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ)).indicator (fun p => 1 - p.1 + 2 * p.1 * p.2) p

theorem stateKernel_of_mem {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stateKernel (s, x) = 1 - s + 2 * s * x :=
  Set.indicator_of_mem (s := Set.Icc 0 1 ×ˢ Set.Icc 0 1) ⟨hs, hx⟩ _

theorem stateKernel_of_notMem {s x : ℝ} (h : s ∉ Set.Icc (0 : ℝ) 1 ∨ x ∉ Set.Icc (0 : ℝ) 1) :
    stateKernel (s, x) = 0 :=
  Set.indicator_of_notMem (fun h' => h.elim (fun h => h h'.1) fun h => h h'.2) _

theorem measurable_stateKernel : Measurable stateKernel :=
  Measurable.indicator (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)

theorem stateKernel_bounds (p : ℝ × ℝ) : 0 ≤ stateKernel p ∧ stateKernel p ≤ 2 := by
  obtain ⟨s, x⟩ := p
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [stateKernel_of_mem hs hx]
      constructor
      · nlinarith [mul_nonneg hs.1 hx.1, hs.2]
      · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hx.2), hs.2]
    · rw [stateKernel_of_notMem (Or.inr hx)]; norm_num
  · rw [stateKernel_of_notMem (Or.inl hs)]; norm_num

/-- The public signal and a signal are affiliated. -/
theorem affiliated_stateKernel : Affiliated stateKernel := by
  refine AffiliatedOn.indicator (fun p hp q hq => ?_) (isSublattice_prod_set
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩) fun p hp => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total a a' with h1 | h1 <;> rcases le_total b b' with h2 | h2
    · simp only [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]
      linarith
    · simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]
      linarith
  · have h1 := (stateKernel_bounds p).1
    rwa [stateKernel, Set.indicator_of_mem hp] at h1

/-- The joint density of the public signal and the two signals. -/
noncomputable def stateSignals (s : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  stateKernel (s, x 0) * stateKernel (s, x 1)

theorem measurable_stateSignals :
    Measurable fun p : ℝ × (Fin 2 → ℝ) => stateSignals p.1 p.2 :=
  (measurable_stateKernel.comp (measurable_fst.prodMk
    ((measurable_pi_apply 0).comp measurable_snd))).mul (measurable_stateKernel.comp
      (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))

theorem stateSignals_nonneg (s : ℝ) (x : Fin 2 → ℝ) : 0 ≤ stateSignals s x :=
  mul_nonneg (stateKernel_bounds _).1 (stateKernel_bounds _).1

theorem stateSignals_le (s : ℝ) (x : Fin 2 → ℝ) : stateSignals s x ≤ 4 := by
  have h1 := stateKernel_bounds (s, x 0)
  have h2 := stateKernel_bounds (s, x 1)
  unfold stateSignals
  nlinarith

/-- Given `S = s` the density of the signals is a bilinear density. -/
theorem isBilinear_state {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsBilinear ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) where
  nonneg₀ := sq_nonneg _
  nonneg₁ := mul_nonneg (mul_nonneg zero_le_two hs.1) (sub_nonneg.2 hs.2)
  nonneg₂ := by positivity
  det := by apply le_of_eq; ring
  total := by ring

theorem stateSignals_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    stateSignals s x = bilinear ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (x 0, x 1) := by
  unfold stateSignals
  by_cases h0 : x 0 ∈ Set.Icc (0 : ℝ) 1
  · by_cases h1 : x 1 ∈ Set.Icc (0 : ℝ) 1
    · rw [stateKernel_of_mem hs h0, stateKernel_of_mem hs h1, bilinear_of_mem h0 h1]; ring
    · rw [stateKernel_of_notMem (Or.inr h1), bilinear_of_notMem (Or.inr h1), mul_zero]
  · rw [stateKernel_of_notMem (Or.inr h0), bilinear_of_notMem (Or.inl h0), zero_mul]

theorem stateSignals_off {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    stateSignals s x = 0 := by
  unfold stateSignals; rw [stateKernel_of_notMem (Or.inl hs), zero_mul]

theorem stateSignals_zero {s : ℝ} {x : Fin 2 → ℝ}
    (h : ¬ (s ∈ closedSupport 1 ∧ x ∈ cube 2 1)) : stateSignals s x = 0 := by
  have e : ∀ y : ℝ, y ∈ closedSupport 1 ↔ y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    have := closedSupport_coe (1 : ℝ)
    rw [EReal.coe_one] at this
    rw [this]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have h1 : ¬ (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) := fun h2 =>
      h ⟨(e s).2 hs, mem_cube.2 fun i => (e _).2 (by fin_cases i <;> [exact h2.1; exact h2.2])⟩
    rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
  · exact stateSignals_off hs x

theorem integral_stateSignals {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (stateSignals s) ∧ ∫ x, stateSignals s x = 1 := by
  have h1 : ∫ x, stateSignals s x = 1 := by
    simp only [stateSignals_eq hs]; exact (bilinearModel (isBilinear_state hs)).f_one
  exact ⟨not_imp_comm.1 integral_undef (by rw [h1]; exact one_ne_zero), h1⟩

/-- The marginal density of the signals is `(1 + x + y + 4 x y) / 3`. -/
theorem integral_state (x : Fin 2 → ℝ) : (Integrable fun s => stateSignals s x) ∧
    ∫ s, stateSignals s x = bilinear (1 / 3) (1 / 3) (4 / 3) (x 0, x 1) := by
  have hm : Measurable fun s => stateSignals s x :=
    measurable_stateSignals.comp measurable_prodMk_right
  have hi : Integrable fun s => stateSignals s x := by
    have h1 : IntegrableOn (fun s => stateSignals s x) (Set.Icc 0 1) :=
      Integrable.of_bound hm.aestronglyMeasurable 4 (.of_forall fun s => by
        rw [Real.norm_of_nonneg (stateSignals_nonneg _ _)]; exact stateSignals_le _ _)
    refine ((integrable_indicator_iff measurableSet_Icc).2 h1).congr (.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact Set.indicator_of_mem hs _
    · exact (Set.indicator_of_notMem hs _).trans (stateSignals_off hs x).symm
  refine ⟨hi, ?_⟩
  by_cases hx : x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  swap
  · have h1 : ∀ s, stateSignals s x = 0 := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
      · exact stateSignals_off hs x
    simp only [h1, integral_zero]
    rw [bilinear_of_notMem (by tauto)]
  rw [bilinear_of_mem hx.1 hx.2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (0 : ℝ) 1) fun s hs => stateSignals_off hs x, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∫ s in (0 : ℝ)..1, stateSignals s x =
      ∫ s in (0 : ℝ)..1, (1 - s + 2 * s * x 0) * (1 - s + 2 * s * x 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [stateSignals, stateKernel_of_mem hs hx.1, stateKernel_of_mem hs hx.2]
  rw [h1]
  set a := 2 * x 0 - 1 with ha
  set b := 2 * x 1 - 1 with hb
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => s + (a + b) * (s ^ 2 / 2) + a * b * (s ^ 3 / 3))
      ((1 - s + 2 * s * x 0) * (1 - s + 2 * s * x 1)) s := fun s _ => by
    refine (((hasDerivAt_id' s).add (((hasDerivAt_pow 2 s).div_const 2).const_mul (a + b))).add
      (((hasDerivAt_pow 3 s).div_const 3).const_mul (a * b))).congr_deriv ?_
    rw [ha, hb]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), ha, hb]
  norm_num
  ring

/-- The value `x + α (y + s)`. -/
def stateValue (α s : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 + α * (x 1 + s)

theorem stateValue_bound {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (x : Fin 2 → ℝ) :
    ‖stateValue α s x * stateSignals s x‖ ≤ (1 + 2 * α) * stateSignals s x := by
  by_cases h : s ∈ Set.Icc (0 : ℝ) 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  · obtain ⟨hs, h0, h1⟩ := h
    have h2 : 0 ≤ stateValue α s x :=
      add_nonneg h0.1 (mul_nonneg hα (add_nonneg h1.1 hs.1))
    rw [Real.norm_of_nonneg (mul_nonneg h2 (stateSignals_nonneg _ _))]
    refine mul_le_mul_of_nonneg_right ?_ (stateSignals_nonneg _ _)
    unfold stateValue
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1.2 hs.2) hα, h0.2]
  · have h3 : stateSignals s x = 0 := by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
      · exact stateSignals_off hs x
    rw [h3, mul_zero, mul_zero, norm_zero]

theorem measurable_stateValue (α : ℝ) :
    Measurable fun p : ℝ × (Fin 2 → ℝ) => stateValue α p.1 p.2 := by
  unfold stateValue; fun_prop

theorem integrable_stateSignals :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => stateSignals p.1 p.2) (volume.prod volume) := by
  refine (integrable_prod_iff measurable_stateSignals.aestronglyMeasurable).2
    ⟨.of_forall fun s => ?_, ?_⟩
  · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact (integral_stateSignals hs).1
    · simp only [stateSignals_off hs]; exact integrable_zero _ _ _
  · have h1 : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    refine h1.congr (.of_forall fun s => ?_)
    simp only [Real.norm_of_nonneg (stateSignals_nonneg _ _)]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs, (integral_stateSignals hs).2]
    · simp only [Set.indicator_of_notMem hs, stateSignals_off hs, integral_zero]

/-- **An example of the model with a public signal**: `S` is uniform on `[0, 1]`, the signals are
independent given `S = s` with the density `1 - s + 2 s x`, and the values are `x + α (y + s)`. -/
noncomputable def publicExample (α : ℝ) (hα : 0 ≤ α) : PublicModel 0 where
  ωS := 1
  ω := 1
  f := stateSignals
  u := stateValue α
  ω_pos := zero_lt_one
  f_meas := measurable_stateSignals
  f_nonneg := stateSignals_nonneg
  f_one := by
    rw [Measure.volume_eq_prod, integral_prod _ integrable_stateSignals]
    have h1 : ∀ s, ∫ x, stateSignals s x = (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s :=
      fun s => by
        by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs, (integral_stateSignals hs).2]
        · simp only [Set.indicator_of_notMem hs, stateSignals_off hs, integral_zero]
    simp only [h1]
    rw [integral_indicator measurableSet_Icc]
    simp
  f_symm s := symmetricDensity_pair (φ := fun p => stateKernel (s, p.1) * stateKernel (s, p.2))
    fun _ _ => mul_comm _ _
  f_aff := (affiliated_stateKernel.comp (φ := fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 0))
    (fun _ _ => rfl) fun _ _ => rfl).mul (affiliated_stateKernel.comp
      (φ := fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 1)) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ => (stateKernel_bounds _).1) fun _ => (stateKernel_bounds _).1
  f_zero _ _ h := stateSignals_zero h
  u_meas := measurable_stateValue α
  u_symm s σ x y := by
    have h1 : y ∘ σ = y := funext fun j => congrArg y (Subsingleton.elim (α := Fin 1) _ _)
    rw [h1]
  u_mono s _ s' _ x _ x' _ hs hx :=
    add_le_add (hx 0) (mul_le_mul_of_nonneg_left (add_le_add (hx 1) hs) hα)
  u_zero := by simp [stateValue]
  u_int := by
    rw [Measure.volume_eq_prod]
    exact (integrable_stateSignals.const_mul (1 + 2 * α)).mono'
      ((measurable_stateValue α).mul measurable_stateSignals).aestronglyMeasurable
      (.of_forall fun p => stateValue_bound hα _ _)
  u_int_slice s t ht := by
    have h1 : Integrable fun w : Fin 1 → ℝ => stateSignals s (Fin.cons t w) :=
      not_imp_comm.1 integral_undef ht.ne'
    have hm : Measurable fun w : Fin 1 → ℝ => (s, (Fin.cons t w : Fin 2 → ℝ)) :=
      measurable_const.prodMk ((measurable_fin_cons 1).comp measurable_prodMk_left)
    exact (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul measurable_stateSignals).comp hm).aestronglyMeasurable
      (.of_forall fun w => stateValue_bound hα _ _)

/-! ### The hypotheses of the results on public information -/

/-- Regularity depends only on the density and the interval of the signals. -/
theorem firstPriceRegular_congr {k : ℕ} {M M' : SymmetricModel k} (hω : M.ω = M'.ω)
    (hf : M.f = M'.f) (h : M'.FirstPriceRegular) : M.FirstPriceRegular := by
  cases M; cases M'
  simp only at hω hf
  subst hω; subst hf
  exact ⟨h.types, h.cdf_pos, h.finite, h.hazard_int⟩

/-- The first-price bids depend only on the density, the interval of the signals and `v`. -/
theorem firstPriceBid_congr {k : ℕ} {M M' : SymmetricModel k} (hω : M.ω = M'.ω)
    (hf : M.f = M'.f) (v : ℝ → ℝ → ℝ) : M.firstPriceBid v = M'.firstPriceBid v := by
  cases M; cases M'
  simp only at hω hf
  subst hω; subst hf
  rfl

variable {α : ℝ} (hα : 0 ≤ α)

theorem closedSupport_one {y : ℝ} : y ∈ closedSupport 1 ↔ y ∈ Set.Icc (0 : ℝ) 1 := by
  have := closedSupport_coe (1 : ℝ)
  rw [EReal.coe_one] at this
  rw [this]

/-- All public signals in `[0, 1]` are possible. -/
theorem publicExample_states {s : ℝ} :
    s ∈ (publicExample α hα).states ↔ s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h => closedSupport_one.1 ((publicExample α hα).states_subset h), fun h => ?_⟩
  obtain ⟨h1, h2⟩ := integral_stateSignals h
  refine ⟨?_, ?_⟩
  · change 0 < ∫ x, stateSignals s x
    rw [h2]; exact one_pos
  · have hm : Measurable fun x : Fin 2 → ℝ => (s, x) := measurable_prodMk_left
    exact (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul measurable_stateSignals).comp hm).aestronglyMeasurable
      (.of_forall fun w => stateValue_bound hα _ _)

theorem publicExample_given_f {s : ℝ} (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).f =
      (bilinearModel (isBilinear_state ((publicExample_states hα).1 hs))).f := by
  have hs' := (publicExample_states hα).1 hs
  funext x
  change stateSignals s x / (∫ x, stateSignals s x) = bilinear _ _ _ (x 0, x 1)
  rw [(integral_stateSignals hs').2, div_one, stateSignals_eq hs']

theorem publicExample_given_ω {s : ℝ} (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).ω =
      (bilinearModel (isBilinear_state ((publicExample_states hα).1 hs))).ω := EReal.coe_one.symm

theorem cons_ne_zero_of_pos {θ : ℝ} (h : 0 < θ) (w : Fin 1 → ℝ) :
    (Fin.cons θ w : Fin 2 → ℝ) ≠ fun _ => 0 := fun h' => h.ne' (by simpa using congrFun h' 0)

theorem publicExample_hasHidden : (publicExample α hα).HasHidden where
  int x := (integral_state x).1
  int_u x _ := ((integral_state x).1.const_mul (1 + 2 * α)).mono'
    (((measurable_stateValue α).mul measurable_stateSignals).comp
      measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s => stateValue_bound hα _ _)
  off := .of_forall fun s hs x => stateSignals_off (fun h => hs ((publicExample_states hα).2 h)) x
  pos x hx _ := by
    change 0 < ∫ s, stateSignals s x
    have h0 := closedSupport_one.1 (mem_cube.1 hx 0)
    have h1 := closedSupport_one.1 (mem_cube.1 hx 1)
    rw [(integral_state x).2, bilinear_of_mem h0 h1]
    have := h0.1
    have := h1.1
    positivity
  int_slice t _ := by
    have h1 : Integrable fun w : Fin 1 → ℝ => ∫ s, stateSignals s (Fin.cons t w) := by
      simp only [(integral_state _).2]
      have h2 := isBilinear_mixed.integrable_slice t
      exact (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable h2
    have hm : Measurable fun p : (Fin 1 → ℝ) × ℝ => (p.2, (Fin.cons t p.1 : Fin 2 → ℝ)) :=
      measurable_snd.prodMk ((measurable_fin_cons 1).comp (measurable_const.prodMk measurable_fst))
    refine (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul
        measurable_stateSignals).comp
          hm).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun w => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((integral_state _).1.const_mul _) (.of_forall fun s => stateValue_bound hα _ _)

/-- The model without public information in the example. -/
noncomputable def hiddenExample : SymmetricModel 0 :=
  (publicExample α hα).hidden (publicExample_hasHidden hα)

theorem hiddenExample_f : (hiddenExample hα).f = (bilinearModel isBilinear_mixed).f :=
  funext fun x => (integral_state x).2

theorem hiddenExample_ω : (hiddenExample hα).ω = (bilinearModel isBilinear_mixed).ω :=
  EReal.coe_one.symm

theorem hiddenExample_regular : (hiddenExample hα).FirstPriceRegular :=
  firstPriceRegular_congr (hiddenExample_ω hα) (hiddenExample_f hα)
    (bilinear_regular isBilinear_mixed).1

theorem publicExample_regular (s : ℝ) (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).FirstPriceRegular :=
  firstPriceRegular_congr (publicExample_given_ω hα hs) (publicExample_given_f hα hs)
    (bilinear_regular _).1

theorem publicExample_strict (s : ℝ) (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have h0 := (closedSupport_one.1 hθ).1
  have hs0 := ((publicExample_states hα).1 hs).1
  have hw0 := (closedSupport_one.1 (mem_cube.1 hw 0)).1
  have hθ0 := h0.trans_lt h
  change (publicExample α hα).givenValue s _ < (publicExample α hα).givenValue s _
  rw [PublicModel.givenValue_of_ne (cons_ne_zero_of_pos hθ0 _)]
  rcases h0.eq_or_lt with h1 | h1
  · have h2 : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) = fun _ => 0 := by
      funext j
      refine Fin.cases h1.symm (fun l => ?_) j
      simp only [Fin.cons_succ, ← h1]
      exact min_eq_right (closedSupport_one.1 (mem_cube.1 hw l)).1
    rw [h2, PublicModel.givenValue_zero]
    exact add_pos_of_pos_of_nonneg hθ0
      (mul_nonneg hα (add_nonneg (le_min hw0 hθ0.le) hs0))
  · rw [PublicModel.givenValue_of_ne (cons_ne_zero_of_pos h1 _)]
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
      (add_le_add (min_le_min_left _ h.le) le_rfl) hα)

theorem hiddenExample_strict : (hiddenExample hα).StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have hH := publicExample_hasHidden hα
  have h0 := (closedSupport_one.1 hθ).1
  have hθ0 := h0.trans_lt h
  have hcube : ∀ y ∈ closedSupport (hiddenExample hα).ω,
      (Fin.cons y fun l => min (w l) y : Fin 2 → ℝ) ∈ cube 2 (publicExample α hα).ω :=
    fun y hy => cons_mem_cube.2 ⟨hy, mem_cube.2 fun l =>
      SymmetricModel.min_mem_closedSupport (M := hiddenExample hα) (mem_cube.1 hw l) hy⟩
  -- the value is the own signal plus a mean that is nondecreasing in the profile
  have hsplit : ∀ y, 0 < y → y ∈ closedSupport (hiddenExample hα).ω →
      0 < (∫ s, stateSignals s (Fin.cons y fun l => min (w l) y)) ∧
      Integrable (fun s => α * (min (w 0) y + s) *
        stateSignals s (Fin.cons y fun l => min (w l) y)) ∧
      (hiddenExample hα).u (Fin.cons y fun l => min (w l) y) =
        y + (∫ s, α * (min (w 0) y + s) * stateSignals s (Fin.cons y fun l => min (w l) y)) /
          ∫ s, stateSignals s (Fin.cons y fun l => min (w l) y) := by
    intro y hy hyc
    set x : Fin 2 → ℝ := Fin.cons y fun l => min (w l) y
    have hx := cons_ne_zero_of_pos hy fun l => min (w l) y
    have hp : 0 < ∫ s, stateSignals s x := hH.pos x (hcube y hyc) hx
    have hi := (integral_state x).1
    have hi2 : Integrable fun s => stateValue α s x * stateSignals s x := hH.int_u x hx
    have e : ∀ s, α * (min (w 0) y + s) * stateSignals s x =
        stateValue α s x * stateSignals s x - y * stateSignals s x := fun s => by
      simp only [stateValue, x, Fin.cons_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
        Fin.cons_succ]
      ring
    have hi3 : Integrable fun s => α * (min (w 0) y + s) * stateSignals s x := by
      simp only [e]; exact hi2.sub (hi.const_mul y)
    refine ⟨hp, hi3, (PublicModel.hiddenValue_of_ne hx).trans ?_⟩
    simp only [e]
    rw [integral_sub hi2 (hi.const_mul y), integral_const_mul, sub_div,
      mul_div_cancel_right₀ _ hp.ne', add_sub_cancel]
    rfl
  have hnn : ∀ y, 0 ≤ y → 0 ≤ ∫ s, α * (min (w 0) y + s) *
      stateSignals s (Fin.cons y fun l => min (w l) y) := fun y hy => integral_nonneg fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact mul_nonneg (mul_nonneg hα (add_nonneg (le_min
        (closedSupport_one.1 (mem_cube.1 hw 0)).1 hy) hs.1)) (stateSignals_nonneg _ _)
    · rw [stateSignals_off hs, mul_zero]; exact le_rfl
  obtain ⟨p1, i1, e1⟩ := hsplit θ' hθ0 hθ'
  change (hiddenExample hα).u _ < (hiddenExample hα).u _
  rw [e1]
  rcases h0.eq_or_lt with h1 | h1
  · have h2 : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) = fun _ => 0 := by
      funext j
      refine Fin.cases h1.symm (fun l => ?_) j
      simp only [Fin.cons_succ, ← h1]
      exact min_eq_right (closedSupport_one.1 (mem_cube.1 hw l)).1
    have h3 : (hiddenExample hα).u (fun _ => 0) = 0 := (hiddenExample hα).u_zero
    rw [h2, h3]
    exact add_pos_of_pos_of_nonneg hθ0 (div_nonneg (hnn _ hθ0.le) p1.le)
  · obtain ⟨p2, i2, e2⟩ := hsplit θ h1 hθ
    rw [e2]
    refine add_lt_add_of_lt_of_le h ?_
    have hle : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) ≤ Fin.cons θ' fun l => min (w l) θ' :=
      Fin.cons_le_cons.2 ⟨h.le, fun l => min_le_min_left _ h.le⟩
    exact PublicModel.mean_mono_profile (P := publicExample α hα)
      (γ := fun s x => α * (x 1 + s))
      (fun s _ s' _ x _ x' _ h1 h2 => mul_le_mul_of_nonneg_left (add_le_add (h2 1) h1) hα)
      (by fun_prop) hle i2 i1 p2 p1

/-- **The results on public information apply to the example** (Krishna, §7.2), for every `α ≥ 0`:
revealing `S` raises the expected revenue of the first-price, second-price and English auctions.
Here `v` and `v̂(s, ·, ·)` are the value functions `reducedValue` of Chapter 6. -/
theorem claim_7_public_example : (publicExample α hα).IsHidden (hiddenExample hα) ∧
    (hiddenExample hα).firstPriceRevenue (hiddenExample hα).reducedValue ≤
      (publicExample α hα).publicRevenue (fun s hs => ((publicExample α hα).given s
        hs).firstPriceRevenue ((publicExample α hα).given s hs).reducedValue) ∧
    (hiddenExample hα).secondPriceRevenue (hiddenExample hα).reducedValue ≤
      (publicExample α hα).publicRevenue (fun s hs => ((publicExample α hα).given s
        hs).secondPriceRevenue ((publicExample α hα).given s hs).reducedValue) ∧
    (hiddenExample hα).englishRevenue ≤
      (publicExample α hα).publicRevenue (fun s hs =>
        ((publicExample α hα).given s hs).englishRevenue) := by
  classical
  have hI : (publicExample α hα).IsHidden (hiddenExample hα) := PublicModel.isHidden_hidden _
  have hRM := hiddenExample_regular hα
  have hR := publicExample_regular hα
  have huM := hiddenExample_strict hα
  have hu := publicExample_strict hα
  have hv := SymmetricModel.isReducedValue_reducedValue (M := hiddenExample hα)
  set V : ℝ → ℝ → ℝ → ℝ := fun s => if hs : s ∈ (publicExample α hα).states then
    ((publicExample α hα).given s hs).reducedValue else fun _ _ => 0 with hVdef
  have eV : ∀ s hs, V s = ((publicExample α hα).given s hs).reducedValue := fun s hs => by
    simp only [hVdef, hs, ↓reduceDIte]
  have hV : ∀ s hs, ((publicExample α hα).given s hs).IsReducedValue (V s) := fun s hs => by
    rw [eV s hs]; exact SymmetricModel.isReducedValue_reducedValue
  have hst : ∀ s ∈ (publicExample α hα).states,
      StrictMonoOn (fun x => V s x x) (closedSupport (publicExample α hα).ω) := fun s hs =>
    (hV s hs).strictMonoOn_diag (hu s hs) (hR s hs).hasPosDiag
  have hstM := hv.strictMonoOn_diag huM hRM.hasPosDiag
  refine ⟨hI, ?_, ?_, PublicModel.claim_7_public_english hI huM hu fun y hy => ?_⟩
  · have h1 := (PublicModel.claim_7_public_firstPrice hI hv hstM hRM hV hR hst).1
    have e : (fun s hs => ((publicExample α hα).given s hs).firstPriceRevenue (V s)) =
        fun s hs => ((publicExample α hα).given s hs).firstPriceRevenue
          ((publicExample α hα).given s hs).reducedValue := funext₂ fun s hs => by rw [eV s hs]
    rwa [e] at h1
  · have h1 := (PublicModel.claim_7_public_secondPrice hI hv hRM.hasPosDiag hstM hV
      (fun s hs => (hR s hs).hasPosDiag) hst).2
    have e : (fun s hs => ((publicExample α hα).given s hs).secondPriceRevenue (V s)) =
        fun s hs => ((publicExample α hα).given s hs).secondPriceRevenue
          ((publicExample α hα).given s hs).reducedValue := funext₂ fun s hs => by rw [eV s hs]
    rwa [e] at h1
  · have hy1 := closedSupport_one.1 (openSupport_subset_closedSupport _ hy)
    rw [hiddenExample_f]
    change 0 < bilinear _ _ _ (y, y)
    rw [bilinear_of_mem hy1 hy1]
    have := hy1.1
    positivity

/-! ### The expected price conditional on winning -/

/-- With private values `v̂(s, x, y) = x` in the example. -/
theorem publicExample_private (s : ℝ) (hs : s ∈ (publicExample 0 le_rfl).states) :
    ((publicExample 0 le_rfl).given s hs).IsReducedValue fun x _ => x := by
  have h := SymmetricModel.isReducedValue_two ((publicExample 0 le_rfl).given s hs)
  have e : (fun x y : ℝ => ((publicExample 0 le_rfl).given s hs).u (Fin.cons x fun _ => y)) =
      fun x _ => x := by
    funext x y
    change (publicExample 0 le_rfl).givenValue s _ = x
    by_cases h0 : (Fin.cons x fun _ => y : Fin 2 → ℝ) = fun _ => 0
    · have hx : x = 0 := by simpa using congrFun h0 0
      rw [h0, PublicModel.givenValue_zero, hx]
    · rw [PublicModel.givenValue_of_ne h0]
      change x + 0 * _ = x
      rw [zero_mul, add_zero]
  rwa [e] at h

/-- The mass of winning in a bilinear example. -/
theorem bilinear_wonMass {c₀ c₁ c₂ : ℝ} (h : IsBilinear c₀ c₁ c₂) {x z : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ w in rivalsBelow 0 z, (bilinearModel h).f (Fin.cons x w) = bilinearMass c₀ c₁ c₂ x z := by
  rw [← highestCdf_mul_marg (bilinear_types h hx hx1), bilinear_highestCdf h hx hx1 hz,
    bilinear_marg h ⟨hx.le, hx1⟩, div_mul_cancel₀ _ (h.mass_pos hx hx1 one_pos le_rfl).ne']

/-- The first-price bid of the type `1/2` given `S = s`: `(3 - s) / (6 (2 - s))`. -/
theorem publicExample_bid {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) = (3 - s) / (6 * (2 - s)) := by
  have hs' := (publicExample_states le_rfl).2 hs
  set h := isBilinear_state hs
  have h2s : 0 < 2 - s := by linarith [hs.2]
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hR := (bilinear_regular h).1
  have ho : (1 / 2 : ℝ) ∈ openSupport (bilinearModel h).ω :=
    (bilinear_open h).2 (by constructor <;> norm_num)
  have ht := hR.types _ ho
  have hf : ∀ x, (bilinearModel h).f x = ∏ i, stateKernel (s, x i) := fun x => by
    rw [Fin.prod_univ_two]; exact (stateSignals_eq hs x).symm
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := secondPrice_isIncreasingEq hv hd
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have key := (claim_7_revenue_equivalence_winnerPays (p := fun y => stateKernel (s, y)) hf hB hA
    (fun _ _ => rfl) (fun _ _ => rfl) hv
    hR.types hR.cdf_pos
    (fun i x hx => by
      rw [winPrice_firstPrice 0 _ i (hR.types x hx) (hR.cdf_pos x hx)]
      exact (hP.2.1 x (hoc hx)).1)
    (fun i x hx => bilinear_secondPrice_nonneg h i ((bilinear_open h).1 hx))).2 0 _ ho
  rw [winPrice_firstPrice 0 _ 0 ht (hR.cdf_pos _ ho), bilinear_secondPrice_eq h 0
    (by constructor <;> norm_num) (by constructor <;> norm_num)] at key
  rw [PublicModel.publicBid_of_mem hs', firstPriceBid_congr (publicExample_given_ω le_rfl hs')
    (publicExample_given_f le_rfl hs')]
  refine key.trans ?_
  rw [bilinear_highestCdf h (by norm_num) (by norm_num) (by constructor <;> norm_num)]
  have e1 : bilinearMass ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (1 / 2) 1 = 1 := by
    unfold bilinearMass; ring
  have e2 : bilinearMass ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (1 / 2) (1 / 2) =
      (2 - s) / 4 := by
    unfold bilinearMass; ring
  rw [e1, e2, div_one, div_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The formula `Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x]` is false** (Krishna, p. 109, as printed): the
expected price conditional on winning also conditions on `Y₁ < z`, which is bad news about `S`. In
the example with private values and `z = x = 1/2`, the expected price conditional on winning is
`5/18`, and the printed expression is `(1 + log 2) / 6 > 5/18`. The corrected `Ŵ^I` is
`PublicModel.publicPrice`, for which `claim_7_publicPrice_mono` and `claim_7_publicPrice_ge`
hold. -/
theorem claim_7_publicPrice_printed_false :
    (publicExample 0 le_rfl).publicPrice (hiddenExample le_rfl) (fun _ x _ => x) (1 / 2) (1 / 2) =
      5 / 18 ∧
    (∫ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
      ∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w)) /
        (∫ w : Fin 1 → ℝ, (hiddenExample le_rfl).f (Fin.cons (1 / 2) w)) =
      (1 + Real.log 2) / 6 ∧
    (5 / 18 : ℝ) < (1 + Real.log 2) / 6 := by
  have hz : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hlog := Real.log_two_gt_d9
  refine ⟨?_, ?_, by linarith⟩
  · have e1 : ∀ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
        (publicExample 0 le_rfl).wonMass s (1 / 2) (1 / 2) =
          (Set.Icc (0 : ℝ) 1).indicator (fun s => (3 - s) / 24) s := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · have h2 : 2 - s ≠ 0 := by linarith [hs.2]
        have h3 : (publicExample 0 le_rfl).wonMass s (1 / 2) (1 / 2) = (2 - s) / 4 := by
          refine (integral_congr_ae (.of_forall fun w => stateSignals_eq hs _)).trans ?_
          refine (bilinear_wonMass (isBilinear_state hs) (by norm_num) (by norm_num) hz).trans ?_
          unfold bilinearMass; ring
        rw [Set.indicator_of_mem hs, publicExample_bid hs, h3]
        field_simp
        ring
      · rw [Set.indicator_of_notMem hs, PublicModel.publicBid_of_notMem
          fun h => hs ((publicExample_states le_rfl).1 h), zero_mul]
    have e2 : ∫ w in rivalsBelow 0 (1 / 2 : ℝ), (hiddenExample le_rfl).f
        (Fin.cons (1 / 2) w) = 3 / 8 := by
      rw [hiddenExample_f, bilinear_wonMass isBilinear_mixed (by norm_num) (by norm_num) hz]
      unfold bilinearMass; norm_num
    rw [PublicModel.publicPrice, e2]
    simp only [e1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · have e1 : ∀ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
        (∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun s => (1 + (2 - s)⁻¹) / 6) s := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · have h2 : 2 - s ≠ 0 := by linarith [hs.2]
        have h3 : ∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w) = 1 := by
          refine (integral_congr_ae (.of_forall fun w => stateSignals_eq hs _)).trans ?_
          refine (bilinear_marg (isBilinear_state hs) hz).trans ?_
          unfold bilinearMass; ring
        rw [Set.indicator_of_mem hs, publicExample_bid hs, h3]
        field_simp
        ring
      · rw [Set.indicator_of_notMem hs, PublicModel.publicBid_of_notMem
          fun h => hs ((publicExample_states le_rfl).1 h), zero_mul]
    have e2 : ∫ w : Fin 1 → ℝ, (hiddenExample le_rfl).f (Fin.cons (1 / 2) w) = 1 := by
      rw [hiddenExample_f]
      refine (bilinear_marg isBilinear_mixed hz).trans ?_
      unfold bilinearMass; norm_num
    rw [e2, div_one]
    simp only [e1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => s - Real.log (2 - s))
        (1 + (2 - s)⁻¹) s := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h2 : 2 - s ≠ 0 := by linarith [hs.2]
      refine ((hasDerivAt_id' s).sub (((hasDerivAt_id' s).const_sub 2).log h2)).congr_deriv ?_
      field_simp
      ring
    have hc : ContinuousOn (fun s : ℝ => 1 + (2 - s)⁻¹) (Set.uIcc 0 1) := by
      refine continuousOn_const.add (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hs
      linarith [hs.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num

end Krishna.LinkagePrinciple
