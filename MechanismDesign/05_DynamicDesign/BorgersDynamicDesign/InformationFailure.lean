/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.Information
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 11.10 without Assumption 11.1

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (p. 223).

The book says that Proposition 11.10 may fail if Assumption 11.1 is violated, in particular if the
optimal rule with a public signal `γ` is not increasing in `γ`, and refers to Problem 11.5(c), which
has discrete ex ante types.

* `claim_11_2_public_optimum`: with a public signal it is enough that `ψ̃(τ, γ)` is increasing in
  `τ`; the good is then sold iff `ψ̃ ≥ c`.
* `claim_11_2_private_loss`: if on a rectangle of low signals `ψ̃ > c`, and on a rectangle of higher
  signals, for the same ex ante types, `ψ̃ < c`, then every mechanism for a private signal earns
  strictly less than `E[max(ψ - c, 0)]`.
* `failModel`: a model that satisfies all assumptions of p. 205 (`failModel_isPrinted`), but not
  Assumption 11.1. `claim_11_2_extension_fails`: both statements apply to it, so the seller loses
  if the signal is private, and Proposition 11.10 fails.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C C' : ℝ}

/-- **The optimum with a public signal** (Börgers, p. 222). If `ψ̃(τ, γ)` is increasing in the ex
ante type, then selling the good iff `ψ̃(τ, γ) ≥ c` is optimal with observable `γ`, whether or not
this rule is increasing in `γ`. -/
theorem claim_11_2_public_optimum (hM : M.IsSmooth C) (hl : M.IsLipDens C') {c : ℝ}
    (hmono : ∀ γ ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun τ => M.signal.virt τ γ) M.anteSet) :
    M.signal.IsProfitMaxObs
      (M.signal.implementObs fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0) c ∧
    M.signal.profit (M.signal.implementObs fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0) c =
      M.maxProfit c := by
  classical
  have hS := M.signal_isSmooth hM hl
  have hind : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}, AEMeasurable f μ →
      AEStronglyMeasurable (fun x => if c ≤ f x then (1 : ℝ) else 0) μ := fun hf => by
    have : Measurable fun y : ℝ => if c ≤ y then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact (this.comp_aemeasurable hf).aestronglyMeasurable
  obtain ⟨h1, h2⟩ := SignalModel.implementObs_isFeasible hS
    (fun τ hτ => Filter.Eventually.of_forall fun γ => SeqModel.qslope_nonneg hM hτ γ)
    (q := fun τ γ => if c ≤ M.signal.virt τ γ then 1 else 0)
    (fun τ _ γ _ => by split_ifs <;> simp) (fun τ hτ => hind
      ((hS.int_val τ hτ).sub ((hS.int_slope τ hτ).const_mul _)).aestronglyMeasurable.aemeasurable)
    (hind hS.integrable_virt.aestronglyMeasurable.aemeasurable)
    (fun γ hγ τ hτ τ' hτ' h => by
      beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hmono γ hγ hτ hτ' h)) b
      · exact zero_le_one
      · exact le_rfl)
  have hv := (h1.profit_le hS c).2 h2 (Filter.Eventually.of_forall fun z =>
    ⟨fun h => ite_eq_left h.le, fun h => ite_eq_right (not_le.2 h)⟩)
  refine ⟨⟨h1, fun K' hK' => ?_⟩, hv.trans (hM.signal_maxProfit c)⟩
  rw [hv]
  exact (hK'.profit_le hS c).1

/-- **When the seller loses because the signal is private** (Börgers, p. 223). If the pointwise
optimal rule serves the signals in `(γ₁, γ₂)` but not the higher signals in `(γ₃, γ₄)`, for all ex
ante types in `(τ₁, τ₂)`, then no mechanism with a private signal reaches `E[max(ψ - c, 0)]`: the
rule is not increasing in `θ`, against Proposition 11.3(i). -/
theorem claim_11_2_private_loss (hM : M.IsSmooth C) {c τ₁ τ₂ γ₁ γ₂ γ₃ γ₄ : ℝ}
    (h1 : M.ante.lo ≤ τ₁) (h2 : τ₁ < τ₂) (h3 : τ₂ ≤ M.ante.hi) (h4 : 0 ≤ γ₁) (h5 : γ₁ < γ₂)
    (h6 : γ₂ ≤ γ₃) (h7 : γ₃ < γ₄) (h8 : γ₄ ≤ 1)
    (hpos : ∀ τ ∈ Set.Ioo τ₁ τ₂, ∀ γ ∈ Set.Ioo γ₁ γ₂, c < M.signal.virt τ γ)
    (hneg : ∀ τ ∈ Set.Ioo τ₁ τ₂, ∀ γ ∈ Set.Ioo γ₃ γ₄, M.signal.virt τ γ < c)
    (hK : K.IsFeasible M) : K.profit M c < M.maxProfit c := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  refine lt_of_le_of_ne (hK.profit_le hM c).1 fun he => ?_
  have hp := M.ae_toTypes (((hK.profit_le hM c).2).1 he).2
  have hp2 := Measure.ae_ae_of_ae_prod hp
  have hex : ∃ τ ∈ Set.Ioo τ₁ τ₂, ∀ᵐ γ ∂unitLaw,
      (c < M.virt τ (M.quant τ γ) → K.q τ (M.quant τ γ) = 1) ∧
        (M.virt τ (M.quant τ γ) < c → K.q τ (M.quant τ γ) = 0) := by
    have hne := (M.ante.measure_Ioo_pos h1 h2 h3).ne'
    obtain ⟨τ, hτ, hτ'⟩ := Filter.Frequently.exists
      ((frequently_ae_mem_iff.2 hne).and_eventually hp2)
    exact ⟨τ, hτ, hτ'⟩
  obtain ⟨τ, hτ, hq⟩ := hex
  have hin : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ γ ∈ Set.Ioo a b,
      (c < M.virt τ (M.quant τ γ) → K.q τ (M.quant τ γ) = 1) ∧
        (M.virt τ (M.quant τ γ) < c → K.q τ (M.quant τ γ) = 0) := fun a b ha hab hb => by
    have hne : unitLaw (Set.Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)), Real.volume_Ioo]
      simpa using hab
    obtain ⟨γ, hγ, hγ'⟩ := Filter.Frequently.exists
      ((frequently_ae_mem_iff.2 hne).and_eventually hq)
    exact ⟨γ, hγ, hγ'⟩
  obtain ⟨x, hx, hx1, -⟩ := hin γ₁ γ₂ h4 h5 (h6.trans (h7.le.trans h8))
  obtain ⟨y, hy, -, hy1⟩ := hin γ₃ γ₄ ((h4.trans h5.le).trans h6) h7 h8
  have e1 := hx1 (by rw [← M.signal_virt]; exact hpos τ hτ x hx)
  have e2 := hy1 (by rw [← M.signal_virt]; exact hneg τ hτ y hy)
  have hxy : x < y := (hx.2.trans_le h6).trans hy.1
  have hmon := hK.ic.1.monotoneOn_q (τ := τ) ⟨h1.trans hτ.1.le, hτ.2.le.trans h3⟩
    (M.quant_mem τ x) (M.quant_mem τ y) (M.strictMonoOn_quant τ
      ⟨h4.trans hx.1.le, hxy.le.trans (hy.2.le.trans h8)⟩
      ⟨((h4.trans h5.le).trans h6).trans hy.1.le, hy.2.le.trans h8⟩ hxy).le
  rw [e1, e2] at hmon
  exact absurd hmon (by norm_num)

/-! ### A model that violates Assumption 11.1 -/

/-- `√((1 + τ/2)² - 2 τ x)`. -/
noncomputable def failRoot (τ x : ℝ) : ℝ := √((1 + τ / 2) ^ 2 - 2 * τ * x)

/-- The distribution function of `failModel`, as a function of `x = θ - 1/16`. -/
noncomputable def failCdf (τ x : ℝ) : ℝ := 2 * x / (1 + τ / 2 + failRoot τ x)

theorem failRoot_arg {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ^ 2 ≤ (1 + τ / 2) ^ 2 - 2 * τ * x := by
  nlinarith [hτ.1, hτ.2, hx.1, hx.2, mul_nonneg hτ.1 (sub_nonneg.2 hx.2)]

theorem failRoot_ge {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ failRoot τ x := Real.le_sqrt_of_sq_le (failRoot_arg hτ hx)

theorem failRoot_sq {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    failRoot τ x ^ 2 = (1 + τ / 2) ^ 2 - 2 * τ * x :=
  Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2).trans (failRoot_arg hτ hx))

theorem failRoot_hasDerivAt_x {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => failRoot τ y) (-τ / failRoot τ x) x := by
  have h0 := failRoot_ge hτ hx
  have h1 : HasDerivAt (fun y : ℝ => (1 + τ / 2) ^ 2 - 2 * τ * y) (-(2 * τ)) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2 * τ)).const_sub ((1 + τ / 2) ^ 2)
  have h2 := h1.sqrt (by linarith [failRoot_arg hτ hx] : (1 + τ / 2) ^ 2 - 2 * τ * x ≠ 0)
  refine h2.congr_deriv ?_
  change -(2 * τ) / (2 * failRoot τ x) = _
  field_simp

theorem failRoot_hasDerivAt_t {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => failRoot s x) ((1 + τ / 2 - 2 * x) / (2 * failRoot τ x)) τ := by
  have h0 := failRoot_ge hτ hx
  have h1 : HasDerivAt (fun s : ℝ => (1 + s / 2) ^ 2 - 2 * s * x) (1 + τ / 2 - 2 * x) τ := by
    have a := ((((hasDerivAt_id' τ).div_const 2).const_add 1).pow 2)
    have b := ((hasDerivAt_id' τ).const_mul 2).mul_const x
    refine (a.sub b).congr_deriv ?_
    simp
    ring
  exact h1.sqrt (by linarith [failRoot_arg hτ hx] : (1 + τ / 2) ^ 2 - 2 * τ * x ≠ 0)

theorem failCdf_hasDerivAt_x {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (failCdf τ) (failRoot τ x)⁻¹ x := by
  have h0 := failRoot_ge hτ hx
  have hR : failRoot τ x ≠ 0 := by linarith
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h1 := ((hasDerivAt_id' x).const_mul 2).div
    ((failRoot_hasDerivAt_x hτ hx).const_add (1 + τ / 2)) hD
  refine h1.congr_deriv ?_
  have h2 := failRoot_sq hτ hx
  rw [div_eq_iff (pow_ne_zero 2 hD)]
  field_simp
  linear_combination 4 * h2

/-- `x = γ + (τ/2) γ (1 - γ)` for `γ = failCdf τ x`. -/
theorem failCdf_eq {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    failCdf τ x + τ / 2 * (failCdf τ x * (1 - failCdf τ x)) = x := by
  have h0 := failRoot_ge hτ hx
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h2 := failRoot_sq hτ hx
  have hg : failCdf τ x * (1 + τ / 2 + failRoot τ x) = 2 * x := div_mul_cancel₀ _ hD
  have h3 : 1 + τ / 2 + failRoot τ x = 2 + τ - τ * failCdf τ x := by
    refine mul_left_cancel₀ hD ?_
    linear_combination h2 + τ * hg
  rw [h3] at hg
  linear_combination hg / 2

theorem failCdf_hasDerivAt_t {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun s => failCdf s x)
      (-(failCdf τ x * (1 - failCdf τ x)) / (2 * failRoot τ x)) τ := by
  have h0 := failRoot_ge hτ hx
  have hR : failRoot τ x ≠ 0 := by linarith
  have hD : 1 + τ / 2 + failRoot τ x ≠ 0 := by linarith [hτ.1]
  have h2 : HasDerivAt (fun s => 1 + s / 2 + failRoot s x)
      (1 / 2 + (1 + τ / 2 - 2 * x) / (2 * failRoot τ x)) τ :=
    (((hasDerivAt_id' τ).div_const 2).const_add 1).add (failRoot_hasDerivAt_t hτ hx)
  have h1 := (hasDerivAt_const τ (2 * x)).div h2 hD
  refine h1.congr_deriv ?_
  unfold failCdf
  rw [div_eq_iff (pow_ne_zero 2 hD)]
  generalize hd : 1 + τ / 2 + failRoot τ x = D at hD ⊢
  have h3 : 1 + τ / 2 = D - failRoot τ x := by linarith
  rw [h3]
  field_simp
  ring

theorem failCdf_zero (τ : ℝ) : failCdf τ 0 = 0 := by simp [failCdf]

theorem failCdf_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : failCdf τ 1 = 1 := by
  have h : failRoot τ 1 = 1 - τ / 2 := by
    rw [failRoot, show (1 + τ / 2) ^ 2 - 2 * τ * 1 = (1 - τ / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [hτ.2])
  rw [failCdf, h]
  norm_num

theorem fail_clamp_mem (τ : ℝ) : max 0 (min τ 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The conditional density of `failModel`. -/
noncomputable def failDens (τ θ : ℝ) : ℝ := (Set.Icc (1 / 16 : ℝ) (17 / 16)).indicator
  (fun θ => (failRoot (max 0 (min τ 1)) (θ - 1 / 16))⁻¹) θ

theorem failDens_integral (τ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16)) :
    ∫ x in (1 / 16 : ℝ)..θ, failDens τ x = failCdf (max 0 (min τ 1)) (θ - 1 / 16) := by
  have hs := fail_clamp_mem τ
  set s := max 0 (min τ 1) with hsdef
  have hm : ∀ x ∈ Set.uIcc (1 / 16) θ, x - 1 / 16 ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
    rw [Set.uIcc_of_le hθ.1] at hx
    constructor <;> linarith [hx.1, hx.2, hθ.2]
  have e : ∫ x in (1 / 16 : ℝ)..θ, failDens τ x =
      ∫ x in (1 / 16 : ℝ)..θ, (failRoot s (x - 1 / 16))⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have := hm x hx
    exact Set.indicator_of_mem (show x ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) from
      ⟨by linarith [this.1], by linarith [this.2]⟩) _
  have hd : ∀ x ∈ Set.uIcc (1 / 16) θ, HasDerivAt (fun x => failCdf s (x - 1 / 16))
      (failRoot s (x - 1 / 16))⁻¹ x := fun x hx => by
    have h1 := (failCdf_hasDerivAt_x hs (hm x hx)).comp x ((hasDerivAt_id' x).sub_const (1 / 16))
    exact h1.congr_deriv (mul_one _)
  have hc : ContinuousOn (fun x => (failRoot s (x - 1 / 16))⁻¹) (Set.uIcc (1 / 16) θ) := by
    refine ContinuousOn.inv₀ ?_ fun x hx => by linarith [failRoot_ge hs (hm x hx)]
    unfold failRoot
    exact (Continuous.sqrt (by fun_prop)).continuousOn
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, sub_self,
    failCdf_zero, sub_zero]

/-- The ex ante distribution of `failModel`: density `(1 + 6 τ)/4` on `[0, 1]`. -/
noncomputable def failAnte : MWG.MechanismDesign.TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := (Set.Icc (0 : ℝ) 1).indicator fun τ => (1 + 6 * τ) / 4
  measurable_dens := (by fun_prop : Measurable fun τ : ℝ => (1 + 6 * τ) / 4).indicator
    measurableSet_Icc
  dens_pos := fun x hx => by
    rw [Set.indicator_of_mem hx]
    linarith [hx.1]
  dens_eq_zero := fun x hx => Set.indicator_of_notMem hx _
  integral_dens := by
    have e : ∫ x in (0 : ℝ)..1, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x =
        ∫ x in (0 : ℝ)..1, (1 + 6 * x) / 4 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact Set.indicator_of_mem hx _
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x + 3 * x ^ 2) / 4)
      (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · refine (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).const_mul 3)).div_const
        4).congr_deriv ?_
      simp
      ring

theorem failAnte_cdf {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    failAnte.cdf τ = (τ + 3 * τ ^ 2) / 4 := by
  change ∫ x in (0 : ℝ)..τ, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x = _
  have e : ∫ x in (0 : ℝ)..τ, (Set.Icc (0 : ℝ) 1).indicator (fun τ => (1 + 6 * τ) / 4) x =
      ∫ x in (0 : ℝ)..τ, (1 + 6 * x) / 4 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hτ.1] at hx
    exact Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans hτ.2⟩) _
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x + 3 * x ^ 2) / 4)
    (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · refine (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).const_mul 3)).div_const
      4).congr_deriv ?_
    simp
    ring

/-- **A model that violates Assumption 11.1.** The ex ante type has the density `(1 + 6 τ)/4` on
`[0, 1]`, and `θ = 1/16 + γ + (τ/2) γ (1 - γ)` with `γ` uniform on `[0, 1]`. -/
noncomputable def failModel : SeqModel where
  ante := failAnte
  lo := 1 / 16
  hi := 17 / 16
  lo_nonneg := by norm_num
  lo_lt_hi := by norm_num
  dens := failDens
  measurable_dens := by
    have hS : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc (1 / 16 : ℝ) (17 / 16)} :=
      measurable_snd measurableSet_Icc
    have hm : Measurable fun z : ℝ × ℝ => (failRoot (max 0 (min z.1 1)) (z.2 - 1 / 16))⁻¹ := by
      unfold failRoot
      fun_prop
    exact hm.indicator hS
  dens_pos := fun τ θ hθ => by
    rw [failDens, Set.indicator_of_mem hθ]
    refine inv_pos.2 (lt_of_lt_of_le (by norm_num) (failRoot_ge (fail_clamp_mem τ) ?_))
    constructor <;> linarith [hθ.1, hθ.2]
  dens_eq_zero := fun _ _ hθ => Set.indicator_of_notMem hθ _
  integral_dens := fun τ => by
    rw [failDens_integral τ ⟨by norm_num, le_rfl⟩, show (17 / 16 - 1 / 16 : ℝ) = 1 by norm_num,
      failCdf_one (fail_clamp_mem τ)]

theorem failModel_x {θ : ℝ} (hθ : θ ∈ failModel.postSet) : θ - 1 / 16 ∈ Set.Icc (0 : ℝ) 1 := by
  have h : θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) := hθ
  constructor <;> linarith [h.1, h.2]

theorem fail_clamp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : max 0 (min τ 1) = τ := by
  rw [min_eq_left hτ.2, max_eq_right hτ.1]

theorem failModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.F τ θ = failCdf τ (θ - 1 / 16) := by
  have := failDens_integral τ hθ
  rwa [fail_clamp hτ] at this

theorem failModel_dens {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.dens τ θ = (failRoot τ (θ - 1 / 16))⁻¹ := by
  change failDens τ θ = _
  rw [failDens, Set.indicator_of_mem (show θ ∈ Set.Icc (1 / 16 : ℝ) (17 / 16) from hθ),
    fail_clamp hτ]

theorem failModel_hasDerivWithinAt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ failModel.postSet) : HasDerivWithinAt (fun s => failModel.F s θ)
      (-(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16)))
      (Set.Icc 0 1) τ := by
  rw [failModel_F hτ hθ]
  exact (failCdf_hasDerivAt_t hτ (failModel_x hθ)).hasDerivWithinAt.congr
    (fun s hs => failModel_F hs hθ) (failModel_F hτ hθ)

theorem failModel_dF {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ failModel.postSet) :
    failModel.dF τ θ =
      -(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16)) :=
  (failModel_hasDerivWithinAt hτ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)

/-- `failModel` satisfies all assumptions of p. 205. -/
theorem failModel_isPrinted : failModel.IsPrinted 6 := by
  have hR : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      1 / 2 ≤ failRoot τ (θ - 1 / 16) := fun τ hτ θ hθ => failRoot_ge hτ (failModel_x hθ)
  have hrc : ∀ x, Continuous fun s => failRoot s x := fun x => by
    unfold failRoot
    fun_prop
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      HasDerivWithinAt (fun s => failModel.dens s θ)
        (-((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
          failRoot τ (θ - 1 / 16) ^ 2) (Set.Icc 0 1) τ := fun τ hτ θ hθ => by
    have h1 := (failRoot_hasDerivAt_t hτ (failModel_x hθ)).inv
      (by linarith [hR τ hτ θ hθ] : failRoot τ (θ - 1 / 16) ≠ 0)
    exact h1.hasDerivWithinAt.congr (fun s hs => failModel_dens hs hθ) (failModel_dens hτ hθ)
  have he : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ failModel.postSet,
      derivWithin (fun s => failModel.dens s θ) failModel.anteSet τ =
        -((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
          failRoot τ (θ - 1 / 16) ^ 2 := fun τ hτ θ hθ =>
    (hd τ hτ θ hθ).derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hF : ∀ τ, ∀ θ ∈ failModel.postSet, failModel.F τ θ ∈ Set.Icc (0 : ℝ) 1 :=
    fun τ θ hθ => failModel.F_mem τ hθ
  refine ⟨⟨fun θ hθ τ hτ => (failModel_hasDerivWithinAt hτ hθ).differentiableWithinAt,
    fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => ?_⟩, fun τ hτ θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ τ hτ => (hd τ hτ θ hθ).differentiableWithinAt, fun θ hθ => ?_,
    fun τ hτ θ hθ => ?_⟩
  · have h1 := hR τ hτ θ hθ
    have h2 := hF τ θ hθ
    rw [failModel_dF hτ hθ, abs_div, abs_neg, abs_of_nonneg
      (mul_nonneg h2.1 (sub_nonneg.2 h2.2)), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [h2.1, h2.2]
  · have hθ' := Set.Ioo_subset_Icc_self hθ
    have h1 := hR τ hτ θ hθ'
    have h2 := hF τ θ hθ'
    rw [failModel_dF hτ hθ']
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg h2.1 (sub_nonneg.2 h2.2))) (by linarith)
  · have hθ' := Set.Ioo_subset_Icc_self hθ
    have h1 := hR τ hτ θ hθ'
    have h2 := failModel.strictMonoOn_F τ failModel.lo_mem hθ' hθ.1
    have h3 := failModel.strictMonoOn_F τ hθ' failModel.hi_mem hθ.2
    rw [failModel.F_lo] at h2
    rw [failModel.F_hi] at h3
    rw [failModel_dF hτ hθ']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h2 (sub_pos.2 h3))) (by linarith)
  · have hc : ContinuousOn (fun τ => failModel.F τ θ) (Set.Icc 0 1) := fun τ hτ =>
      (failModel_hasDerivWithinAt hτ hθ).continuousWithinAt
    refine ContinuousOn.congr (f := fun τ =>
      -(failModel.F τ θ * (1 - failModel.F τ θ)) / (2 * failRoot τ (θ - 1 / 16))) ?_
      fun τ hτ => failModel_dF hτ hθ
    refine ContinuousOn.div ((hc.mul (continuousOn_const.sub hc)).neg)
      (continuousOn_const.mul (hrc _).continuousOn) fun τ hτ => ?_
    linarith [hR τ hτ θ hθ]
  · refine ContinuousOn.congr (f := fun τ =>
      -((1 + τ / 2 - 2 * (θ - 1 / 16)) / (2 * failRoot τ (θ - 1 / 16))) /
        failRoot τ (θ - 1 / 16) ^ 2) ?_ fun τ hτ => he τ hτ θ hθ
    refine ContinuousOn.div (ContinuousOn.div (by fun_prop)
      (continuousOn_const.mul (hrc _).continuousOn) fun τ hτ => ?_).neg
      ((hrc _).pow 2).continuousOn fun τ hτ => ?_
    · have h1 := hR τ hτ θ hθ
      exact (by linarith : (2 : ℝ) * failRoot τ (θ - 1 / 16) ≠ 0)
    · exact pow_ne_zero 2 (by linarith [hR τ hτ θ hθ])
  · have h1 := hR τ hτ θ hθ
    have h2 := failModel_x hθ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := hτ
    rw [he τ hτ θ hθ, abs_div, abs_neg, abs_div]
    set r := failRoot τ (θ - 1 / 16) with hr
    have h3 : |1 + τ / 2 - 2 * (θ - 1 / 16)| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, hτ'.1, hτ'.2]
    rw [abs_of_pos (by linarith : 0 < 2 * r), abs_of_nonneg (sq_nonneg r), div_div,
      div_le_iff₀ (by positivity)]
    have h4 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have h5 : (1 / 4 : ℝ) ≤ 2 * r * r ^ 2 := by nlinarith
    linarith

/-- `ψ̃(τ, γ) = 1/16 + γ + (τ - H(τ))/2 · γ (1 - γ)` in `failModel`, where
`H = (1 - G)/g = (1 - τ)(4 + 3 τ)/(1 + 6 τ)`. -/
theorem failModel_virt {τ γ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    failModel.signal.virt τ γ = 1 / 16 + γ +
      (τ - (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ)) / 2 * (γ * (1 - γ)) := by
  have hm := failModel.quant_mem τ γ
  have hx := failModel_x hm
  have hF := failModel.F_quant τ hγ
  have h1 := failRoot_ge hτ hx
  have h2 := failCdf_eq hτ hx
  rw [← failModel_F hτ hm, hF] at h2
  have hg : failModel.ante.dens τ = (1 + 6 * τ) / 4 :=
    Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) (f := fun τ => (1 + 6 * τ) / 4) hτ
  have hG : failModel.ante.cdf τ = (τ + 3 * τ ^ 2) / 4 := failAnte_cdf hτ
  have hne : failRoot τ (failModel.quant τ γ - 1 / 16) ≠ 0 := by linarith
  have h6 : 1 + 6 * τ ≠ 0 := by linarith [hτ.1]
  rw [failModel.signal_virt, SeqModel.virt, failModel_dF hτ hm, failModel_dens hτ hm, hF, hg, hG]
  have h7 : failModel.quant τ γ = 1 / 16 + γ + τ / 2 * (γ * (1 - γ)) := by linarith
  have h8 : -(γ * (1 - γ)) / (2 * failRoot τ (failModel.quant τ γ - 1 / 16)) /
      (failRoot τ (failModel.quant τ γ - 1 / 16))⁻¹ = -(γ * (1 - γ)) / 2 := by
    generalize failRoot τ (failModel.quant τ γ - 1 / 16) = r at hne ⊢
    field_simp
  rw [h8, h7]
  field_simp
  ring

/-- **Proposition 11.10 can fail if Assumption 11.1 is violated** (Börgers, p. 223). The model
`failModel` satisfies all assumptions of p. 205. With observable `γ` the seller can earn
`E[max(ψ, 0)]`, by a rule that is not increasing in `γ`. Every mechanism that is feasible with a
private signal earns strictly less. Hence no optimal mechanism with a private signal is optimal with
a public one, and Assumption 11.1 is violated. -/
theorem claim_11_2_extension_fails : failModel.IsPrinted 6 ∧ ¬failModel.IsRegular ∧
    ∃ L : SeqMechanism, failModel.signal.IsProfitMaxObs L 0 ∧
      (∀ K : SeqMechanism, K.IsFeasible failModel →
        K.profit failModel 0 < failModel.signal.profit L 0) ∧
      ∀ K : SeqMechanism, K.IsProfitMax failModel 0 →
        ¬failModel.signal.IsProfitMaxObs (K.toSignal failModel) 0 := by
  have hP := failModel_isPrinted
  have hl := hP.isLipDens
  have hmono : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun τ => failModel.signal.virt τ γ) failModel.anteSet := by
    intro γ hγ τ hτ τ' hτ' h
    have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := hτ
    have hτ0' : τ' ∈ Set.Icc (0 : ℝ) 1 := hτ'
    beta_reduce
    rw [failModel_virt hτ0 hγ, failModel_virt hτ0' hγ]
    have h1 : (1 - τ') * (4 + 3 * τ') / (1 + 6 * τ') ≤ (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) := by
      rw [div_le_div_iff₀ (by linarith [hτ0'.1]) (by linarith [hτ0.1])]
      have h2 : 0 ≤ (τ' - τ) * (25 + 3 * (τ + τ') + 18 * (τ * τ')) :=
        mul_nonneg (sub_nonneg.2 h) (by
          have := mul_nonneg hτ0.1 hτ0'.1
          linarith [hτ0.1, hτ0'.1])
      linarith
    have h3 : 0 ≤ γ * (1 - γ) := mul_nonneg hγ.1 (sub_nonneg.2 hγ.2)
    have := mul_le_mul_of_nonneg_right (by linarith : (τ - (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ)) / 2
      ≤ (τ' - (1 - τ') * (4 + 3 * τ') / (1 + 6 * τ')) / 2) h3
    linarith
  obtain ⟨h1, h2⟩ := claim_11_2_public_optimum hP.smooth hl (c := 0) hmono
  have hloss : ∀ K : SeqMechanism, K.IsFeasible failModel →
      K.profit failModel 0 < failModel.maxProfit 0 := fun K hK => by
    refine claim_11_2_private_loss (τ₁ := 0) (τ₂ := 1 / 100) (γ₁ := 0) (γ₂ := 1 / 16)
      (γ₃ := 1 / 4) (γ₄ := 3 / 10) hP.smooth le_rfl (by norm_num)
      (show (1 / 100 : ℝ) ≤ 1 by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun τ hτ γ hγ => ?_) (fun τ hτ γ hγ => ?_) hK
    · have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, by linarith [hτ.2]⟩
      rw [failModel_virt hτ0 ⟨hγ.1.le, by linarith [hγ.2]⟩]
      have h3 : (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) ≤ 4 := by
        rw [div_le_iff₀ (by linarith [hτ.1])]
        nlinarith [hτ.1]
      nlinarith [hτ.1, hγ.1, hγ.2, mul_nonneg hγ.1.le (show 0 ≤ 1 - γ by linarith [hγ.2])]
    · have hτ0 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, by linarith [hτ.2]⟩
      rw [failModel_virt hτ0 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩]
      have h3 : 374 / 100 ≤ (1 - τ) * (4 + 3 * τ) / (1 + 6 * τ) - τ := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [hτ.1])]
        nlinarith [hτ.1, hτ.2]
      have h4 : 0 < γ * (1 - γ) := mul_pos (by linarith [hγ.1]) (by linarith [hγ.2])
      nlinarith [hγ.1, hγ.2, mul_nonneg (sub_nonneg.2 hγ.1.le) (sub_nonneg.2 hγ.2.le)]
  refine ⟨hP, fun hr => ?_, _, h1, fun K hK => by rw [h2]; exact hloss K hK, fun K hK hK' => ?_⟩
  · have h3 := (claim_11_2_equation_11_9 hP.smooth hr 0).1
    have h4 := ((claim_11_2_same_payoffs hP.smooth hl hr h3).1 _ h1).symm
    rw [h2] at h4
    exact (hloss _ h3.1).ne h4
  · have h3 := hK'.2 _ h1.1
    rw [h2, (claim_11_2_a_fortiori hK.1).2.2] at h3
    exact absurd h3 (not_le.2 (hloss K hK.1))

end Borgers.DynamicDesign
