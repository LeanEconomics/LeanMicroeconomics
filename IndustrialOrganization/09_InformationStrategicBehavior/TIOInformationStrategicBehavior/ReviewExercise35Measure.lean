/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercise35Support

/-!
# Review Exercise 35(ii): first-period strategies that are arbitrary probability measures

Tirole, Review Exercise 35(ii), p. 470. The symmetric dynamic game with first-period strategies
given by arbitrary probability measures on prices (`RE35MeasProfile`, `IsRE35MeasPBE`):
type `t` draws its price from `σ t`, and the belief `μ` after a price is a version of the
conditional probability of low cost (Bayes' rule as a density,
`σ L = (σ L + σ H).withDensity μ`). Optimality is required for almost every price of each
type.

* **Reduction.** Posterior means average to the prior also here (`re35Meas_expCost_sum`), so the
  continuation is `re35G` against the prior mean plus a constant (`re35MeasCont_eq`,
  `re35MeasPay_eq`), and an equilibrium is an a.e. solution of the reduced problem `re35R`
  (`isRE35MeasPBE_iff`).
* **Finite support.** Every such equilibrium is concentrated on at most five prices
  (`review_exercise_35_ii_measure_finite`): at most one price at which the low type is
  revealed, at most two at which the high type is, and at most two that are optimal for both
  types (`re35_three_shared`); prices optimal for one type only but with an interior posterior
  are null by Bayes' rule (`re35Meas_null_low`, `re35Meas_null_high`).
* **Reduction to finite support.** Its atoms then form a finitely supported equilibrium
  `IsRE35MixPBE` with the same mean price and the same payoffs
  (`review_exercise_35_ii_measure_to_finite`), and conversely every finitely supported
  equilibrium, as a sum of Dirac masses, is one (`review_exercise_35_ii_finite_to_measure`). So
  allowing infinite support adds no equilibria.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition MeasureTheory

variable {a b d cL cH δ : ℝ}

/-- A first-period profile with general probability measures: `σ t` is type `t`'s distribution
of first-period prices (`true` = low cost), with a finite mean; `μ` is a measurable belief with
values in `[0, 1]` that satisfies Bayes' rule in density form,
`σ L = (σ L + σ H).withDensity μ` (the prior is `1/2`). -/
def RE35MeasProfile (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ t, IsProbabilityMeasure (σ t)) ∧ (∀ t, Integrable (fun p : ℝ => p) (σ t)) ∧
    Measurable μ ∧ (∀ p, 0 ≤ μ p ∧ μ p ≤ 1) ∧
    σ true = (σ true + σ false).withDensity (fun p => ENNReal.ofReal (μ p))

/-- The rival's expected first-period price. -/
noncomputable def re35MeasMean (σ : Bool → Measure ℝ) : ℝ :=
  (∫ p, p ∂σ true + ∫ p, p ∂σ false) / 2

/-- The expected second-period payoff of a firm with cost `c` believed to have mean cost `ci`,
averaged over the rival's type and first-period price. -/
noncomputable def re35MeasCont (a b d cL cH : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ)
    (c ci : ℝ) : ℝ :=
  (∫ p, re35G a b d c ci (saiExpCost (μ p) cL cH) ∂σ true +
    ∫ p, re35G a b d c ci (saiExpCost (μ p) cL cH) ∂σ false) / 2

/-- The variance of the rival's posterior mean cost. -/
noncomputable def re35MeasVar (cL cH : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : ℝ :=
  (∫ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 ∂σ true +
    ∫ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 ∂σ false) / 2

/-- The two-period payoff of type `t` charging `q` when the rival then believes it has low cost
with probability `ν`. -/
noncomputable def re35MeasPay (a b d cL cH δ : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) (t : Bool)
    (q ν : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q (re35MeasMean σ) +
    δ * re35MeasCont a b d cL cH σ μ (saiCost cL cH t) (saiExpCost ν cL cH)

/-- **Review Exercise 35(ii)** (Tirole, p. 470) with first-period strategies that are arbitrary
probability measures: a symmetric perfect Bayesian equilibrium. The profile is consistent
(`RE35MeasProfile`), the continuation equilibrium is played after every pair of prices, and for
each type almost every price it charges is optimal against every deviation `q` (evaluated at
the belief `μ q`). -/
def IsRE35MeasPBE (a b d cL cH δ : ℝ) (σ : Bool → Measure ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MeasProfile σ μ ∧ ∀ t, ∀ᵐ p ∂σ t, ∀ q,
    re35MeasPay a b d cL cH δ σ μ t q (μ q) ≤ re35MeasPay a b d cL cH δ σ μ t p (μ p)

/-! ### Reduction -/

/-- Every continuous function of the belief is integrable. -/
theorem re35Meas_integrable {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    (t : Bool) {F : ℝ → ℝ} (hF : Continuous F) : Integrable (fun p => F (μ p)) (σ t) := by
  have := h.1 t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  exact Integrable.of_bound (hF.measurable.comp h.2.2.1).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC _ ⟨(h.2.2.2.1 p).1, (h.2.2.2.1 p).2⟩)

/-- Integrals of quadratic functions of the belief. -/
theorem re35Meas_integral_poly {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    (t : Bool) (A B C : ℝ) :
    ∫ p, (A + B * μ p + C * μ p ^ 2) ∂σ t =
      A + B * ∫ p, μ p ∂σ t + C * ∫ p, μ p ^ 2 ∂σ t := by
  have := h.1 t
  have i1 := re35Meas_integrable h t (F := fun x => x) continuous_id
  have i2 := re35Meas_integrable h t (F := fun x => x ^ 2) (continuous_pow 2)
  have j0 : Integrable (fun _ : ℝ => A) (σ t) := integrable_const A
  have j1 : Integrable (fun p => B * μ p) (σ t) := i1.const_mul B
  have j2 : Integrable (fun p => C * μ p ^ 2) (σ t) := i2.const_mul C
  have j01 : Integrable (fun p => A + B * μ p) (σ t) := j0.add j1
  rw [integral_add j01 j2, integral_add j0 j1, integral_const, integral_const_mul,
    integral_const_mul]
  simp

/-- Bayes' rule integrates to one: the expected posterior probability of low cost, summed over
the two types, is `1`. -/
theorem re35Meas_mu_sum {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) :
    ∫ p, μ p ∂σ true + ∫ p, μ p ∂σ false = 1 := by
  have := h.1 true
  have := h.1 false
  have i1 := re35Meas_integrable h true (F := fun x => x) continuous_id
  have i2 := re35Meas_integrable h false (F := fun x => x) continuous_id
  rw [← integral_add_measure i1 i2, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p => (h.2.2.2.1 p).1) h.2.2.1.aestronglyMeasurable]
  have hB := congrArg (fun ν : Measure ℝ => ν Set.univ) h.2.2.2.2
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at hB
  rw [← hB]
  simp

/-- Posterior means average to the prior mean. -/
theorem re35Meas_expCost_sum {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) :
    ∫ p, saiExpCost (μ p) cL cH ∂σ true + ∫ p, saiExpCost (μ p) cL cH ∂σ false = cL + cH := by
  have e : ∀ p, saiExpCost (μ p) cL cH = cH + (cL - cH) * μ p + 0 * μ p ^ 2 := by
    intro p; unfold saiExpCost; ring
  simp only [e, re35Meas_integral_poly h]
  have := re35Meas_mu_sum h
  linear_combination (cL - cH) * this

/-- The continuation payoff is the payoff against a rival believed to have the prior mean cost
plus a term proportional to the variance of the rival's posterior mean. -/
theorem re35MeasCont_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) (c ci : ℝ) :
    re35MeasCont a b d cL cH σ μ c ci = re35G a b d c ci ((cL + cH) / 2) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MeasVar cL cH σ μ := by
  set G₀ := re35G a b d c ci ((cL + cH) / 2)
  set k₁ := 2 * (a + d * re35P2 a b d ((cL + cH) / 2) ci - b * c) *
    (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) / (4 * b)
  set k₂ := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b)
  set β := cL - cH
  set γ := cH - (cL + cH) / 2
  have eG : ∀ p, re35G a b d c ci (saiExpCost (μ p) cL cH) =
      (G₀ + k₁ * γ + k₂ * γ ^ 2) + (k₁ * β + 2 * k₂ * β * γ) * μ p + (k₂ * β ^ 2) * μ p ^ 2 := by
    intro p
    rw [re35G_expand hb hd c ci _ ((cL + cH) / 2)]
    unfold saiExpCost
    simp only [G₀, k₁, k₂, β, γ]
    ring
  have eV : ∀ p, (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 =
      γ ^ 2 + (2 * β * γ) * μ p + β ^ 2 * μ p ^ 2 := by
    intro p
    unfold saiExpCost
    simp only [β, γ]
    ring
  unfold re35MeasCont re35MeasVar
  simp only [eG, eV, re35Meas_integral_poly h]
  have hs := re35Meas_mu_sum h
  have hγ : γ + β / 2 = 0 := by simp only [β, γ]; ring
  linear_combination (k₁ * β / 2) * hs + k₁ * hγ

/-- **Reduction.** The two-period payoff is the reduced payoff `re35R` at the rival's mean price
plus a constant. -/
theorem re35MeasPay_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ) (t : Bool) (q ν : ℝ) :
    re35MeasPay a b d cL cH δ σ μ t q ν =
      re35R a b d cL cH δ (re35MeasMean σ) t q (saiExpCost ν cL cH) +
        δ * ((2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MeasVar cL cH σ μ) := by
  unfold re35MeasPay re35R
  rw [re35MeasCont_eq hb hd h]
  ring

/-- **Review Exercise 35(ii)**, reduction for measure strategies: a profile is an equilibrium
iff it is consistent and, for each type, almost every price it charges solves the reduced
problem `re35R` at the rival's mean price. -/
theorem isRE35MeasPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (σ : Bool → Measure ℝ)
    (μ : ℝ → ℝ) :
    IsRE35MeasPBE a b d cL cH δ σ μ ↔ RE35MeasProfile σ μ ∧ ∀ t, ∀ᵐ p ∂σ t, ∀ q,
      re35R a b d cL cH δ (re35MeasMean σ) t q (saiExpCost (μ q) cL cH) ≤
        re35R a b d cL cH δ (re35MeasMean σ) t p (saiExpCost (μ p) cL cH) := by
  constructor
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t => (hIC t).mono fun p hp q => ?_⟩
    have := hp q
    rw [re35MeasPay_eq hb hd h, re35MeasPay_eq hb hd h] at this
    linarith
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t => (hIC t).mono fun p hp q => ?_⟩
    rw [re35MeasPay_eq hb hd h, re35MeasPay_eq hb hd h]
    linarith [hp q]

/-! ### Finite support -/

/-- Bayes' rule, high side: a set that is null for the low type carries no mass of the high type
where the posterior of low cost is positive. -/
theorem re35Meas_null_high {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    {N : Set ℝ} (hN : σ true N = 0) : σ false (N ∩ {p | 0 < μ p}) = 0 := by
  set N' := toMeasurable (σ true) N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : σ true N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hB := congrArg (fun ν : Measure ℝ => ν N') h.2.2.2.2
  simp only [withDensity_apply _ hN'm] at hB
  rw [hN'0, eq_comm] at hB
  have hμm : Measurable fun p => ENNReal.ofReal (μ p) := ENNReal.measurable_ofReal.comp h.2.2.1
  have hB' := (setLIntegral_eq_zero_iff hN'm hμm).1 hB
  have hz : ∀ᵐ x ∂σ false, x ∈ N' → ENNReal.ofReal (μ x) = 0 :=
    hB'.filter_mono (ae_mono (Measure.le_add_left le_rfl))
  rw [ae_iff] at hz
  refine measure_mono_null (fun x hx => ?_) hz
  simp only [Set.mem_ofPred_eq, not_imp, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨subset_toMeasurable _ _ hx.1, hx.2⟩

/-- Bayes' rule, low side: a set that is null for the high type carries no mass of the low type
where the posterior of low cost is below one. -/
theorem re35Meas_null_low {σ : Bool → Measure ℝ} {μ : ℝ → ℝ} (h : RE35MeasProfile σ μ)
    {N : Set ℝ} (hN : σ false N = 0) : σ true (N ∩ {p | μ p < 1}) = 0 := by
  have := h.1 true
  set N' := toMeasurable (σ false) N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : σ false N' = 0 := by rw [measure_toMeasurable]; exact hN
  set ν := σ true + σ false
  have hμm : Measurable fun p => ENNReal.ofReal (μ p) := ENNReal.measurable_ofReal.comp h.2.2.1
  have hB : σ true N' = ∫⁻ p in N', ENNReal.ofReal (μ p) ∂ν := by
    have := congrArg (fun ν : Measure ℝ => ν N') h.2.2.2.2
    simpa only [withDensity_apply _ hN'm] using this
  have e2 : ν N' = ∫⁻ p in N', ENNReal.ofReal (μ p) ∂ν +
      ∫⁻ p in N', ENNReal.ofReal (1 - μ p) ∂ν := by
    rw [← lintegral_add_left hμm, ← setLIntegral_one]
    congr 1
    funext p
    rw [← ENNReal.ofReal_add (h.2.2.2.1 p).1 (by linarith [(h.2.2.2.1 p).2])]
    simp
  have e3 : σ false N' = ∫⁻ p in N', ENNReal.ofReal (1 - μ p) ∂ν := by
    have e4 : ν N' = σ true N' + σ false N' := Measure.add_apply _ _ _
    rw [e4, hB] at e2
    exact (ENNReal.add_right_inj (by rw [← hB]; exact measure_ne_top _ _)).1 e2
  rw [hN'0, eq_comm] at e3
  have hm1 : Measurable fun p => ENNReal.ofReal (1 - μ p) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub h.2.2.1)
  have e3' := (setLIntegral_eq_zero_iff hN'm hm1).1 e3
  have hz : ∀ᵐ x ∂σ true, x ∈ N' → ENNReal.ofReal (1 - μ x) = 0 :=
    e3'.filter_mono (ae_mono (Measure.le_add_right le_rfl))
  rw [ae_iff] at hz
  refine measure_mono_null (fun x hx => ?_) hz
  simp only [Set.mem_ofPred_eq, not_imp, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨subset_toMeasurable _ _ hx.1, by linarith [hx.2.out]⟩

/-- **Review Exercise 35(ii)**, infinite support adds nothing: every equilibrium with first-period
strategies that are arbitrary probability measures is concentrated on a finite set of at most
five prices (for both types). -/
theorem review_exercise_35_ii_measure_finite (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MeasPBE a b d cL cH δ σ μ) :
    ∃ F : Finset ℝ, F.card ≤ 5 ∧ σ true (↑F)ᶜ = 0 ∧ σ false (↑F)ᶜ = 0 := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MeasPBE_iff hb hd σ μ).1 hE
  set m := re35MeasMean σ
  set A : Bool → Set ℝ := fun t => {p | ∀ q,
    re35R a b d cL cH δ m t q (saiExpCost (μ q) cL cH) ≤
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH)} with hAdef
  have hA : ∀ t, σ t (A t)ᶜ = 0 := fun t => ae_iff.1 (hIC t)
  have hmem : ∀ q, cL ≤ saiExpCost (μ q) cL cH :=
    fun q => (re35ExpCost_mem hc.le (h.2.2.2.1 q).1 (h.2.2.2.1 q).2).1
  have hval : ∀ t p p', p ∈ A t → p' ∈ A t →
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH) =
        re35R a b d cL cH δ m t p' (saiExpCost (μ p') cL cH) :=
    fun t p p' hp hp' => le_antisymm (hp' p) (hp p')
  have hBR : ∀ p ∈ A true, re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p (saiExpCost (μ p) cL cH) := fun p hp =>
    (re35R_mono hb hd hc.le hδ hm m true _ le_rfl (hmem _)).trans (hp _)
  -- revealed low type
  obtain ⟨FL, hFL, hFLs⟩ := re35_set_le_one (T := {p | p ∈ A true ∧ μ p = 1})
    (x₀ := saiBR a b d cL m) (fun p hp => by
      have hh := hBR p hp.1
      rw [hp.2, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb] at hh
      simp only [saiCost, ↓reduceIte, sub_self] at hh
      have : (p - saiBR a b d cL m) ^ 2 = 0 := by
        nlinarith [sq_nonneg (p - saiBR a b d cL m)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith)
  -- revealed high type
  have hHeq : ∀ x y, x ∈ {p | p ∈ A false ∧ μ p = 0} → y ∈ {p | p ∈ A false ∧ μ p = 0} →
      (y - saiBR a b d cH m) ^ 2 = (x - saiBR a b d cH m) ^ 2 := by
    intro x y hx hy
    have e := hval false y x hy.1 hx.1
    rw [hx.2, hy.2, re35ExpCost_zero, re35R_sq' hb, re35R_sq' hb] at e
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at e
    have : b * (y - saiBR a b d cH m) ^ 2 = b * (x - saiBR a b d cH m) ^ 2 := by linarith
    exact mul_left_cancel₀ hb.ne' this
  obtain ⟨FH, hFH, hFHs⟩ := re35_set_le_two (T := {p | p ∈ A false ∧ μ p = 0})
    (fun x hx y hy z hz hxy hxz hyz =>
      re35_three_equidist hxy hxz hyz (hHeq x y hx hy) (hHeq x z hx hz))
  -- shared
  obtain ⟨FS, hFS, hFSs⟩ := re35_set_le_two (T := A true ∩ A false)
    (fun x hx y hy z hz hxy hxz hyz =>
      re35_three_shared hb hc hm m hxy hxz hyz (hval true y x hy.1 hx.1)
        (hval true z x hz.1 hx.1) (hval false y x hy.2 hx.2) (hval false z x hz.2 hx.2)
        (hBR x hx.1))
  refine ⟨FL ∪ FH ∪ FS, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le (FL ∪ FH) FS
    have h2 := Finset.card_union_le FL FH
    omega
  · have hsub : (↑(FL ∪ FH ∪ FS) : Set ℝ)ᶜ ⊆ (A true)ᶜ ∪ ((A false)ᶜ ∩ {p | μ p < 1}) := by
      intro p hp
      simp only [Finset.coe_union, Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe] at hp
      by_cases hpA : p ∈ A true
      · refine Or.inr ⟨fun hpH => hp.2 (hFSs ⟨hpA, hpH⟩), ?_⟩
        exact lt_of_le_of_ne (h.2.2.2.1 p).2 (fun h1 => hp.1.1 (hFLs ⟨hpA, h1⟩))
      · exact Or.inl hpA
    exact measure_mono_null hsub (measure_union_null (hA true) (re35Meas_null_low h (hA false)))
  · have hsub : (↑(FL ∪ FH ∪ FS) : Set ℝ)ᶜ ⊆ (A false)ᶜ ∪ ((A true)ᶜ ∩ {p | 0 < μ p}) := by
      intro p hp
      simp only [Finset.coe_union, Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe] at hp
      by_cases hpA : p ∈ A false
      · refine Or.inr ⟨fun hpL => hp.2 (hFSs ⟨hpL, hpA⟩), ?_⟩
        exact lt_of_le_of_ne (h.2.2.2.1 p).1 (fun h1 => hp.1.2 (hFHs ⟨hpA, h1.symm⟩))
      · exact Or.inl hpA
    exact measure_mono_null hsub
      (measure_union_null (hA false) (re35Meas_null_high h (hA true)))

/-! ### Reduction to finite support -/

/-- The integral against a measure concentrated on a finite set is the sum over its atoms. -/
theorem re35Meas_integral_finset {ν : Measure ℝ} {F : Finset ℝ} (hF : ν (↑F)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Integrable f ν) : ∫ p, f p ∂ν = ∑ p ∈ F, ν.real {p} * f p := by
  have hr : ν.restrict ↑F = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hF)
  calc ∫ p, f p ∂ν = ∫ p in ↑F, f p ∂ν := by rw [hr]
    _ = ∑ p ∈ F, ν.real {p} • f p := setIntegral_finset F hf.integrableOn
    _ = ∑ p ∈ F, ν.real {p} * f p := by simp only [smul_eq_mul]

/-- The second-period payoff is a continuous function of the belief. -/
theorem re35G_continuous_belief (c ci : ℝ) :
    Continuous fun x => re35G a b d c ci (saiExpCost x cL cH) := by
  unfold re35G saiProfit saiBR re35P2 saiExpCost
  fun_prop

/-- **Review Exercise 35(ii)**, infinite support reduces to finite support: every equilibrium with
measure strategies is concentrated on at most five prices, and its atoms (with the same beliefs)
form a finitely supported equilibrium `IsRE35MixPBE` with the same mean price and the same
two-period payoffs at every price and belief. -/
theorem review_exercise_35_ii_measure_to_finite (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {σ : Bool → Measure ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MeasPBE a b d cL cH δ σ μ) :
    ∃ F : Finset ℝ, F.card ≤ 5 ∧ (∀ t, σ t (↑F)ᶜ = 0) ∧
      IsRE35MixPBE a b d cL cH δ F (fun t p => (σ t).real {p}) μ ∧
      re35MixMean F (fun t p => (σ t).real {p}) = re35MeasMean σ ∧
      ∀ t q ν, re35MixPay a b d cL cH δ F (fun t p => (σ t).real {p}) μ t q ν =
        re35MeasPay a b d cL cH δ σ μ t q ν := by
  obtain ⟨F, hcard, hT, hF⟩ := review_exercise_35_ii_measure_finite hb hd1 hd2 hc hδ hm hE
  have h := hE.1
  have hFt : ∀ t, σ t (↑F)ᶜ = 0 := by
    intro t
    cases t
    · exact hF
    · exact hT
  have hmean : re35MixMean F (fun t p => (σ t).real {p}) = re35MeasMean σ := by
    unfold re35MixMean re35MeasMean
    rw [re35Meas_integral_finset (hFt true) (h.2.1 true),
      re35Meas_integral_finset (hFt false) (h.2.1 false)]
  have hcont : ∀ c ci, re35MixCont a b d cL cH F (fun t p => (σ t).real {p}) μ c ci =
      re35MeasCont a b d cL cH σ μ c ci := by
    intro c ci
    unfold re35MixCont re35MeasCont
    rw [re35Meas_integral_finset (hFt true)
        (re35Meas_integrable h true (re35G_continuous_belief c ci)),
      re35Meas_integral_finset (hFt false)
        (re35Meas_integrable h false (re35G_continuous_belief c ci))]
  have hpay : ∀ t q ν, re35MixPay a b d cL cH δ F (fun t p => (σ t).real {p}) μ t q ν =
      re35MeasPay a b d cL cH δ σ μ t q ν := by
    intro t q ν
    unfold re35MixPay re35MeasPay
    rw [hmean, hcont]
  refine ⟨F, hcard, hFt, ⟨⟨fun t p => measureReal_nonneg, fun t => ?_, h.2.2.2.1,
    fun p _ => ?_⟩, fun t p _ hσ q => ?_⟩, hmean, hpay⟩
  · have := h.1 t
    have e := re35Meas_integral_finset (hFt t) (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at e
    exact e.symm
  · have hB := congrArg (fun ν : Measure ℝ => ν {p}) h.2.2.2.2
    simp only [withDensity_apply _ (measurableSet_singleton p), lintegral_singleton,
      Measure.add_apply] at hB
    have := h.1 true
    have := h.1 false
    have hr : (σ true {p}).toReal =
        μ p * ((σ true {p}).toReal + (σ false {p}).toReal) := by
      conv_lhs => rw [hB]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.2.2.2.1 p).1,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [measureReal_def]
    exact hr.symm
  · have hP : ∀ q, re35MeasPay a b d cL cH δ σ μ t q (μ q) ≤
        re35MeasPay a b d cL cH δ σ μ t p (μ p) := by
      by_contra hneg
      have h0 := ae_iff.1 (hE.2 t)
      have : σ t {p} = 0 := measure_mono_null (fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact hneg) h0
      have : (σ t).real {p} = 0 := by simp [measureReal_def, this]
      linarith
    rw [hpay, hpay]
    exact hP q

/-- A finitely supported strategy as a measure: `∑_{p ∈ S} σ t p · δ_p`. -/
noncomputable def re35DiracMeas (S : Finset ℝ) (σ : Bool → ℝ → ℝ) : Bool → Measure ℝ :=
  fun t => ∑ p ∈ S, ENNReal.ofReal (σ t p) • Measure.dirac p

/-- The beliefs `μ` on `S`, made measurable by setting them to `1` (low cost, the pessimistic
belief) off `S`. -/
noncomputable def re35PessBel (S : Finset ℝ) (μ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => 1 + ∑ p ∈ S, (μ p - 1) * Set.indicator {p} (fun _ => (1 : ℝ)) x

/-- `re35PessBel` agrees with `μ` on `S`. -/
theorem re35PessBel_mem {S : Finset ℝ} {μ : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) :
    re35PessBel S μ x = μ x := by
  unfold re35PessBel
  rw [Finset.sum_eq_single x (fun p _ hpx => by
    rw [Set.indicator_of_notMem (by simpa using (Ne.symm hpx)), mul_zero])
    (fun h => absurd hx h)]
  simp

/-- `re35PessBel` is `1` off `S`. -/
theorem re35PessBel_not_mem {S : Finset ℝ} {μ : ℝ → ℝ} {x : ℝ} (hx : x ∉ S) :
    re35PessBel S μ x = 1 := by
  unfold re35PessBel
  rw [Finset.sum_eq_zero (fun p hp => by
    rw [Set.indicator_of_notMem (by
      simp only [Set.mem_singleton_iff]; exact fun e => hx (e ▸ hp)), mul_zero])]
  simp

/-- Integrals against `re35DiracMeas` are weighted sums. -/
theorem re35DiracMeas_integral {S : Finset ℝ} {σ : Bool → ℝ → ℝ} (hσ : ∀ t p, 0 ≤ σ t p)
    (t : Bool) (f : ℝ → ℝ) : ∫ p, f p ∂re35DiracMeas S σ t = ∑ p ∈ S, σ t p * f p := by
  unfold re35DiracMeas
  rw [integral_finsetSum_measure (fun p _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hσ t p), smul_eq_mul]

/-- `withDensity` commutes with finite sums of measures. -/
theorem re35_withDensity_finsetSum (S : Finset ℝ) (ν : ℝ → Measure ℝ) (f : ℝ → ENNReal) :
    (∑ p ∈ S, ν p).withDensity f = ∑ p ∈ S, (ν p).withDensity f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx,
      withDensity_add_measure, ih]

/-- **Review Exercise 35(ii)**, the converse of `review_exercise_35_ii_measure_to_finite`: every
finitely supported equilibrium, written as sums of Dirac masses with the beliefs made
pessimistic off its support, is an equilibrium with measure strategies, with the same mean
price. -/
theorem review_exercise_35_ii_finite_to_measure (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) :
    IsRE35MeasPBE a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) ∧
      re35MeasMean (re35DiracMeas S σ) = re35MixMean S σ := by
  classical
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hint := re35DiracMeas_integral (S := S) h.1
  have hmean : re35MeasMean (re35DiracMeas S σ) = re35MixMean S σ := by
    unfold re35MeasMean re35MixMean
    rw [hint, hint]
  have hcont : ∀ c ci, re35MeasCont a b d cL cH (re35DiracMeas S σ) (re35PessBel S μ) c ci =
      re35MixCont a b d cL cH S σ μ c ci := by
    intro c ci
    unfold re35MeasCont re35MixCont
    rw [hint, hint]
    congr 2 <;> refine Finset.sum_congr rfl fun p hp => ?_ <;> rw [re35PessBel_mem hp]
  have hpay : ∀ t q ν, re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t q ν =
      re35MixPay a b d cL cH δ S σ μ t q ν := by
    intro t q ν
    unfold re35MeasPay re35MixPay
    rw [hmean, hcont]
  have hbel : ∀ q, 0 ≤ re35PessBel S μ q ∧ re35PessBel S μ q ≤ 1 := by
    intro q
    by_cases hq : q ∈ S
    · rw [re35PessBel_mem hq]; exact h.2.2.1 q
    · rw [re35PessBel_not_mem hq]; norm_num
  have hmeas : Measurable (re35PessBel S μ) :=
    measurable_const.add (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (measurable_const.indicator (measurableSet_singleton p)))
  have hprob : ∀ t, IsProbabilityMeasure (re35DiracMeas S σ t) := by
    intro t
    constructor
    unfold re35DiracMeas
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => h.1 t p), h.2.1 t, ENNReal.ofReal_one]
  have hBayes : re35DiracMeas S σ true =
      (re35DiracMeas S σ true + re35DiracMeas S σ false).withDensity
        (fun p => ENNReal.ofReal (re35PessBel S μ p)) := by
    unfold re35DiracMeas
    rw [withDensity_add_measure, re35_withDensity_finsetSum, re35_withDensity_finsetSum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [withDensity_smul_measure, withDensity_smul_measure, dirac_withDensity, smul_smul,
      smul_smul, ← add_smul, re35PessBel_mem hp]
    congr 1
    rw [← ENNReal.ofReal_mul (h.1 true p), ← ENNReal.ofReal_mul (h.1 false p),
      ← ENNReal.ofReal_add (mul_nonneg (h.1 true p) (h.2.2.1 p).1)
        (mul_nonneg (h.1 false p) (h.2.2.1 p).1)]
    congr 1
    linear_combination -(h.2.2.2 p hp)
  refine ⟨⟨⟨hprob, fun t => ?_, hmeas, hbel, hBayes⟩, fun t => ?_⟩, hmean⟩
  · unfold re35DiracMeas
    exact integrable_finsetSum_measure.2 (fun p _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · rw [ae_iff]
    unfold re35DiracMeas
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    rcases (h.1 t p).lt_or_eq with hσ | hσ
    · have hP : ∀ q, re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t q
          (re35PessBel S μ q) ≤
          re35MeasPay a b d cL cH δ (re35DiracMeas S σ) (re35PessBel S μ) t p
            (re35PessBel S μ p) := by
        intro q
        rw [hpay, hpay, re35PessBel_mem hp, re35MixPay_eq hb hd h, re35MixPay_eq hb hd h]
        have hq' := hIC t p hp hσ q
        have hmon : re35R a b d cL cH δ (re35MixMean S σ) t q
            (saiExpCost (re35PessBel S μ q) cL cH) ≤
            re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost (μ q) cL cH) := by
          by_cases hq : q ∈ S
          · rw [re35PessBel_mem hq]
          · rw [re35PessBel_not_mem hq, re35ExpCost_one]
            exact re35R_mono hb hd hc.le hδ hm _ t q le_rfl
              (re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2).1
        linarith
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hP),
        mul_zero]
    · rw [← hσ, ENNReal.ofReal_zero, zero_mul]

end TIO.InformationStrategicBehavior
