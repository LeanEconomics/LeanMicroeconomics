/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiMenusExpectations.StateMeasure
import StrzaleckiStochasticRisk.RandomExpectedUtility

/-!
# The theorem of Dekel, Lipman and Rustichini

Strzalecki, *Stochastic Choice Theory*, Definition 8.7 and Theorem 8.10 (p. 116). The set `Z` of
prizes is finite and nonempty, and preferences are defined on the nonempty and compact sets of
lotteries over `Z`.

* `DLRRep P U R`: the random expected utility `U` on the probability space `(Ω, P)` represents the
  preference `R` over menus by `V(A) = E max_{p ∈ A} U(p)`. The expectation has to exist, so that
  integrability is a part of the definition.
* `theorem_8_10`: a preference has such a representation iff it satisfies Preference for
  Flexibility, Menu Independence and Archimedean Continuity. The book refers to a paper for the
  proof; the proof here is our own (see `MenuUtility` and `StateMeasure`).
* `dlrRep_finite`: finitely many states with arbitrary utilities and probabilities always give a
  representation of some preference.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk MeasureTheory CE.Foundations

universe u

variable {Z : Type u} [Fintype Z] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Probabilities on finite sets -/

/-- The measure on a finite set with the weights `c`. -/
noncomputable def finMeasure {S : Type*} [Fintype S] [MeasurableSpace S] (c : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (c s) • Measure.dirac s

theorem finMeasure_apply {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (c : S → ℝ) (T : Set S) [DecidablePred (· ∈ T)] :
    finMeasure c T = ∑ s with s ∈ T, ENNReal.ofReal (c s) := by
  rw [finMeasure, Measure.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' s (.of_discrete), smul_eq_mul]
  by_cases h : s ∈ T <;> simp [h]

theorem isProbabilityMeasure_finMeasure {S : Type*} [Fintype S] [MeasurableSpace S] {c : S → ℝ}
    (h0 : ∀ s, 0 ≤ c s) (h1 : ∑ s, c s = 1) : IsProbabilityMeasure (finMeasure c) := by
  refine ⟨?_⟩
  rw [finMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h0 s, h1, ENNReal.ofReal_one]

theorem finMeasure_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (c : S → ℝ) (s : S) : finMeasure c {s} = ENNReal.ofReal (c s) := by
  classical
  rw [finMeasure_apply]
  simp [Finset.sum_filter]

theorem integral_finMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c : S → ℝ} (h0 : ∀ s, 0 ≤ c s) (f : S → ℝ) :
    ∫ s, f s ∂(finMeasure c) = ∑ s, c s * f s := by
  rw [finMeasure, integral_finsetSum_measure fun s _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 s), smul_eq_mul]

/-! ### Definition 8.7 -/

variable (P : Measure Ω) (U : Ω → Lottery Z → ℝ) (R : LotteryMenu Z → LotteryMenu Z → Prop) in
/-- **Definition 8.7** (Strzalecki, p. 116): the random expected utility `U` on `(Ω, P)` is a **DLR
representation** of the preference `R` over menus of lotteries: `V(A) = E max_{p ∈ A} U(p)` is
well defined and represents `R`. As in Definition 4.12, the realized utility is an expected utility
function with probability one. -/
structure DLRRep : Prop where
  isProb : IsProbabilityMeasure P
  measurable : Measurable U
  eu : ∀ᵐ ω ∂P, IsEUFunction (U ω)
  integrable : ∀ A : LotteryMenu Z, Integrable (fun ω => menuMax (U ω) A) P
  represents : ∀ A B : LotteryMenu Z,
    R A B ↔ ∫ ω, menuMax (U ω) B ∂P ≤ ∫ ω, menuMax (U ω) A ∂P

/-- **Definition 8.7** (Strzalecki, p. 116): `R` has a DLR representation. -/
def HasDLR (R : LotteryMenu Z → LotteryMenu Z → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Lottery Z → ℝ), DLRRep P U R

variable {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {R : LotteryMenu Z → LotteryMenu Z → Prop}

/-- The random Bernoulli utility `ω ↦ (z ↦ U_ω(δ_z))` of a random expected utility. -/
noncomputable def bernoulliOf (U : Ω → Lottery Z → ℝ) : Ω → Z → ℝ := fun ω z => U ω (pointMass z)

omit [Fintype Z] in
theorem measurable_bernoulliOf (hU : Measurable U) : Measurable (bernoulliOf U) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.1 hU _

omit [Fintype Z] [MeasurableSpace Ω] in
theorem eq_EU_bernoulliOf {ω : Ω} (h : IsEUFunction (U ω)) : U ω = EU (bernoulliOf U ω) := by
  obtain ⟨u, hu⟩ := h
  have : bernoulliOf U ω = u := funext fun z => by rw [bernoulliOf, hu, EU_pointMass]
  rw [this, hu]

omit [Fintype Z] in
theorem ae_eq_EU (h : ∀ᵐ ω ∂P, IsEUFunction (U ω)) : ∀ᵐ ω ∂P, U ω = EU (bernoulliOf U ω) :=
  h.mono fun _ => eq_EU_bernoulliOf

/-- The value of a menu in a DLR representation is linear in mixtures. -/
theorem DLRRep.value_mix (h : DLRRep P U R) (a : unitInterval) (A B : LotteryMenu Z) :
    ∫ ω, menuMax (U ω) (mixLM a A B) ∂P =
      a * ∫ ω, menuMax (U ω) A ∂P + (1 - a) * ∫ ω, menuMax (U ω) B ∂P := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h.integrable A).const_mul _) ((h.integrable B).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [hω]
  exact menuMax_mix _ a A B

/-- The value of a menu in a DLR representation is increasing in the support function. -/
theorem DLRRep.value_mono (h : DLRRep P U R) {A B : LotteryMenu Z}
    (hAB : ∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) :
    ∫ ω, menuMax (U ω) B ∂P ≤ ∫ ω, menuMax (U ω) A ∂P := by
  refine integral_mono_ae (h.integrable B) (h.integrable A) ?_
  filter_upwards [ae_eq_EU h.eu] with ω hω
  rw [hω]
  exact hAB _

/-! ### Necessity of the axioms -/

theorem DLRRep.isPreference (h : DLRRep P U R) : IsPreference R :=
  ⟨fun A B => by rw [h.represents, h.represents]; exact le_total _ _, fun A B C h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem DLRRep.strict_iff (h : DLRRep P U R) (A B : LotteryMenu Z) :
    StrictPart R A B ↔ ∫ ω, menuMax (U ω) B ∂P < ∫ ω, menuMax (U ω) A ∂P := by
  rw [h.isPreference.complete.strictPart_iff, h.represents, not_le]

/-- **Preference for Flexibility is necessary** (Strzalecki, pp. 113, 116). -/
theorem DLRRep.flexibility (h : DLRRep P U R) : FlexibilityLM R :=
  fun A B hAB => (h.represents A B).2 (h.value_mono fun u => menuMax_mono u hAB)

/-- **Menu Independence is necessary** (Strzalecki, p. 116). -/
theorem DLRRep.menuIndependence (h : DLRRep P U R) : MenuIndependence R := by
  intro A B hAB C a ha
  rw [h.strict_iff] at hAB ⊢
  rw [h.value_mix, h.value_mix, add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left hAB ha

/-- **Archimedean Continuity is necessary** (Strzalecki, p. 116). -/
theorem DLRRep.menuArchimedean (h : DLRRep P U R) : MenuArchimedean R := by
  intro A B C hAB hBC
  rw [h.strict_iff] at hAB hBC
  set x := ∫ ω, menuMax (U ω) A ∂P with hx
  set y := ∫ ω, menuMax (U ω) B ∂P with hy
  set z := ∫ ω, menuMax (U ω) C ∂P with hz
  have hxz : 0 < x - z := by linarith
  let t : ℝ := (y - z) / (x - z)
  have ht0 : 0 < t := div_pos (by linarith) hxz
  have ht1 : t < 1 := (div_lt_one hxz).2 (by linarith)
  have ht : t * (x - z) = y - z := div_mul_cancel₀ _ hxz.ne'
  refine ⟨⟨(t + 1) / 2, by linarith, by linarith⟩, ⟨t / 2, by linarith, by linarith⟩,
    ⟨by change 0 < (t + 1) / 2; linarith, by change (t + 1) / 2 < 1; linarith⟩,
    ⟨by change 0 < t / 2; linarith, by change t / 2 < 1; linarith⟩, ?_, ?_⟩
  · rw [h.strict_iff, h.value_mix, ← hx, ← hy, ← hz]
    change y < (t + 1) / 2 * x + (1 - (t + 1) / 2) * z
    nlinarith
  · rw [h.strict_iff, h.value_mix, ← hx, ← hy, ← hz]
    change t / 2 * x + (1 - t / 2) * z < y
    nlinarith

/-! ### Theorem 8.10 -/

/-- A distribution over Bernoulli utilities for which all menus have finite value is a DLR
representation of the preference that it defines. -/
theorem dlrRep_of_bernoulli (P : Measure Ω) [hP : IsProbabilityMeasure P] {v : Ω → Z → ℝ}
    (hv : Measurable v) (hi : ∀ A : LotteryMenu Z, Integrable (fun ω => menuMax (EU (v ω)) A) P) :
    DLRRep P (fun ω => EU (v ω)) fun A B =>
      ∫ ω, menuMax (EU (v ω)) B ∂P ≤ ∫ ω, menuMax (EU (v ω)) A ∂P :=
  ⟨hP, measurable_EU hv, Filter.Eventually.of_forall fun ω => ⟨v ω, rfl⟩, hi, fun _ _ => Iff.rfl⟩

/-- **Finitely many states**: every probability on a finite set of states and every
Bernoulli utility in each state give a DLR representation. -/
theorem dlrRep_finite {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (v : S → Z → ℝ) :
    DLRRep P (fun s => EU (v s)) fun A B =>
      ∫ s, menuMax (EU (v s)) B ∂P ≤ ∫ s, menuMax (EU (v s)) A ∂P :=
  dlrRep_of_bernoulli P .of_discrete fun _ => .of_finite

/-- **Theorem 8.10, the axioms are sufficient** (Strzalecki, p. 116). -/
theorem hasDLR_of_axioms [Nonempty Z] (hR : IsPreference R) (h1 : FlexibilityLM R)
    (h2 : MenuIndependence R) (h3 : MenuArchimedean R) : HasDLR R := by
  obtain ⟨V, hV, hmix⟩ := exists_linear_value hR h1 h2 h3
  obtain ⟨μ, hμ, hint⟩ := exists_state_measure hmix fun A B h =>
    (hV A B).1 (rel_of_menuMax_le hR h1 h2 h)
  by_cases h0 : μ Set.univ = 0
  · -- all menus are indifferent
    rw [Measure.measure_univ_eq_zero] at h0
    have hc : ∀ A, V A = V (singleLM (uniformLottery Z)) := fun A => by
      rw [hint A, h0, integral_zero_measure, zero_add]
    let : MeasurableSpace PUnit.{u + 1} := ⊤
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, fun _ => EU fun _ => 0, inferInstance,
      measurable_const, Filter.Eventually.of_forall fun _ => ⟨_, rfl⟩,
      fun A => integrable_const _, fun A B => ?_⟩
    have h4 : ∀ A : LotteryMenu Z, menuMax (EU fun _ : Z => (0 : ℝ)) A = 0 := fun A => by
      obtain ⟨p, -, hp⟩ := exists_menuMax (fun _ : Z => (0 : ℝ)) A
      rw [← hp, EU_const]
    simp only [h4, hV, hc A, hc B, le_refl]
  · -- normalize the measure
    have hm : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos h0 (measure_ne_top μ _)
    have hval : ∀ A : LotteryMenu Z,
        ∫ u, menuMax (EU u.1) A ∂((μ Set.univ)⁻¹ • μ) =
          (μ Set.univ).toReal⁻¹ * ∫ u, menuMax (EU u.1) A ∂μ := fun A => by
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    refine ⟨normalStates Z, inferInstance, (μ Set.univ)⁻¹ • μ, fun u => EU u.1,
      ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)]⟩,
      measurable_EU measurable_subtype_coe, Filter.Eventually.of_forall fun u => ⟨u.1, rfl⟩,
      fun A => (integrable_supportC μ A).smul_measure (ENNReal.inv_ne_top.2 h0), fun A B => ?_⟩
    rw [hV, hval, hval, mul_le_mul_iff_right₀ (inv_pos.2 hm), hint A, hint B, add_le_add_iff_right]

/-- **Theorem 8.10** (Strzalecki, p. 116; Dekel, Lipman and Rustichini, 2001; Dekel, Lipman,
Rustichini and Sarver, 2007): for a finite nonempty set of prizes, a preference (a complete and
transitive relation) over nonempty compact sets of lotteries has a DLR representation
`V(A) = E max_{p ∈ A} U(p)`, with a random expected utility `U`, iff it satisfies Preference for
Flexibility, Menu Independence and Archimedean Continuity. -/
theorem theorem_8_10 [Nonempty Z] (hR : IsPreference R) :
    HasDLR R ↔ FlexibilityLM R ∧ MenuIndependence R ∧ MenuArchimedean R :=
  ⟨fun ⟨_, _, _, _, h⟩ => ⟨h.flexibility, h.menuIndependence, h.menuArchimedean⟩,
    fun ⟨h1, h2, h3⟩ => hasDLR_of_axioms hR h1 h2 h3⟩

/-- Completeness and transitivity are necessary as well. -/
theorem theorem_8_10_preference [Nonempty Z] : HasDLR R ↔
    IsPreference R ∧ FlexibilityLM R ∧ MenuIndependence R ∧ MenuArchimedean R :=
  ⟨fun h => by
    obtain ⟨_, _, _, _, h'⟩ := id h
    exact ⟨h'.isPreference, (theorem_8_10 h'.isPreference).1 h⟩,
    fun h => (theorem_8_10 h.1).2 h.2⟩

end Strzalecki.MenusExpectations
