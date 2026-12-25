/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiMenusExpectations.RationalExpectations

/-!
# What is identified by each primitive

Strzalecki, *Stochastic Choice Theory*, Sections 8.2.2 and 8.3 (pp. 116-118).

* `claim_8_2_probability_not_identified`: the preference over menus alone does not identify the
  probabilities; a change of the probabilities can be undone by a change of the scales (p. 116).
* `claim_8_3_scale_state_dependent`: the stochastic choice function alone identifies the utility up
  to a positive scale `α` and a constant `β` that can both depend on the state (p. 118).
* `claim_8_3_scale`: with both primitives and Rational Expectations the probabilities are identified
  and the scale `α` does not depend on the state (p. 118, a result of Ahn and Sarver, 2013). For
  this the states have to be nonredundant: they have positive probability and different preferences.
  The general version is `claim_8_3_expected_scale`: the expected scale of the utility, given the
  preference, is identified up to one factor.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk RandomUtility MeasureTheory CE.Foundations

universe u

variable {Z : Type u} [Fintype Z] {Ω : Type*} [MeasurableSpace Ω] {Ω' : Type*} [MeasurableSpace Ω']
  {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {P' : Measure Ω'} {U' : Ω' → Lottery Z → ℝ}
  {R : LotteryMenu Z → LotteryMenu Z → Prop} {ρ : SCF (Lottery Z)}

/-- **The preference over menus does not identify the probabilities** (Strzalecki, p. 116): with
finitely many states all positive probabilities `c'` are possible, if the utilities are rescaled by
`c s / c' s`. -/
theorem claim_8_2_probability_not_identified {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {c c' : S → ℝ} (v : S → Z → ℝ) (hc : ∀ s, 0 < c s)
    (hc' : ∀ s, 0 < c' s) (h1 : ∑ s, c' s = 1)
    (h : DLRRep (finMeasure c) (fun s => EU (v s)) R) :
    DLRRep (finMeasure c') (fun s => EU fun z => c s / c' s * v s z + 0) R ∧
      ∀ s, prefOf (EU fun z => c s / c' s * v s z + 0) = prefOf (EU (v s)) := by
  have hp := isProbabilityMeasure_finMeasure (fun s => (hc' s).le) h1
  have h2 := dlrRep_finite (finMeasure c') fun s z => c s / c' s * v s z + 0
  refine ⟨⟨hp, h2.measurable, h2.eu, h2.integrable, fun A B => ?_⟩, fun s => ?_⟩
  · have h3 : ∀ A : LotteryMenu Z,
        ∫ s, menuMax (EU fun z => c s / c' s * v s z + 0) A ∂(finMeasure c') =
          ∫ s, menuMax (EU (v s)) A ∂(finMeasure c) := by
      intro A
      rw [integral_finMeasure fun s => (hc' s).le, integral_finMeasure fun s => (hc s).le]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [menuMax_affine _ (div_pos (hc s) (hc' s)).le, add_zero, ← mul_assoc,
        mul_div_cancel₀ _ (hc' s).ne']
    rw [h.represents, h3, h3]
  · funext p q
    refine propext ?_
    change EU _ q ≤ EU _ p ↔ EU _ q ≤ EU _ p
    rw [EU_affine, EU_affine, add_le_add_iff_right,
      mul_le_mul_iff_right₀ (div_pos (hc s) (hc' s))]

omit [Fintype Z] in
/-- **The stochastic choice function does not identify the scale** (Strzalecki, p. 118): the utility
in each state can be multiplied by a positive number and shifted by a constant, both depending on
the state. -/
theorem claim_8_3_scale_state_dependent (h : REUTieRep P U ρ) {α β : Ω → ℝ} (hα : Measurable α)
    (hβ : Measurable β) (h0 : ∀ ω, 0 < α ω) :
    REUTieRep P (fun ω p => α ω * U ω p + β ω) ρ := by
  have hcmp : ∀ ω p q, α ω * U ω p + β ω < α ω * U ω q + β ω ↔ U ω p < U ω q := fun ω p q => by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ (h0 ω)]
  refine ⟨h.isProb, measurable_pi_iff.2 fun p =>
    (hα.mul (measurable_pi_iff.1 h.measurable p)).add hβ, ?_, ?_, fun A p hp => ?_,
      fun A p hp => ?_⟩
  · filter_upwards [h.eu] with ω ⟨u, hu⟩
    refine ⟨fun z => α ω * u z + β ω, ?_⟩
    funext p
    rw [EU_affine, hu]
  · filter_upwards [h.nonconst] with ω ⟨p, q, hpq⟩
    refine ⟨p, q, fun he => hpq ?_⟩
    exact mul_left_cancel₀ (h0 ω).ne' (add_right_cancel he)
  · refine le_trans (le_of_eq (congrArg P.real ?_)) (h.lower A p hp)
    ext ω
    exact forall₃_congr fun q _ _ => hcmp ω q p
  · refine (h.upper A p hp).trans (le_of_eq (congrArg P.real ?_))
    ext ω
    exact forall₂_congr fun q _ => not_lt.symm.trans ((not_congr (hcmp ω p q).symm).trans not_lt)

variable [Nonempty Z]

/-- The state measure of a single normalized utility is the expected scale on its event. -/
theorem stateMeasure_singleton (h : DLRRep P U R) (n : Z → ℝ) :
    stateMeasure P U {u | u.1 ∈ ({n} : Set (Z → ℝ))} =
      ENNReal.ofReal (∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P) := by
  have hm := measurableSet_classEvent h.measurable n
  have hm' : MeasurableSet {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} :=
    measurable_normal_bernoulli h.measurable (measurableSet_singleton n)
  rw [stateMeasure_apply h.measurable (measurableSet_singleton n),
    ofReal_integral_eq_lintegral_ofReal h.integrable_spread.integrableOn
      (Filter.Eventually.of_forall fun ω => spread_nonneg _),
    ← lintegral_indicator hm', ← lintegral_indicator hm]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : normalState (bernoulliOf U ω) = n
  · have h3 : ω ∈ {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} := h1
    rw [Set.indicator_of_mem h3]
    rcases (spread_nonneg (bernoulliOf U ω)).eq_or_lt with h2 | h2
    · rw [Set.indicator_of_notMem fun h' => h'.1.ne h2, ← h2, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_mem (show ω ∈ classEvent U n from ⟨h2, h1⟩)]
  · have h3 : ω ∉ {ω | normalState (bernoulliOf U ω) ∈ ({n} : Set (Z → ℝ))} := h1
    rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h' => h1 h'.2]

/-- **Identification with both primitives, general version** (Strzalecki, p. 118): for two
representations with Rational Expectations of the same pair, the probabilities of the nontrivial
preferences coincide, and there is one factor `a > 0`, the same for all preferences, that relates
the expected scales of the utility on the events with a given preference. -/
theorem claim_8_3_expected_scale (h : AhnSarverRep P P U R ρ) (h' : AhnSarverRep P' P' U' R ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, P'.real (classEvent U' n) = P.real (classEvent U n) ∧
      ∫ ω in classEvent U' n, spread (bernoulliOf U' ω) ∂P' =
        a * ∫ ω in classEvent U n, spread (bernoulliOf U ω) ∂P := by
  obtain ⟨a, ha, he⟩ := theorem_8_11_measure h.dlr h'.dlr
  refine ⟨a, ha, fun n => ⟨h'.reu.classProb_eq (finiteRealizations_of_range h'.finite) h.reu
    (finiteRealizations_of_range h.finite) n, ?_⟩⟩
  have h1 := stateMeasure_singleton h'.dlr n
  rw [he, Measure.smul_apply, stateMeasure_singleton h.dlr n, smul_eq_mul,
    ← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ha.le
      (integral_nonneg fun ω => spread_nonneg _)) (integral_nonneg fun ω => spread_nonneg _)] at h1
  exact h1.symm

/-- The states of a representation are **nonredundant**: every state has positive probability, and
different states have different preferences. -/
def Nonredundant (P : Measure Ω) (U : Ω → Lottery Z → ℝ) : Prop :=
  (∀ ω, P {ω} ≠ 0) ∧ Function.Injective fun ω => prefOf (U ω)

omit [Fintype Z] [Nonempty Z] in
theorem forall_of_ae_of_singleton {p : Ω → Prop} (h : ∀ ω, P {ω} ≠ 0) (hp : ∀ᵐ ω ∂P, p ω) (ω : Ω) :
    p ω := by
  by_contra hne
  exact h ω (measure_mono_null (Set.singleton_subset_iff.2 hne) hp)

theorem Nonredundant.classEvent_eq (hn : Nonredundant P U) (h : REUTieRep P U ρ) (ω : Ω) :
    ω ∈ classEvent U (normalState (bernoulliOf U ω)) ∧
      classEvent U (normalState (bernoulliOf U ω)) = {ω} := by
  have h1 := forall_of_ae_of_singleton hn.1 (ae_spread_pos h.eu h.nonconst)
  have h2 := forall_of_ae_of_singleton hn.1 (ae_eq_EU h.eu)
  refine ⟨⟨h1 ω, rfl⟩, ?_⟩
  ext ω'
  refine ⟨fun h3 => hn.2 ?_, fun h3 => ?_⟩
  · change prefOf (U ω') = prefOf (U ω)
    rw [h2 ω', h2 ω]
    exact prefOf_eq_iff.2 (Or.inr ⟨h1 ω', h1 ω, h3.2⟩)
  · rw [Set.mem_singleton_iff.1 h3]
    exact ⟨h1 ω, rfl⟩

/-- **With both primitives the scale is state-independent** (Strzalecki, p. 118; Ahn and Sarver,
2013). Let `(P, U)` and `(P', U')` be nonredundant representations with Rational Expectations of the
same pair `(R, ρ)`. Then there is a bijection between the states that preserves the preference and
the probability, and there is one number `α > 0` such that in all matched states
`U' = α U + β`, where only the constant `β` can depend on the state. -/
theorem claim_8_3_scale (h : AhnSarverRep P P U R ρ) (h' : AhnSarverRep P' P' U' R ρ)
    (hn : Nonredundant P U) (hn' : Nonredundant P' U') :
    ∃ (e : Ω ≃ Ω') (α : ℝ) (β : Ω → ℝ), 0 < α ∧ ∀ ω, prefOf (U' (e ω)) = prefOf (U ω) ∧
      P' {e ω} = P {ω} ∧ ∀ p, U' (e ω) p = α * U ω p + β ω := by
  have hP := h.reu.isProb
  have hP' := h'.reu.isProb
  obtain ⟨a, ha, hE⟩ := claim_8_3_expected_scale h h'
  have s1 := forall_of_ae_of_singleton hn.1 (ae_spread_pos h.reu.eu h.reu.nonconst)
  have s2 := forall_of_ae_of_singleton hn.1 (ae_eq_EU h.reu.eu)
  have s1' := forall_of_ae_of_singleton hn'.1 (ae_spread_pos h'.reu.eu h'.reu.nonconst)
  have s2' := forall_of_ae_of_singleton hn'.1 (ae_eq_EU h'.reu.eu)
  have hex : ∀ ω, ∃ ω', normalState (bernoulliOf U' ω') = normalState (bernoulliOf U ω) := by
    intro ω
    have h1 := (hE (normalState (bernoulliOf U ω))).1
    rw [(hn.classEvent_eq h.reu ω).2] at h1
    have h2 : P'.real (classEvent U' (normalState (bernoulliOf U ω))) ≠ 0 := by
      rw [h1]
      exact (ENNReal.toReal_pos (hn.1 ω) (measure_ne_top _ _)).ne'
    obtain ⟨ω', h3⟩ := nonempty_of_measure_ne_zero fun h0 => h2 (by
      rw [measureReal_def, h0, ENNReal.toReal_zero])
    exact ⟨ω', h3.2⟩
  have hex' : ∀ ω', ∃ ω, normalState (bernoulliOf U ω) = normalState (bernoulliOf U' ω') := by
    intro ω
    have h1 := (hE (normalState (bernoulliOf U' ω))).1
    rw [(hn'.classEvent_eq h'.reu ω).2] at h1
    have h2 : P.real (classEvent U (normalState (bernoulliOf U' ω))) ≠ 0 := by
      rw [← h1]
      exact (ENNReal.toReal_pos (hn'.1 ω) (measure_ne_top _ _)).ne'
    obtain ⟨ω', h3⟩ := nonempty_of_measure_ne_zero fun h0 => h2 (by
      rw [measureReal_def, h0, ENNReal.toReal_zero])
    exact ⟨ω', h3.2⟩
  have hinj : ∀ {ω₁ ω₂}, normalState (bernoulliOf U ω₁) = normalState (bernoulliOf U ω₂) →
      ω₁ = ω₂ := by
    intro ω₁ ω₂ h1
    have h2 := (hn.classEvent_eq h.reu ω₁).1
    rw [h1, (hn.classEvent_eq h.reu ω₂).2] at h2
    exact h2
  have hinj' : ∀ {ω₁ ω₂}, normalState (bernoulliOf U' ω₁) = normalState (bernoulliOf U' ω₂) →
      ω₁ = ω₂ := by
    intro ω₁ ω₂ h1
    have h2 := (hn'.classEvent_eq h'.reu ω₁).1
    rw [h1, (hn'.classEvent_eq h'.reu ω₂).2] at h2
    exact h2
  choose f hf using hex
  choose g hg using hex'
  let e : Ω ≃ Ω' := ⟨f, g, fun ω => hinj ((hg _).trans (hf ω)),
    fun ω => hinj' ((hf _).trans (hg ω))⟩
  refine ⟨e, a, fun ω => EU (bernoulliOf U' (f ω)) (uniformLottery Z) -
    a * EU (bernoulliOf U ω) (uniformLottery Z), ha, fun ω => ?_⟩
  obtain ⟨h1, h2⟩ := hE (normalState (bernoulliOf U ω))
  have h3 := (hn'.classEvent_eq h'.reu (f ω)).2
  have h4 := (hn.classEvent_eq h.reu ω).2
  have m3 := measurableSet_classEvent h'.dlr.measurable (normalState (bernoulliOf U' (f ω)))
  have m4 := measurableSet_classEvent h.dlr.measurable (normalState (bernoulliOf U ω))
  rw [hf ω] at h3 m3
  rw [h3] at m3 h1 h2
  rw [h4] at m4 h1 h2
  have h5 : P'.real {f ω} * spread (bernoulliOf U' (f ω)) =
      a * (P.real {ω} * spread (bernoulliOf U ω)) := by
    rw [setIntegral_congr_fun (g := fun _ => spread (bernoulliOf U' (f ω))) m3 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx], setIntegral_congr_fun
        (g := fun _ => spread (bernoulliOf U ω)) m4 fun x hx => by
          rw [Set.mem_singleton_iff.1 hx], setIntegral_const, setIntegral_const] at h2
    exact h2
  have h6 : 0 < P.real {ω} := ENNReal.toReal_pos (hn.1 ω) (measure_ne_top _ _)
  have h7 : spread (bernoulliOf U' (f ω)) = a * spread (bernoulliOf U ω) := by
    rw [h1] at h5
    refine mul_left_cancel₀ h6.ne' ?_
    rw [h5]
    ring
  refine ⟨?_, (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1,
    fun p => ?_⟩
  · change prefOf (U' (f ω)) = prefOf (U ω)
    rw [s2, s2']
    exact prefOf_eq_iff.2 (Or.inr ⟨s1' _, s1 _, hf ω⟩)
  · change U' (f ω) p = _
    rw [s2 ω, s2' (f ω), EU_decomp (bernoulliOf U' (f ω)) p, EU_decomp (bernoulliOf U ω) p,
      hf ω, h7]
    ring

/-- A nonredundant representation with Rational Expectations: two prizes and two equally likely
states with opposite preferences. -/
theorem nonredundant_instance : ∃ (P : Measure Bool) (U : Bool → Lottery Bool → ℝ)
    (R : LotteryMenu Bool → LotteryMenu Bool → Prop) (ρ : SCF (Lottery Bool)),
      AhnSarverRep P P U R ρ ∧ Nonredundant P U := by
  have hd : ∀ _s : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  obtain ⟨R, ρ, h⟩ := exists_ahnSarverRep twoPrizes
    (fun s => ⟨s, !s, by cases s <;> simp [twoPrizes]⟩) hd (by norm_num) hd (by norm_num)
  refine ⟨_, _, R, ρ, h, fun s => ?_, fun s t hst => ?_⟩
  · rw [finMeasure_singleton]
    simp
  · have h1 : prefOf (EU (twoPrizes t)) (pointMass s) (pointMass t) := by
      rw [← show prefOf (EU (twoPrizes s)) = prefOf (EU (twoPrizes t)) from hst]
      simp only [prefOf, EU_pointMass, twoPrizes, ↓reduceIte]
      split_ifs <;> norm_num
    by_contra hne
    simp only [prefOf, EU_pointMass, twoPrizes, ↓reduceIte, ite_eq_right hne] at h1
    norm_num at h1

end Strzalecki.MenusExpectations
