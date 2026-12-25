/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.AnscombeAumann
import GilboaChoquetUtility.SchmeidlerTheorem
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The Anscombe-Aumann theorem

Gilboa, *Theory of Decision under Uncertainty*, Chapter 15: Theorem 7 (p. 205) and the remark on
state-dependent utilities (p. 206). `S` is finite and `X` is arbitrary.

* `theorem_7`: AA1-AA5 hold iff `f ≽ g ↔ ∑ s, μ s E_{f(s)} u ≥ ∑ s, μ s E_{g(s)} u` for a
  probability vector `μ` and a non-constant `u`; `theorem_7_measure` is the same with a measure.
* `theorem_7_unique`: `μ` is unique and `u` is unique up to positive affine transformations.
* `theorem_7_outcomes`: AA5 may be read with outcomes, as printed.

The book gives no proof. Theorem 7 is deduced here from Theorem 8: Independence for all acts makes
the capacity additive. The value of an act is Kreps's `SubjectiveHorseValue`. His version
(*Microeconomic Foundations I*, Proposition 5.13) has axioms that exclude null states;
`kreps_axioms_iff` and `kreps_no_null_states` compare the two sets of axioms.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop}

/-- `(μ, u)` is an **Anscombe-Aumann representation** of `R` (Gilboa, p. 205): `μ` is a probability
on `S`, `u` is not constant, and acts are ranked by `∑ s, μ s * E_{f(s)} u`. -/
structure IsAnscombeAumannRep (μ : S → ℝ) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  prob : IsProbVector μ
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f

variable {μ : S → ℝ} {u : X → ℝ} {v : Finset S → ℝ}

/-- For an additive capacity Choquet expected utility is subjective expected utility. -/
theorem choquetValue_probSet (μ : S → ℝ) (u : X → ℝ) (f : Act S X) :
    choquetValue (probSet μ) u f = SubjectiveHorseValue μ u f :=
  choquet_probSet μ _

/-- Anscombe-Aumann representations are the Choquet representations with additive capacity. -/
theorem isAnscombeAumannRep_iff (hμ : IsProbVector μ) :
    IsAnscombeAumannRep μ u R ↔ IsChoquetRep (probSet μ) u R := by
  constructor
  · intro h
    exact ⟨hμ.isCapacity, h.nonconstant, fun f g => by
      rw [h.represents, choquetValue_probSet, choquetValue_probSet]⟩
  · intro h
    exact ⟨hμ, h.nonconstant, fun f g => by
      rw [h.represents, choquetValue_probSet, choquetValue_probSet]⟩

theorem IsAnscombeAumannRep.choquetRep (h : IsAnscombeAumannRep μ u R) :
    IsChoquetRep (probSet μ) u R := (isAnscombeAumannRep_iff h.prob).1 h

theorem IsAnscombeAumannRep.independence (h : IsAnscombeAumannRep μ u R) : ActIndependence R := by
  intro f g k a h0 _
  rw [h.represents, h.represents, subjectiveHorseValue_affine μ u a f k,
    subjectiveHorseValue_affine μ u a g k, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

/-- **Theorem 7, necessity of the axioms** (Gilboa, p. 205). -/
theorem IsAnscombeAumannRep.axioms (h : IsAnscombeAumannRep μ u R) : AnscombeAumannAxioms R :=
  ⟨h.choquetRep.weakOrder, h.choquetRep.continuity, h.independence, h.choquetRep.monotonicity,
    h.choquetRep.axioms.nontrivial⟩

/-- Under Independence Choquet expected utility is affine in mixtures of all acts. -/
theorem IsChoquetRep.mix_of_independence (h : IsChoquetRep v u R) (hi : ActIndependence R)
    (f g : Act S X) (a : Weight) (h0 : 0 < a.val) (h1 : a.val < 1) :
    choquetValue v u (Mix a f g) =
      a.val * choquetValue v u f + (1 - a.val) * choquetValue v u g := by
  have hS := h.capacity.nonempty
  obtain ⟨P, hP⟩ :=
    exists_certainty_equivalent h.weakOrder h.continuity h.monotonicity h.const_iff f
  have e1 : choquetValue v u f = choquetValue v u (constAct S P) :=
    le_antisymm ((h.represents _ _).1 hP.2) ((h.represents _ _).1 hP.1)
  have e2 : choquetValue v u (Mix a f g) = choquetValue v u (Mix a (constAct S P) g) :=
    le_antisymm ((h.represents _ _).1 ((hi _ _ g a h0 h1).1 hP.2))
      ((h.represents _ _).1 ((hi _ _ g a h0 h1).1 hP.1))
  rw [e2, e1]
  exact choquetValue_mix h.capacity (comonotonic_const (ExpectedUtility u P) (utilityOf u g)) a

/-- Under Independence the capacity of Theorem 8 is additive. -/
theorem IsChoquetRep.additive_of_independence [DecidableEq S] (h : IsChoquetRep v u R)
    (hi : ActIndependence R) : IsAdditiveSet v := by
  intro A B hAB
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  let a : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < a.val := by norm_num [a]
  have h1 : a.val < 1 := by norm_num [a]
  have e : choquetValue v u (Mix a (betAct x y A) (betAct x y B)) =
      choquetValue v u (Mix a (betAct x y (A ∪ B)) (betAct x y ∅)) := by
    rw [choquetValue, choquetValue, utilityOf_mix, utilityOf_mix, utilityOf_betAct,
      utilityOf_betAct, utilityOf_betAct, utilityOf_betAct]
    congr 1
    funext s
    by_cases hA : s ∈ A
    · simp [hA, Finset.disjoint_left.1 hAB hA]
    · by_cases hB : s ∈ B
      · simp only [hA, hB, Finset.mem_union, or_true, Finset.notMem_empty, ↓reduceIte, a]
        ring
      · simp [hA, hB]
  rw [h.mix_of_independence hi _ _ a h0 h1, h.mix_of_independence hi _ _ a h0 h1,
    choquetValue_betAct h.capacity hxy.le, choquetValue_betAct h.capacity hxy.le,
    choquetValue_betAct h.capacity hxy.le, choquetValue_betAct h.capacity hxy.le,
    h.capacity.empty] at e
  have hd := sub_pos.2 hxy
  have e2 : (u x - u y) * v (A ∪ B) = (u x - u y) * (v A + v B) := by
    simp only [a] at e
    linarith
  exact mul_left_cancel₀ hd.ne' e2

/-- **Theorem 7, Anscombe and Aumann** (Gilboa, p. 205): a preference over acts satisfies AA1-AA5
if and only if there are a probability `μ` on `S` and a non-constant `u : X → ℝ` such that
`f ≽ g` iff the expectation of `E_{f(s)} u` under `μ` is at least the one of `E_{g(s)} u`. -/
theorem theorem_7 : AnscombeAumannAxioms R ↔
    ∃ (μ : S → ℝ) (u : X → ℝ), IsAnscombeAumannRep μ u R := by
  classical
  refine ⟨fun h => ?_, fun ⟨μ, u, h⟩ => h.axioms⟩
  obtain ⟨v, u, hv⟩ := theorem_8.1 h.schmeidler
  obtain ⟨μ, hμ, rfl⟩ :=
    additive_capacity_iff.1 ⟨hv.capacity, hv.additive_of_independence h.independence⟩
  exact ⟨μ, u, (isAnscombeAumannRep_iff hμ).2 hv⟩

/-- **Theorem 7, uniqueness** (Gilboa, p. 205): `μ` is unique, and `u` is unique up to positive
affine transformations; every such transformation is again a representation. -/
theorem theorem_7_unique (h : IsAnscombeAumannRep μ u R) (μ' : S → ℝ) (u' : X → ℝ) :
    IsAnscombeAumannRep μ' u' R ↔ μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨h1, h2⟩ := (theorem_8_unique h.choquetRep _ _).1 h'.choquetRep
    exact ⟨probSet_injective h1, h2⟩
  · rintro ⟨rfl, h2⟩
    exact (isAnscombeAumannRep_iff h.prob).2 ((theorem_8_unique h.choquetRep _ _).2 ⟨rfl, h2⟩)

/-- **AA5 as printed** (Gilboa, p. 205): in Theorem 7 the non-triviality axiom may ask for two
outcomes instead of two acts. -/
theorem theorem_7_outcomes :
    (ActWeakOrder R ∧ ActContinuity R ∧ ActIndependence R ∧ ActMonotonicity R ∧
      OutcomeNontrivial R) ↔ ∃ (μ : S → ℝ) (u : X → ℝ), IsAnscombeAumannRep μ u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x, y, h5⟩
    exact theorem_7.1 ⟨h1, h2, h3, h4, _, _, h5⟩
  · rintro ⟨μ, u, h⟩
    exact ⟨h.axioms.weakOrder, h.axioms.continuity, h.independence, h.axioms.monotonicity,
      h.choquetRep.outcomeNontrivial⟩

omit [Fintype S] in
/-- **Theorem 7 with a probability measure** (Gilboa, p. 205): the double integral
`∫ E_{f(s)} u dμ(s)` of the book, with every subset of `S` measurable. -/
theorem theorem_7_measure [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] :
    AnscombeAumannAxioms R ↔ ∃ (μ : MeasureTheory.Measure S) (u : X → ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧ (∃ x y, u x ≠ u y) ∧
      ∀ f g, R f g ↔ ∫ s, ExpectedUtility u (g s) ∂μ ≤ ∫ s, ExpectedUtility u (f s) ∂μ := by
  have := Fintype.ofFinite S
  rw [theorem_7]
  constructor
  · rintro ⟨p, u, h⟩
    have ht : ∑ s, ENNReal.ofReal (p s) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h.prob.nonneg s, h.prob.total,
        ENNReal.ofReal_one]
    let q : PMF S := PMF.ofFintype (fun s => ENNReal.ofReal (p s)) ht
    have hq : ∀ F : S → ℝ, ∫ s, F s ∂q.toMeasure = ∑ s, p s * F s := by
      intro F
      rw [PMF.integral_eq_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.prob.nonneg s), smul_eq_mul]
    refine ⟨q.toMeasure, u, PMF.toMeasure.isProbabilityMeasure q, h.nonconstant, fun f g => ?_⟩
    rw [hq, hq]
    exact h.represents f g
  · rintro ⟨μ, u, hμ, hu, h⟩
    have hq : ∀ F : S → ℝ, ∫ s, F s ∂μ = ∑ s, μ.real {s} * F s := by
      intro F
      rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
      rfl
    refine ⟨fun s => μ.real {s}, u, ⟨fun s => MeasureTheory.measureReal_nonneg, ?_⟩, hu,
      fun f g => ?_⟩
    · simp
    · rw [h, hq, hq]
      rfl

/-- **An instance**: every probability and every non-constant utility define a preference that
satisfies AA1-AA5. -/
theorem theorem_7_instance (hμ : IsProbVector μ) (hu : ∃ x y, u x ≠ u y) :
    AnscombeAumannAxioms fun f g : Act S X =>
      SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f :=
  IsAnscombeAumannRep.axioms (μ := μ) (u := u) ⟨hμ, hu, fun _ _ => Iff.rfl⟩

/-- **Theorem 8 is more general than Theorem 7**: if the capacity of a Choquet representation is
not additive, Independence fails. -/
theorem independence_iff_additive [DecidableEq S] (h : IsChoquetRep v u R) :
    ActIndependence R ↔ IsAdditiveSet v := by
  refine ⟨h.additive_of_independence, fun ha => ?_⟩
  obtain ⟨μ, hμ, rfl⟩ := additive_capacity_iff.1 ⟨h.capacity, ha⟩
  exact ((isAnscombeAumannRep_iff hμ).2 h).independence

/-! ### Comparison with the axioms of Kreps -/

omit [Fintype S] in
/-- AA1-AA3 are equivalent to the mixture-space axioms of Kreps. -/
theorem kreps_axioms_iff :
    (ActWeakOrder R ∧ ActContinuity R ∧ ActIndependence R) ↔ MixtureAxioms R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : Rational R := ⟨h1.complete, h1.trans⟩
    have h4 := (proposition_5_11 hr).2 ⟨fun f g hfg a h0 h1 k =>
      ⟨(h3 f g k a h0 h1).1 hfg.1, fun hn => hfg.2 ((h3 g f k a h0 h1).2 hn)⟩, h2⟩
    exact ⟨hr, h4.1, h4.2⟩
  · intro h
    have h4 := (proposition_5_11 h.1).1 h.2
    refine ⟨⟨h.1.1, h.1.2⟩, h4.2, fun f g k a h0 _ => ?_⟩
    obtain ⟨U, hU, ha⟩ := proposition_5_4.1 h
    rw [hU, hU, ha, ha, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm

/-- A state has probability zero iff the outcome in it never matters. -/
theorem null_state_iff [DecidableEq S] (h : IsAnscombeAumannRep μ u R) (s : S) :
    μ s = 0 ↔ ∀ (f : Act S X) (P Q : SimpleLottery X),
      R (Function.update f s P) (Function.update f s Q) := by
  have key : ∀ (f : Act S X) (P Q : SimpleLottery X),
      R (Function.update f s P) (Function.update f s Q) ↔
        μ s * ExpectedUtility u Q ≤ μ s * ExpectedUtility u P := by
    intro f P Q
    have := stateAdditive_local_comparison (fun t P => μ t * ExpectedUtility u P) (r := R)
      h.represents s (Function.update f s P) (Function.update f s Q)
      fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht]
    simpa using this
  constructor
  · intro h0 f P Q
    rw [key, h0, zero_mul, zero_mul]
  · intro hn
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    have h1 := (key _ _ _).1 (hn (constAct S (PureLottery x)) (PureLottery y) (PureLottery x))
    rw [expectedUtility_pure, expectedUtility_pure] at h1
    have h2 := h.prob.nonneg s
    by_contra hne
    exact not_lt.2 h1 (mul_lt_mul_of_pos_left hxy (lt_of_le_of_ne h2 (Ne.symm hne)))

/-- **The same ranking in all states** (Gilboa, p. 206): in every state of positive probability,
lotteries are ranked as constant acts are, whatever the act pays in the other states. -/
theorem claim_15_state_ranking [DecidableEq S] (h : IsAnscombeAumannRep μ u R) {s : S}
    (hs : μ s ≠ 0) (f : Act S X) (P Q : SimpleLottery X) :
    R (Function.update f s P) (Function.update f s Q) ↔ R (constAct S P) (constAct S Q) := by
  have h1 := stateAdditive_local_comparison (fun t P => μ t * ExpectedUtility u P) (r := R)
    h.represents s (Function.update f s P) (Function.update f s Q)
    fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht]
  simp only [Function.update_self] at h1
  rw [h1, h.choquetRep.const_iff]
  exact mul_le_mul_iff_right₀ (lt_of_le_of_ne (h.prob.nonneg s) (Ne.symm hs))

/-- Kreps's condition (f) of Proposition 5.13 is AA1-AA5 without null states. -/
theorem kreps_no_null_states (h : IsAnscombeAumannRep μ u R) :
    StateIndependentComparisons R ↔ ∀ s, 0 < μ s := by
  classical
  constructor
  · intro hi s
    refine lt_of_le_of_ne (h.prob.nonneg s) fun h0 => ?_
    obtain ⟨x, y, hxy⟩ := h.choquetRep.outcomeNontrivial
    have h1 := (null_state_iff h s).1 h0.symm (constAct S (PureLottery x)) (PureLottery y)
      (PureLottery x)
    have h2 := (hi s _ _ fun t ht => by
      rw [Function.update_of_ne ht, Function.update_of_ne ht]).2 h1
    simp only [Function.update_self] at h2
    exact hxy.2 h2
  · exact fun hp => subjectiveActValue_stateIndependent μ hp h.prob.total (ExpectedUtility u)
      h.represents

/-! ### State-dependent utilities -/

/-- **The utilities attached to the states** (Gilboa, p. 206): if `∑ s, E_{f(s)} (U s)` represents
a preference that satisfies AA1-AA5, then `U s x = a μ(s) u(x) + b s`. So the utility of one state
is the utility of any state of positive probability times the ratio of the probabilities, up to a
constant. -/
theorem claim_15_state_utilities (h : IsAnscombeAumannRep μ u R) {U : S → X → ℝ}
    (hU : ∀ f g, R f g ↔ HorseValue U g ≤ HorseValue U f) :
    (∃ a > 0, ∃ b : S → ℝ, ∀ s x, U s x = a * μ s * u x + b s) ∧
    ∀ s t, μ s ≠ 0 → ∃ c : ℝ, ∀ x, U t x = μ t / μ s * U s x + c := by
  have h1 : Represents (HorseValue fun s x => μ s * u x) R := by
    rw [← subjectiveHorseValue_eq_horseValue]
    exact h.represents
  obtain ⟨a, ha, -, b, -, hb, -⟩ := proposition_5_12_unique h1 hU
  have h2 : ∀ s x, U s x = a * μ s * u x + b s := fun s x => by rw [hb]; ring
  refine ⟨⟨a, ha, b, h2⟩, fun s t hs => ⟨b t - μ t / μ s * b s, fun x => ?_⟩⟩
  rw [h2, h2]
  field_simp
  ring

/-- **The remark of p. 206 needs states of positive probability**: the text says that the
utilities attached to the states are positive affine transformations of each other. In a state of
probability zero the utility is constant, so this is false there. -/
theorem claim_15_state_utilities_printed_false :
    ∃ (μ : Fin 2 → ℝ) (u : Bool → ℝ) (R : Act (Fin 2) Bool → Act (Fin 2) Bool → Prop)
      (U : Fin 2 → Bool → ℝ), IsAnscombeAumannRep μ u R ∧
      (∀ f g, R f g ↔ HorseValue U g ≤ HorseValue U f) ∧
      ¬ ∃ a > 0, ∃ b : ℝ, ∀ x, U 1 x = a * U 0 x + b := by
  let μ : Fin 2 → ℝ := ![1, 0]
  let u : Bool → ℝ := fun x => if x then 1 else 0
  refine ⟨μ, u, fun f g => SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f,
    fun s x => μ s * u x, ⟨⟨fun s => ?_, ?_⟩, ⟨true, false, by simp [u]⟩, fun _ _ => Iff.rfl⟩,
    fun f g => ?_, ?_⟩
  · fin_cases s <;> simp [μ]
  · simp [μ, Fin.sum_univ_two]
  · rw [subjectiveHorseValue_eq_horseValue]
  · rintro ⟨a, ha, b, hab⟩
    have h1 := hab true
    have h2 := hab false
    simp only [μ, u, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, mul_one,
      Bool.false_eq_true, mul_zero] at h1 h2
    linarith

end Gilboa.ChoquetUtility
