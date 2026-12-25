/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.WaldModel
import StrzaleckiResponseTimes.ChoiceTime

/-!
# Observed choices and response times in discrete time

Strzalecki, *Stochastic Choice Theory*, Sections 9.1-9.3 (pp. 120-125).

* `observedLaw`: the distribution `ρ^s` of the choice and the stopping time in the state `s`;
* `observedLaw_accuracy`: accuracy (Definition 9.4) in discrete time as an elementary conditional
  probability;
* `claim_9_2_exogenous`: with an exogenous stopping time the conditional choice probability at time
  `t` is the probability of the choice of an agent who is forced to choose at time `t`;
* `claim_9_1_forced_accuracy`: if the agent is forced to choose at time `t`, the expected utility of
  the choice, for example the probability of a correct choice, is nondecreasing in `t`;
* `claim_9_1_wald_accuracy`: in the Wald model choices at every time are correct with probability at
  least `e^k / (1 + e^k)`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter

variable {S M X : Type*} [MeasurableSpace S] [MeasurableSpace M] [MeasurableSpace X]

/-- The distribution `ρ^s` of the choice `χ_τ` and of the stopping time `τ` in the state `s`
(Strzalecki, p. 123). -/
noncomputable def observedLaw (κ : Kernel S (ℕ → M)) (χ : ℕ → S × (ℕ → M) → X)
    (τ : S × (ℕ → M) → WithTop ℕ) (s : S) : Measure (X × ℕ) :=
  (κ s).map fun m => (χ (τ (s, m)).untopA (s, m), (τ (s, m)).untopA)

/-- The option `x_s` that is correct in the state `s` (Strzalecki, p. 124): the unique maximiser
of the utility. -/
def IsCorrect {S X : Type*} (v : X → S → ℝ) (correct : S → X) : Prop :=
  ∀ s x, x ≠ correct s → v x s < v (correct s) s

/-- In the Wald model the correct option is the one that matches the state. -/
theorem isCorrect_matchUtility : IsCorrect matchUtility (fun s => s) := by
  intro s x hx
  have h : s ≠ x := fun h => hx h.symm
  simp only [matchUtility, h, ↓reduceIte]
  exact one_pos

theorem measurable_choice_at {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → X}
    (hF : ∀ n, Measurable (F n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => F (N ω) ω := by
  have : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact this.comp (hN.prodMk measurable_id)

/-- The probability under `ρ^s` of choosing `x` at time `t`. -/
theorem observedLaw_singleton [MeasurableSingletonClass X] (κ : Kernel S (ℕ → M))
    {χ : ℕ → S × (ℕ → M) → X} (hχ : ∀ t, Measurable (χ t)) {τ : S × (ℕ → M) → WithTop ℕ}
    (hτ : Measurable fun ω => (τ ω).untopA) {s : S} (hfin : ∀ᵐ m ∂(κ s), τ (s, m) ≠ ⊤) (x : X)
    (t : ℕ) : observedLaw κ χ τ s {(x, t)} = κ s {m | χ t (s, m) = x ∧ τ (s, m) = t} ∧
      timeLaw (observedLaw κ χ τ s) {t} = κ s {m | τ (s, m) = t} := by
  have hs : Measurable fun m : ℕ → M => (s, m) := measurable_prodMk_left
  have hm : Measurable fun m : ℕ → M => (χ (τ (s, m)).untopA (s, m), (τ (s, m)).untopA) :=
    ((measurable_choice_at hχ hτ).comp hs).prodMk (hτ.comp hs)
  have hiff : ∀ m, τ (s, m) ≠ ⊤ → ((τ (s, m)).untopA = t ↔ τ (s, m) = t) := by
    intro m hm
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hm
    rw [← hk]
    exact WithTop.coe_inj.symm
  constructor
  · rw [observedLaw, Measure.map_apply hm (measurableSet_singleton _)]
    refine measure_congr ?_
    filter_upwards [hfin] with m h
    refine propext ?_
    change (_, _) = (x, t) ↔ χ t (s, m) = x ∧ τ (s, m) = t
    rw [Prod.mk.injEq, hiff m h]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [(hiff m h).2 h2] at h1
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [(hiff m h).2 h2]
      exact h1
  · rw [timeLaw_apply _ (measurableSet_singleton t), observedLaw,
      Measure.map_apply hm (MeasurableSet.univ.prod (measurableSet_singleton _))]
    refine measure_congr ?_
    filter_upwards [hfin] with m h
    refine propext ?_
    change _ ∈ Set.univ ×ˢ {t} ↔ τ (s, m) = t
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact hiff m h

/-- **Definition 9.4 in discrete time** (Strzalecki, p. 124). If in the state `s` the agent stops at
time `t` with positive probability, accuracy is the probability of the correct choice conditional
on stopping at time `t`. -/
theorem observedLaw_accuracy [StandardBorelSpace X] [Nonempty X] (κ : Kernel S (ℕ → M))
    [IsFiniteKernel κ] {χ : ℕ → S × (ℕ → M) → X} (hχ : ∀ t, Measurable (χ t))
    {τ : S × (ℕ → M) → WithTop ℕ} (hτ : Measurable fun ω => (τ ω).untopA)
    [∀ s, IsFiniteMeasure (observedLaw κ χ τ s)] (correct : S → X) {s : S}
    (hfin : ∀ᵐ m ∂(κ s), τ (s, m) ≠ ⊤) {t : ℕ} (ht : κ s {m | τ (s, m) = t} ≠ 0) :
    accuracy (observedLaw κ χ τ) correct s t =
      (κ s).real {m | χ t (s, m) = correct s ∧ τ (s, m) = t} / (κ s).real {m | τ (s, m) = t} := by
  obtain ⟨h1, h2⟩ := observedLaw_singleton κ hχ hτ hfin (correct s) t
  have ht' : timeLaw (observedLaw κ χ τ s) {t} ≠ 0 := by rwa [h2]
  rw [accuracy, Measure.real, choiceAt_of_timeLaw_ne_zero _ ht', h1, h2, ENNReal.toReal_div]
  rfl

/-- **Exogenous stopping** (Strzalecki, p. 123). Let the stopping time `T` be independent of the
messages `m`, and let `c t` be the choice of an agent who is forced to choose at time `t`. Then the
conditional choice probabilities at time `t` are those of `c t`. -/
theorem claim_9_2_exogenous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [StandardBorelSpace X] [Nonempty X] {m : Ω → ℕ → M} {T : Ω → ℕ}
    (hm : Measurable m) (hT : Measurable T) (hind : IndepFun T m P) {c : ℕ → (ℕ → M) → X}
    (hc : ∀ t, Measurable (c t)) {t : ℕ}
    (ht : P (T ⁻¹' {t}) ≠ 0) (x : X) :
    choiceAt (P.map fun ω => (c (T ω) (m ω), T ω)) t {x} = P {ω | c t (m ω) = x} := by
  have h1 : Measurable fun ω => (c (T ω) (m ω), T ω) :=
    (measurable_choice_at (F := fun n ω => c n (m ω)) (fun n => (hc n).comp hm) hT).prodMk hT
  have h2 : timeLaw (P.map fun ω => (c (T ω) (m ω), T ω)) {t} = P (T ⁻¹' {t}) := by
    rw [timeLaw_apply _ (measurableSet_singleton t),
      Measure.map_apply h1 (MeasurableSet.univ.prod (measurableSet_singleton t))]
    congr 1
    ext ω; simp
  have h3 : (P.map fun ω => (c (T ω) (m ω), T ω)) {(x, t)} =
      P (T ⁻¹' {t}) * P {ω | c t (m ω) = x} := by
    rw [Measure.map_apply h1 (measurableSet_singleton _)]
    have h4 := hind.measure_inter_preimage_eq_mul {t} (c t ⁻¹' {x}) (measurableSet_singleton t)
      (hc t (measurableSet_singleton x))
    have h5 : (fun ω => (c (T ω) (m ω), T ω)) ⁻¹' {(x, t)} =
        T ⁻¹' {t} ∩ m ⁻¹' (c t ⁻¹' {x}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff]
      constructor
      · rintro ⟨h6, h7⟩; exact ⟨h7, h7 ▸ h6⟩
      · rintro ⟨h6, h7⟩; exact ⟨h6 ▸ h7, h6⟩
    rw [h5, h4]
    rfl
  rw [choiceAt_of_timeLaw_ne_zero _ (by rwa [h2]), h2, h3, mul_comm,
    ENNReal.mul_div_cancel_right ht (measure_ne_top _ _)]

/-- For a choice `ζ` that depends only on the history at time `t`, the conditional expected utility
and the utility of the choice have the same expectation on every event known at time `t`. -/
theorem setIntegral_condUtility [Finite X] [MeasurableSingletonClass X]
    {P : Measure (S × (ℕ → M))} [IsProbabilityMeasure P] {v : X → S → ℝ}
    (hv : ∀ x, Integrable (fun ω : S × (ℕ → M) => v x ω.1) P) {t : ℕ}
    {ζ : S × (ℕ → M) → X} (hζ : Measurable[messageFiltration S M t] ζ)
    {A : Set (S × (ℕ → M))} (hA : MeasurableSet[messageFiltration S M t] A) :
    IntegrableOn (fun ω => condUtility P v t (ζ ω) ω) A P ∧
      IntegrableOn (fun ω => v (ζ ω) ω.1) A P ∧
      ∫ ω in A, condUtility P v t (ζ ω) ω ∂P = ∫ ω in A, v (ζ ω) ω.1 ∂P := by
  classical
  have := Fintype.ofFinite X
  have hle := (messageFiltration S M).le t
  have hB : ∀ x, MeasurableSet[messageFiltration S M t] (ζ ⁻¹' {x}) := fun x =>
    hζ (measurableSet_singleton x)
  have hsum : ∀ F : X → S × (ℕ → M) → ℝ, (fun ω => F (ζ ω) ω) =
      fun ω => ∑ x, (ζ ⁻¹' {x}).indicator (F x) ω := by
    intro F
    funext ω
    rw [Finset.sum_eq_single (ζ ω)]
    · rw [Set.indicator_of_mem]; rfl
    · intro x _ hx
      have hx' : ω ∉ ζ ⁻¹' {x} := fun h => hx (h : ζ ω = x).symm
      exact Set.indicator_of_notMem hx' (F x)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUi : ∀ x, Integrable (condUtility P v t x) P := fun x => integrable_condExp
  have hi1 : ∀ x, IntegrableOn ((ζ ⁻¹' {x}).indicator (condUtility P v t x)) A P := fun x =>
    ((hUi x).indicator (hle _ (hB x))).integrableOn
  have hi2 : ∀ x, IntegrableOn ((ζ ⁻¹' {x}).indicator fun ω : S × (ℕ → M) => v x ω.1) A P :=
    fun x => ((hv x).indicator (hle _ (hB x))).integrableOn
  have e1 := hsum (condUtility P v t)
  have e2 := hsum fun x ω => v x ω.1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact integrable_finsetSum _ fun x _ => hi1 x
  · rw [e2]; exact integrable_finsetSum _ fun x _ => hi2 x
  · rw [e1, e2, integral_finsetSum _ fun x _ => hi1 x, integral_finsetSum _ fun x _ => hi2 x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_indicator (hle _ (hB x)), setIntegral_indicator (hle _ (hB x))]
    exact setIntegral_condExp hle (hv x) (hA.inter (hB x))

/-- **Speed-accuracy trade-off with forced stopping** (Strzalecki, pp. 120-121). If the agent is
forced to choose at time `t`, the expected utility of the optimal choice is nondecreasing in `t`,
for any state space, any messages and any finite menu. If the utility is one for the correct choice
and zero otherwise, this is the probability of a correct choice. -/
theorem claim_9_1_forced_accuracy [Finite X] [MeasurableSingletonClass X]
    {P : Measure (S × (ℕ → M))} [IsProbabilityMeasure P] {v : X → S → ℝ}
    (hv : ∀ x, Integrable (fun ω : S × (ℕ → M) => v x ω.1) P) {χ : ℕ → S × (ℕ → M) → X}
    (hχ : IsChoiceRule P v χ) : Monotone fun t => ∫ ω, v (χ t ω) ω.1 ∂P := by
  intro s t hst
  have h1 := setIntegral_condUtility hv
    ((hχ s).1.mono ((messageFiltration S M).mono hst) le_rfl) MeasurableSet.univ
  have h2 := setIntegral_condUtility hv (hχ t).1 MeasurableSet.univ
  simp only [Measure.restrict_univ, integrableOn_univ] at h1 h2
  change ∫ ω, v (χ s ω) ω.1 ∂P ≤ ∫ ω, v (χ t ω) ω.1 ∂P
  rw [← h1.2.2, ← h2.2.2]
  refine integral_mono_ae h1.1 h2.1 ?_
  filter_upwards [(hχ t).2] with ω hω
  exact hω _

/-- **Accuracy in the Wald model** (Strzalecki, pp. 121 and 125). Under the rule
`min {t : |L_t| ≥ k}` the choices made at any time `t` are correct with probability at least
`e^k / (1 + e^k)`, for early and for late choices alike. (In discrete time the log odds can jump
over the boundary, so that the exact probability may depend on `t`.) -/
theorem claim_9_1_wald_accuracy (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {χ : ℕ → Bool × (ℕ → ℝ) → Bool} (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) (k : ℝ)
    (t : ℕ) :
    Real.exp k / (1 + Real.exp k) * (waldLaw η hσ p).real
        {ω | firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω = t} ≤
      (waldLaw η hσ p).real {ω | χ t ω = ω.1 ∧
        firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω = t} := by
  have : IsProbabilityMeasure (waldLaw η hσ p) :=
    isProbabilityMeasure_iidLaw (normalPair η hσ) h0.le h1.le
  set τ := firstTime fun (t : ℕ) (ω : Bool × (ℕ → ℝ)) => k ≤ |waldLogOdds η σ p t ω| with hτ
  have hst : IsStoppingTime (messageFiltration Bool ℝ) τ := by
    refine isStoppingTime_firstTime fun n => ?_
    have h2 : (fun ω => waldLogOdds η σ p n ω) = fun ω => Real.log
        (belief (normalPair η hσ) p n ω / (1 - belief (normalPair η hσ) p n ω)) :=
      funext fun ω => (logOdds_eq η hσ h0 h1 n ω).symm
    have h3 : Measurable fun q : ℝ => |Real.log (q / (1 - q))| := by fun_prop
    have h4 := (h3.comp (measurable_belief_filtration (normalPair η hσ) p n))
      (measurableSet_Ici (a := k))
    have h5 : {ω | k ≤ |waldLogOdds η σ p n ω|} =
        ((fun q : ℝ => |Real.log (q / (1 - q))|) ∘ belief (normalPair η hσ) p n) ⁻¹'
          Set.Ici k := by
      ext ω
      change k ≤ |waldLogOdds η σ p n ω| ↔ _
      rw [← logOdds_eq η hσ h0 h1]
      rfl
    rw [h5]
    exact h4
  have hA : MeasurableSet[messageFiltration Bool ℝ t] {ω | τ ω = (t : WithTop ℕ)} :=
    hst.measurableSet_eq t
  have hA' : MeasurableSet {ω | τ ω = (t : WithTop ℕ)} := (messageFiltration Bool ℝ).le t _ hA
  have hv : ∀ x, Integrable (fun ω : Bool × (ℕ → ℝ) => matchUtility x ω.1) (waldLaw η hσ p) :=
    fun x => integrable_of_bounded_iidLaw _ h0.le h1.le
      ((measurable_of_countable (matchUtility x)).comp measurable_fst) (C := 1) fun ω => by
        unfold matchUtility; split_ifs <;> simp
  obtain ⟨hi1, hi2, he⟩ := setIntegral_condUtility hv (hχ t).1 hA
  have hχm : Measurable (χ t) := (hχ t).1.mono ((messageFiltration Bool ℝ).le t) le_rfl
  have hC : MeasurableSet {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} :=
    measurableSet_eq_fun hχm measurable_fst
  have e1 : ∫ ω in {ω | τ ω = (t : WithTop ℕ)}, matchUtility (χ t ω) ω.1 ∂(waldLaw η hσ p) =
      (waldLaw η hσ p).real {ω | χ t ω = ω.1 ∧ τ ω = t} := by
    have h2 : (fun ω : Bool × (ℕ → ℝ) => matchUtility (χ t ω) ω.1) =
        {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1}.indicator fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : χ t ω = ω.1
      · rw [Set.indicator_of_mem (show ω ∈ {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} from h)]
        simp only [matchUtility, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} from h)]
        have h' : ω.1 ≠ χ t ω := fun h2 => h h2.symm
        simp only [matchUtility, h', ↓reduceIte]
    rw [h2, setIntegral_indicator hC, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rfl
  have e2 : ∫ _ω in {ω | τ ω = (t : WithTop ℕ)}, Real.exp k / (1 + Real.exp k)
      ∂(waldLaw η hσ p) = Real.exp k / (1 + Real.exp k) *
        (waldLaw η hσ p).real {ω | τ ω = (t : WithTop ℕ)} := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← e1, ← he, ← e2]
  refine setIntegral_mono_on_ae (integrable_const _).integrableOn hi1 hA' ?_
  filter_upwards [condUtility_choice (normalPair η hσ) h0.le h1.le hχ] with ω h2 h3
  unfold waldLaw
  rw [h2 t]
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have hb2 := sub_pos.2 hb.2
  have h4 : k ≤ |waldLogOdds η σ p t ω| := ((firstTime_eq_iff _ ω t).1 h3).1
  rw [← logOdds_eq η hσ h0 h1] at h4
  have h5 := (abs_logOdds_ge_iff hb.1 hb.2 (Real.exp_pos (-k))).1 (by
    rw [Real.log_exp, neg_neg]; exact h4)
  have hk := Real.exp_pos k
  have h6 : ∀ q : ℝ, 1 - q ≤ Real.exp (-k) * q → Real.exp k / (1 + Real.exp k) ≤ q := by
    intro q hq
    rw [Real.exp_neg] at hq
    have h7 := mul_le_mul_of_nonneg_left hq hk.le
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at h7
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold stopValue
  rcases h5 with h5 | h5
  · exact (h6 _ h5).trans (le_max_left _ _)
  · refine (h6 _ ?_).trans (le_max_right _ _)
    rw [sub_sub_cancel]
    exact h5

end Strzalecki.ResponseTimes
