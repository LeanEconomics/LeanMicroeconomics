/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.ExpectedSufficiency
import StrzaleckiStochasticRisk.AdditiveExpectedUtility
import StrzaleckiStochasticRisk.ParameterDifference
import StrzaleckiStochasticRisk.StochasticDominance

/-!
# Stochastic risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). For a parametric family `u θ` of
Bernoulli utilities, such as CARA or CRRA, there are two ways to make the choice between two
lotteries random: a shock to the parameter `θ` (`paramREU`), or independent shocks to the values of
the lotteries (`paramAREU`).

* If `q` strictly dominates `p`, then `p` is never chosen in the first model; in the second model it
  is chosen with positive probability, which is close to `1/2` if `q` is only slightly better.
* If `p` is a mean-preserving spread of `q`, the probability of choosing `p` decreases in `θ` in the
  first model. In the second model with full support it is eventually increasing in `θ` if all
  prizes with different probabilities are nonnegative (CARA) or at least `1` (CRRA), as in the
  results that the book cites. Without this assumption it is eventually strictly decreasing, so the
  statement on p. 59 is not true in general (`claim_4_6_areu_cara_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

variable {S : Set ℝ}

/-- **The choice probability with a random parameter** (Strzalecki, p. 58): the probability that
`p` is at least as good as `q` for the utility `u (θ + e)`, where `e` has law `μ`. -/
noncomputable def paramREU (μ : Measure ℝ) (u : ℝ → ℝ → ℝ) (θ : ℝ) (p q : Lottery S) : ℝ :=
  μ.real {e | EU (fun z : S => u (θ + e) z) q ≤ EU (fun z : S => u (θ + e) z) p}

/-- **The choice probability with i.i.d. shocks to the values of the lotteries** (Strzalecki,
p. 58), for shocks with law `ν`. -/
noncomputable def paramAREU (ν : Measure ℝ) (u : ℝ → ℝ → ℝ) (θ : ℝ) (p q : Lottery S) : ℝ :=
  gap ν (EU (fun z : S => u θ z) p - EU (fun z : S => u θ z) q)

/-- `paramREU` is the choice probability of the random expected utility with the utility
`u (θ + e)`. -/
theorem paramREU_eq {μ : Measure ℝ} {u : ℝ → ℝ → ℝ} {θ : ℝ} {ρ : SCF (Lottery S)}
    (h : REURep μ (fun e => EU fun z : S => u (θ + e) z) ρ) {p q : Lottery S} (hpq : p ≠ q) :
    ρ.binary p q = paramREU μ u θ p q := by
  classical
  rw [ρ.binary_of_ne hpq, h.ru.prob_eq _ p (by simp), paramREU]
  congr 1
  ext e
  simp [argmaxEvent]

/-- `paramAREU` is the choice probability of the i.i.d. AREU with the utility `u θ`. -/
theorem paramAREU_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → Lottery S → ℝ}
    {ν : Measure ℝ} {u : ℝ → ℝ → ℝ} {θ : ℝ} {ρ : SCF (Lottery S)}
    (h : IIDAREURep P (fun z : S => u θ z) ε ν ρ) (p q : Lottery S) :
    ρ.binary p q = paramAREU ν u θ p q :=
  h.binary_eq p q

theorem reu_exists_of_countable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ → ℝ → ℝ} (hu : ∀ z, Measurable fun θ => u θ z)
    (h : ∀ p q : Lottery S, p ≠ q →
      {θ | EU (fun z : S => u θ z) p = EU (fun z : S => u θ z) q}.Countable) (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => u (θ + e) z) ρ := by
  refine exists_reuRep μ (v := fun e (z : S) => u (θ + e) z)
    (measurable_pi_iff.2 fun z => (hu z).comp (measurable_const_add θ)) fun p q hpq => ?_
  have h1 := (h p q hpq).preimage (add_right_injective θ)
  exact measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero μ)

/-- **CARA with a random coefficient of risk aversion is a random expected utility** if the law of
the shock has no atoms (Strzalecki, p. 58). -/
theorem claim_4_6_cara_reu {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => cara (θ + e) z) ρ :=
  reu_exists_of_countable measurable_cara (fun _ _ h => cara_countable_ties h) θ

/-- **CRRA with a random coefficient of risk aversion is a random expected utility** if the law of
the shock has no atoms (Strzalecki, p. 58). -/
theorem claim_4_6_crra_reu (hS : S ⊆ Set.Ioi 0) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => crra (θ + e) z) ρ :=
  reu_exists_of_countable measurable_crra (fun _ _ h => crra_countable_ties hS h) θ

theorem strictMono_cara_prize (θ : ℝ) : StrictMono fun z : S => cara θ z :=
  fun _ _ h => strictMono_cara θ h

/-! ### First-order stochastic dominance -/

/-- **A strictly dominated lottery is never chosen if only the parameter is random** (Strzalecki,
p. 58): all utilities are increasing. -/
theorem claim_4_6_dominated_reu (μ : Measure ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ) {p q : Lottery S} (hpq : p ≠ q)
    (h : FOSD q p) : paramREU μ u θ p q = 0 := by
  have e : {e | EU (fun z : S => u (θ + e) z) q ≤ EU (fun z : S => u (θ + e) z) p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun e he =>
      absurd (h.EU_lt hpq.symm (hu (θ + e))) (not_lt.2 he)
  rw [paramREU, e, measureReal_empty]

/-- **A strictly dominated lottery is chosen with positive probability if the shocks to the values
have full support** (Strzalecki, p. 58), but with probability less than `1/2`. -/
theorem claim_4_6_dominated_areu (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] {u : ℝ → ℝ → ℝ} (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ)
    {p q : Lottery S} (hpq : p ≠ q) (h : FOSD q p) :
    0 < paramAREU ν u θ p q ∧ paramAREU ν u θ p q < 1 / 2 := by
  refine ⟨gap_pos ν _, ?_⟩
  rw [← gap_zero ν]
  exact gap_strictMono ν (sub_neg.2 (h.EU_lt hpq.symm (hu θ)))

/-- **The two models differ most if `q` is just a little bit better than `p`** (Strzalecki,
pp. 58-59): let `q` strictly dominate `p` and take the mixtures `a q + (1-a) p`. They dominate `p`
strictly, so `p` is never chosen if the parameter is random; with i.i.d. shocks to the values the
probability of choosing `p` tends to `1/2` as `a` tends to zero. -/
theorem claim_4_6_slightly_better (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {u : ℝ → ℝ → ℝ} (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ)
    {p q : Lottery S} (hpq : p ≠ q) (h : FOSD q p) :
    (∀ a : unitInterval, 0 < (a : ℝ) → FOSD (mix a q p) p ∧ mix a q p ≠ p ∧
      paramREU μ u θ p (mix a q p) = 0) ∧
    Filter.Tendsto (fun a : unitInterval => paramAREU ν u θ p (mix a q p)) (nhds 0)
      (nhds (1 / 2)) := by
  constructor
  · intro a ha
    have h1 : FOSD (mix a q p) p := fun f hf => by
      rw [EU_mix]
      have := mul_le_mul_of_nonneg_left (h f hf) ha.le
      linarith
    have h2 : mix a q p ≠ p := fun e => hpq (mix_left_injective ha (by rw [e, mix_self])).symm
    exact ⟨h1, h2, claim_4_6_dominated_reu μ hu θ h2.symm h1⟩
  · have hc : Continuous fun a : unitInterval => paramAREU ν u θ p (mix a q p) := by
      unfold paramAREU
      refine (continuous_gap ν).comp ?_
      simp only [EU_mix]
      fun_prop
    have h1 := hc.tendsto 0
    have e : paramAREU ν u θ p (mix 0 q p) = 1 / 2 := by
      rw [paramAREU, EU_mix, ← gap_zero ν]
      congr 1
      simp
    rwa [e] at h1

/-! ### Mean-preserving spreads: a random parameter -/

theorem paramREU_spread {μ : Measure ℝ} {u : ℝ → ℝ → ℝ} {p q : Lottery S}
    (h : ∀ θ, EU (fun z : S => u θ z) q ≤ EU (fun z : S => u θ z) p ↔ θ ≤ 0) (θ : ℝ) :
    paramREU μ u θ p q = μ.real (Set.Iic (-θ)) := by
  rw [paramREU]
  congr 1
  ext e
  rw [Set.mem_ofPred_eq, h, Set.mem_Iic]
  constructor <;> intro h <;> linarith

theorem antitone_lower_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (fun θ : ℝ => μ.real (Set.Iic (-θ))) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ : ℝ => μ.real (Set.Iic (-θ))) ∧
        ∀ θ : ℝ, 0 < μ.real (Set.Iic (-θ))) := by
  refine ⟨fun s t h => measureReal_mono (Set.Iic_subset_Iic.2 (neg_le_neg h)), fun _ => ⟨?_, ?_⟩⟩
  · intro s t h
    have h1 : 0 < μ.real (Set.Ioo (-t) (-s)) :=
      ENNReal.toReal_pos (isOpen_Ioo.measure_pos μ (Set.nonempty_Ioo.2 (neg_lt_neg h))).ne'
        (measure_ne_top _ _)
    have h2 : μ.real (Set.Iic (-t)) + μ.real (Set.Ioo (-t) (-s)) ≤ μ.real (Set.Iic (-s)) := by
      have hd : Disjoint (Set.Iic (-t)) (Set.Ioo (-t) (-s)) :=
        Set.disjoint_left.2 fun x (hx : x ≤ -t) hx' => not_lt.2 hx hx'.1
      rw [← measureReal_union hd measurableSet_Ioo]
      refine measureReal_mono (Set.union_subset (Set.Iic_subset_Iic.2 (neg_le_neg h.le)) ?_)
      exact fun x hx => hx.2.le
    simp only
    linarith
  · intro θ
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    exact lt_of_lt_of_le (isOpen_Iio.measure_pos μ ⟨-θ - 1, by simp⟩)
      (measure_mono Set.Iio_subset_Iic_self)

/-- **With a random CARA coefficient, a mean-preserving spread is chosen with a probability that
decreases in risk aversion** (Strzalecki, p. 59 and footnote 12): it is the probability of a
risk-loving or risk-neutral coefficient, `P(θ + e ≤ 0)`. With full support it is positive and
strictly decreasing. -/
theorem claim_4_6_cara_reu_decreasing (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : Lottery S}
    (h : ConcaveOrder q p) (hpq : p ≠ q) :
    (∀ θ, paramREU μ cara θ p q = μ.real (Set.Iic (-θ))) ∧
      Antitone (fun θ => paramREU μ cara θ p q) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ => paramREU μ cara θ p q) ∧
        ∀ θ, 0 < paramREU μ cara θ p q) := by
  have e : ∀ θ, paramREU μ cara θ p q = μ.real (Set.Iic (-θ)) :=
    paramREU_spread (cara_spread_iff h hpq)
  simp only [e]
  exact ⟨fun _ => trivial, antitone_lower_tail μ⟩

/-- **With a random CRRA coefficient, a mean-preserving spread is chosen with a probability that
decreases in risk aversion** (Strzalecki, p. 59 and footnote 12). -/
theorem claim_4_6_crra_reu_decreasing (hS : S ⊆ Set.Ioi 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    (∀ θ, paramREU μ crra θ p q = μ.real (Set.Iic (-θ))) ∧
      Antitone (fun θ => paramREU μ crra θ p q) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ => paramREU μ crra θ p q) ∧
        ∀ θ, 0 < paramREU μ crra θ p q) := by
  have e : ∀ θ, paramREU μ crra θ p q = μ.real (Set.Iic (-θ)) :=
    paramREU_spread (crra_spread_iff hS h hpq)
  simp only [e]
  exact ⟨fun _ => trivial, antitone_lower_tail μ⟩

/-- The lottery that pays `x` or `y` with probability `1/2`, compared with its mean `m`. -/
theorem half_spread {x y m : S} (hxm : (x : ℝ) < m) (hm : (m : ℝ) = (x + y) / 2) :
    ConcaveOrder (pointMass m) (mix CE.StochasticChoice.half (pointMass x) (pointMass y)) ∧
      mix CE.StochasticChoice.half (pointMass x) (pointMass y) ≠ pointMass m ∧
      (mix CE.StochasticChoice.half (pointMass x) (pointMass y)).weights x ≠
        (pointMass m).weights x := by
  classical
  have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  have h1 : (pointMass m).weights x = 0 := by
    rw [pointMass_weights]
    simp [Subtype.ext_iff, hxm.ne']
  have h2 : (mix CE.StochasticChoice.half (pointMass x) (pointMass y)).weights x ≠
      (pointMass m).weights x := by
    rw [h1, mix_weights, hc]
    have h3 : (pointMass x).weights x = 1 := by simp [pointMass_weights]
    have h4 : 0 ≤ (pointMass y).weights x := (pointMass y).nonneg x
    rw [h3]
    intro h5
    linarith
  refine ⟨claim_4_1_spread_instance (a := 1 / 2) (by norm_num) (by norm_num) ?_,
    fun e => h2 (by rw [e]), h2⟩
  rw [hm]
  ring

theorem uniformShock_nullSingletonClass : NullSingletonClass uniformShock :=
  ⟨fun x => uniformShock_facts.2.1 (measure_singleton x)⟩

/-- **A random expected utility that is monotone in both orders** (Strzalecki, p. 58, Table 4.1,
rows 4 and 5): CARA with a coefficient that is uniformly distributed on `[1, 2]`. -/
theorem claim_4_6_monotone_instance (S : Set ℝ) : ∃ ρ : SCF (Lottery S), HasREU ρ ∧
    ∀ p q, p ≠ q → (FOSD p q ∨ ConcaveOrder p q) → ρ.binary p q = 1 := by
  obtain ⟨h1, -, h3⟩ := uniformShock_facts
  have := uniformShock_nullSingletonClass
  obtain ⟨ρ, h⟩ := claim_4_6_cara_reu (S := S) (μ := uniformShock) 1
  refine ⟨ρ, h.hasREU, fun p q hpq hd => ?_⟩
  have h4 : ρ.binary q p = 0 := by
    rw [paramREU_eq h hpq.symm]
    rcases hd with hd | hd
    · exact claim_4_6_dominated_reu _ strictMono_cara_prize 1 hpq.symm hd
    · rw [(claim_4_6_cara_reu_decreasing uniformShock hd hpq.symm).1 1]
      have h5 : uniformShock (Set.Iic (-1)) = 0 := by
        refine measure_mono_null ?_ ((prob_compl_eq_zero_iff measurableSet_Icc).2 h3)
        intro x (hx : x ≤ -1) hx'
        linarith [hx'.1]
      rw [measureReal_def, h5, ENNReal.toReal_zero]
  linarith [ρ.binary_add p q]

/-- **Row 5 of Table 4.1 needs concave utilities** (Strzalecki, p. 58): the definition of random
expected utility allows risk-loving utilities. With a CARA coefficient that is uniformly
distributed on `[-2, -1]`, the sure payoff `-1` is never chosen over an equal chance of `-2` and
`0`. -/
theorem claim_4_6_cv_printed_false : ∃ (ρ : SCF (Lottery (Set.univ : Set ℝ)))
    (p q : Lottery (Set.univ : Set ℝ)), HasREU ρ ∧ ConcaveOrder p q ∧ p ≠ q ∧
      ρ.binary p q = 0 := by
  obtain ⟨h1, -, h3⟩ := uniformShock_facts
  have := uniformShock_nullSingletonClass
  obtain ⟨ρ, h⟩ := claim_4_6_cara_reu (S := (Set.univ : Set ℝ)) (μ := uniformShock) (-2)
  obtain ⟨h4, h5, -⟩ := half_spread (x := (⟨-2, trivial⟩ : (Set.univ : Set ℝ)))
    (y := ⟨0, trivial⟩) (m := ⟨-1, trivial⟩) (by norm_num) (by norm_num)
  refine ⟨ρ, _, _, h.hasREU, h4, h5.symm, ?_⟩
  have h6 := paramREU_eq h h5
  rw [(claim_4_6_cara_reu_decreasing uniformShock h4 h5).1] at h6
  have h7 : uniformShock (Set.Iic (-(-2))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← h3]
    refine measure_mono fun x hx => ?_
    change x ≤ -(-2)
    linarith [hx.2]
  rw [measureReal_def, h7, ENNReal.toReal_one] at h6
  linarith [ρ.binary_add (pointMass (⟨-1, trivial⟩ : (Set.univ : Set ℝ)))
    (mix CE.StochasticChoice.half (pointMass ⟨-2, trivial⟩) (pointMass ⟨0, trivial⟩))]

/-! ### Mean-preserving spreads: shocks to the values -/

/-- **With i.i.d. shocks to the CARA values, the probability of choosing a mean-preserving spread is
eventually increasing in risk aversion** (Strzalecki, p. 59), if the lotteries differ only at
nonnegative prizes; if they differ at a negative prize, it is eventually strictly decreasing. -/
theorem claim_4_6_cara_areu (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 0 ≤ (z : ℝ)) →
      ∃ T, StrictMonoOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 0) →
      ∃ T, StrictAntiOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := cara_difference_statics h hpq
  exact ⟨fun h3 => (h1 h3).imp fun T hT => (gap_strictMono ν).comp_strictMonoOn hT,
    fun h3 => (h2 h3).imp fun T hT => (gap_strictMono ν).comp_strictAntiOn hT⟩

/-- **With i.i.d. shocks to the CRRA values, the probability of choosing a mean-preserving spread is
eventually increasing in risk aversion** (Strzalecki, p. 59), if the lotteries differ only at prizes
that are at least `1`; if they differ at a prize below `1`, it is eventually strictly
decreasing. -/
theorem claim_4_6_crra_areu (hS : S ⊆ Set.Ioi 0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 1 ≤ (z : ℝ)) →
      ∃ T, StrictMonoOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 1) →
      ∃ T, StrictAntiOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := crra_difference_statics hS h hpq
  exact ⟨fun h3 => (h1 h3).imp fun T hT => (gap_strictMono ν).comp_strictMonoOn hT,
    fun h3 => (h2 h3).imp fun T hT => (gap_strictMono ν).comp_strictAntiOn hT⟩

theorem not_monotoneOn_of_strictAntiOn {f : ℝ → ℝ} {T : ℝ} (h : StrictAntiOn f (Set.Ici T)) :
    ¬ ∃ T', MonotoneOn f (Set.Ici T') := by
  rintro ⟨T', h'⟩
  have h1 : max T T' < max T T' + 1 := lt_add_one _
  have h2 := h (le_max_left T T') ((le_max_left T T').trans h1.le) h1
  exact absurd (h' (le_max_right T T') ((le_max_right T T').trans h1.le) h1.le) (not_le.2 h2)

/-- **The statement on p. 59 of Strzalecki is not true for negative payoffs**: with CARA utilities
and i.i.d. shocks with full support, `θ ↦ ρ_θ(p, q)` need not be increasing above some level of
risk aversion. For `q` the sure payoff `-1` and `p` an equal chance of `-2` and `0`, it is
eventually strictly decreasing. -/
theorem claim_4_6_areu_cara_printed_false : ∃ (ν : Measure ℝ) (p q : Lottery (Set.univ : Set ℝ)),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictAntiOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
      ¬ ∃ T, MonotoneOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T) := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5, h6⟩ := half_spread (x := (⟨-2, trivial⟩ : (Set.univ : Set ℝ)))
    (y := ⟨0, trivial⟩) (m := ⟨-1, trivial⟩) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := (claim_4_6_cara_areu ν h4 h5).2 ⟨_, h6, by norm_num⟩
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, ⟨T, hT⟩, not_monotoneOn_of_strictAntiOn hT⟩

/-- **The statement on p. 59 of Strzalecki is not true for CRRA and payoffs below one**: take the
sure payoff `1/2` and an equal chance of `1/4` and `3/4`. Since the CRRA ranking does not depend on
the unit of money, but the utility differences do, the condition is on the unit of money. -/
theorem claim_4_6_areu_crra_printed_false : ∃ (ν : Measure ℝ) (p q : Lottery (Set.Ioi (0 : ℝ))),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictAntiOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) ∧
      ¬ ∃ T, MonotoneOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T) := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5, h6⟩ := half_spread (x := (⟨1 / 4, by norm_num⟩ : Set.Ioi (0 : ℝ)))
    (y := ⟨3 / 4, by norm_num⟩) (m := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := (claim_4_6_crra_areu subset_rfl ν h4 h5).2 ⟨_, h6, by norm_num⟩
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, ⟨T, hT⟩, not_monotoneOn_of_strictAntiOn hT⟩

/-- **The statement on p. 59 of Strzalecki is true in an instance**: for the sure payoff `2` and an
equal chance of `1` and `3`, with CARA or CRRA utilities, the probability of choosing the spread is
eventually strictly increasing in risk aversion. -/
theorem claim_4_6_areu_increasing_instance : ∃ (ν : Measure ℝ) (p q : Lottery (Set.Ioi (0 : ℝ))),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictMonoOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
      ∃ T, StrictMonoOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T) := by
  classical
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  let x : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let m : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let y : Set.Ioi (0 : ℝ) := ⟨3, by norm_num⟩
  have hx : (x : ℝ) = 1 := rfl
  have hm : (m : ℝ) = 2 := rfl
  have hy : (y : ℝ) = 3 := rfl
  obtain ⟨h4, h5, -⟩ := half_spread (x := x) (y := y) (m := m) (by rw [hx, hm]; norm_num)
    (by rw [hx, hm, hy]; norm_num)
  have h6 : ∀ z : Set.Ioi (0 : ℝ), (mix CE.StochasticChoice.half (pointMass x)
      (pointMass y)).weights z ≠ (pointMass m).weights z → 1 ≤ (z : ℝ) := by
    intro z hz
    by_contra hn
    refine hz ?_
    have h7 : ∀ w : Set.Ioi (0 : ℝ), 1 ≤ (w : ℝ) → (pointMass w).weights z = 0 := by
      intro w hw
      have hne : z ≠ w := fun e => hn (e ▸ hw)
      simp [pointMass_weights, hne.symm]
    rw [mix_weights, h7 x hx.ge, h7 y (by rw [hy]; norm_num), h7 m (by rw [hm]; norm_num)]
    ring
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, (claim_4_6_cara_areu ν h4 h5).1 fun z _ => z.2.le,
    (claim_4_6_crra_areu subset_rfl ν h4 h5).1 h6⟩

end Strzalecki.StochasticRisk
