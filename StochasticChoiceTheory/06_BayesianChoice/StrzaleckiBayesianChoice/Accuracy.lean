/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.Obedience

/-!
# Accurate choice

Strzalecki, *Stochastic Choice Theory*, Section 5.2.1 (pp. 69-71): Axioms 5.7 and 5.8, the
inequalities (5.2) and (5.3), and Proposition 5.9 (Rambachan). States and actions are `0` and `1`,
and `r s x = ρ(x|s)`.

* Condition (5.2) allows the utility zero, for which every choice is optimal, so that the
  representation has no content (`proposition_5_9_printed_false`). We also ask that the agent is not
  indifferent in both states (`MatchesState`).
* The strict inequality in (5.3) needs that ties are broken in favor of the action `1`
  (`equation_5_3_strict`); in general both inequalities are weak (`equation_5_3`,
  `equation_5_3_printed_false`).
* The conditional probabilities in Axiom 5.8 are only used where the action has positive
  probability. For finitely many values of `ξ` and actions that are always taken with positive
  probability this is the printed condition with a minimum and a maximum (`axiom_5_8_min_max`).
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- **Axiom 5.7** (Strzalecki, p. 69): accuracy. The action `1` is at least as likely in the state
`1` as in the state `0`. -/
def Accurate (r : Fin 2 → Fin 2 → ℝ) : Prop := r 0 1 ≤ r 1 1

/-- **An equivalent form of accuracy** (Strzalecki, p. 69): `P(s = 1|x = 1) ≥ P(s = 1|x = 0)`, for a
prior with full support and if both actions are taken with positive probability. The conditional
probability of the state `1` is also the conditional expectation of the state. -/
theorem claim_5_2_accurate_iff {p : Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ}
    (hp0 : ∀ s, 0 < p s) (hr : IsExperiment r) (h1 : 0 < messageProb p r 1)
    (h0 : 0 < messageProb p r 0) :
    Accurate r ↔ posterior p r 0 1 ≤ posterior p r 1 1 := by
  have e0 := (hr 0).2
  have e1 := (hr 1).2
  rw [posterior, posterior, ite_eq_right h1.ne', ite_eq_right h0.ne', div_le_div_iff₀ h0 h1]
  rw [Fin.sum_univ_two] at e0 e1
  simp only [messageProb, Fin.sum_univ_two, Accurate]
  have h2 : r 0 0 = 1 - r 0 1 := by linarith
  have h3 : r 1 0 = 1 - r 1 1 := by linarith
  rw [h2, h3]
  have h4 : 0 < p 1 * p 0 := mul_pos (hp0 1) (hp0 0)
  have h5 : p 1 * r 1 1 * (p 0 * (1 - r 0 1) + p 1 * (1 - r 1 1)) -
      p 1 * (1 - r 1 1) * (p 0 * r 0 1 + p 1 * r 1 1) = p 1 * p 0 * (r 1 1 - r 0 1) := by ring
  constructor
  · intro h
    have := mul_nonneg h4.le (sub_nonneg.2 h)
    linarith
  · intro h
    have h6 : 0 ≤ p 1 * p 0 * (r 1 1 - r 0 1) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h6 h4)

/-! ### Utilities that want to match the state -/

/-- **Condition (5.2)** as printed (Strzalecki, p. 70). -/
def WeaklyMatchesState (v : Fin 2 → Fin 2 → ℝ) : Prop := v 0 1 ≤ v 1 1 ∧ v 1 0 ≤ v 0 0

/-- **Condition (5.2)**, corrected (Strzalecki, p. 70): the agent wants to match the state with the
action, and is not indifferent in both states. -/
def MatchesState (v : Fin 2 → Fin 2 → ℝ) : Prop :=
  WeaklyMatchesState v ∧ (v 0 1 < v 1 1 ∨ v 1 0 < v 0 0)

/-- The threshold of a utility that wants to match the state. -/
noncomputable def matchThreshold (v : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (v 0 0 - v 1 0) / ((v 0 0 - v 1 0) + (v 1 1 - v 0 1))

theorem MatchesState.pos {v : Fin 2 → Fin 2 → ℝ} (h : MatchesState v) :
    0 < (v 0 0 - v 1 0) + (v 1 1 - v 0 1) := by
  obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := h <;> linarith

/-- **There is a threshold `t` in `[0, 1]`** (Strzalecki, p. 70): action `1` is optimal if and only
if the probability of the state `1` is at least `t`, and action `0` if and only if it is at
most `t`. -/
theorem claim_5_2_threshold {v : Fin 2 → Fin 2 → ℝ} (h : MatchesState v) :
    matchThreshold v ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q ∈ beliefSet (Fin 2),
      (expectedUtility v q 0 ≤ expectedUtility v q 1 ↔ matchThreshold v ≤ q 1) ∧
        (expectedUtility v q 1 ≤ expectedUtility v q 0 ↔ q 1 ≤ matchThreshold v) := by
  have hD := h.pos
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith)⟩, fun q hq => ?_⟩
  have h3 := hq.2
  rw [Fin.sum_univ_two] at h3
  have h4 : expectedUtility v q 1 - expectedUtility v q 0 =
      q 1 * ((v 0 0 - v 1 0) + (v 1 1 - v 0 1)) - (v 0 0 - v 1 0) := by
    simp only [expectedUtility, Fin.sum_univ_two]
    have h5 : q 0 = 1 - q 1 := by linarith
    rw [h5]
    ring
  rw [matchThreshold, div_le_iff₀ hD, le_div_iff₀ hD]
  constructor <;> constructor <;> intro h6 <;> linarith

/-- The utility with threshold `t` that is used for the sufficiency part. -/
def thresholdUtility (t : ℝ) (x s : Fin 2) : ℝ := if x = 1 then (if s = 1 then 1 - t else -t) else 0

theorem matchesState_thresholdUtility {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MatchesState (thresholdUtility t) ∧ matchThreshold (thresholdUtility t) = t := by
  have h1 := ht.1
  have h2 := ht.2
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa [thresholdUtility] using h2
  · simpa [thresholdUtility] using h1
  · rcases h1.eq_or_lt with h | h
    · left
      simp [thresholdUtility, ← h]
    · right
      simpa [thresholdUtility] using h
  · simp [matchThreshold, thresholdUtility]

/-- **Obedience is a threshold condition** (Strzalecki, p. 70): for a utility that wants to match
the state it says that `P(s = 1|x = 1) ≥ t ≥ P(s = 1|x = 0)`, wherever these are defined. -/
theorem claim_5_2_obedience_iff {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r) {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v) :
    Obedience p v Finset.univ r ↔
      (0 < messageProb p r 1 → matchThreshold v ≤ posterior p r 1 1) ∧
        (0 < messageProb p r 0 → posterior p r 0 1 ≤ matchThreshold v) := by
  have hq : ∀ x, posterior p r x ∈ beliefSet (Fin 2) := fun x =>
    posterior_mem hp fun s => (hr s).1 x
  constructor
  · intro h
    exact ⟨fun h1 => ((claim_5_2_threshold hv).2 _ (hq 1)).1.1
        (h 1 (Finset.mem_univ _) h1 0 (Finset.mem_univ _)),
      fun h1 => ((claim_5_2_threshold hv).2 _ (hq 0)).2.1
        (h 0 (Finset.mem_univ _) h1 1 (Finset.mem_univ _))⟩
  · rintro ⟨h1, h0⟩
    refine fun x _ => (Fin.forall_fin_two (p := fun x => 0 < messageProb p r x →
      ∀ y ∈ Finset.univ, expectedUtility v (posterior p r x) y ≤
        expectedUtility v (posterior p r x) x)).2 ⟨fun h2 y _ => ?_, fun h2 y _ => ?_⟩ x
    · have h3 := ((claim_5_2_threshold hv).2 _ (hq 0)).2.2 (h0 h2)
      fin_cases y
      · exact le_rfl
      · exact h3
    · have h3 := ((claim_5_2_threshold hv).2 _ (hq 1)).1.2 (h1 h2)
      fin_cases y
      · exact h3
      · exact le_rfl

/-! ### The inequalities (5.3) -/

/-- **Inequality (5.3)**, corrected (Strzalecki, p. 70): in every Bayes representation with a
utility that wants to match the state, `P(s = 1|x = 1) ≥ t ≥ P(s = 1|x = 0)`. The messages
are arbitrary. -/
theorem equation_5_3 {M : Type*} [MeasurableSpace M] {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    {β : Kernel (Fin 2) M} {q : Kernel M (Fin 2)} {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v)
    {σ : M → Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r)
    (h : BayesMenuRep (finiteLaw p) β q v Finset.univ σ r) :
    (0 < messageProb p r 1 → matchThreshold v ≤ posterior p r 1 1) ∧
      (0 < messageProb p r 0 → posterior p r 0 1 ≤ matchThreshold v) :=
  (claim_5_2_obedience_iff hp hr hv).1 (h.obedience hp)

/-- **Inequality (5.3) with the strict inequality** (Strzalecki, p. 70): it holds if the agent takes
the action `0` only when it is strictly better, so that ties go to the action `1`. -/
theorem equation_5_3_strict {M : Type*} [MeasurableSpace M] {p : Fin 2 → ℝ}
    (hp : p ∈ beliefSet (Fin 2)) {β : Kernel (Fin 2) M} {q : Kernel M (Fin 2)}
    {v : Fin 2 → Fin 2 → ℝ} (hv : MatchesState v) {σ : M → Fin 2 → ℝ} {r : Fin 2 → Fin 2 → ℝ}
    (hr : IsExperiment r) (h : BayesMenuRep (finiteLaw p) β q v Finset.univ σ r)
    (hties : ∀ᵐ m ∂(β ∘ₘ finiteLaw p), 0 < σ m 0 → ∫ s, v 1 s ∂q m < ∫ s, v 0 s ∂q m)
    (h1 : 0 < messageProb p r 1) (h0 : 0 < messageProb p r 0) :
    matchThreshold v ≤ posterior p r 1 1 ∧ posterior p r 0 1 < matchThreshold v := by
  have := h.prior
  have := h.experiment
  have := h.markov
  obtain ⟨h2, h3⟩ := equation_5_3 hp hv hr h
  refine ⟨h2 h1, lt_of_le_of_ne (h3 h0) fun he => ?_⟩
  have hq : posterior p r 0 ∈ beliefSet (Fin 2) := posterior_mem hp fun s => (hr s).1 0
  have ht := (claim_5_2_threshold hv).2 _ hq
  have h4 : expectedUtility v (posterior p r 0) 0 = expectedUtility v (posterior p r 0) 1 :=
    le_antisymm (ht.1.2 he.ge) (ht.2.2 he.le)
  have hmem : ∀ x : Fin 2, x ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ
  -- the expected payoffs of the two actions on the event that `0` is taken are equal
  have h5 : ∀ y, ∫ m, σ m 0 * ∫ s, v y s ∂q m ∂(β ∘ₘ finiteLaw p) =
      messageProb p r 0 * expectedUtility v (posterior p r 0) y := by
    intro y
    rw [← h.integral_choice (hmem 0) (h.integrable y (hmem y)), integral_finiteLaw hp,
      expectedUtility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, messageProb_mul_posterior hp.1 fun s => (hr s).1 0]
  have hint : ∀ y, Integrable (fun m => σ m 0 * ∫ s, v y s ∂q m) (β ∘ₘ finiteLaw p) := by
    intro y
    refine (h.posterior.integrable_expectation (h.measurable y (hmem y))
      (h.integrable y (hmem y))).bdd_mul (h.measurable_strategy 0 (hmem 0)).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ 0 (hmem 0))]
    exact h.strategy_le_one _ (hmem 0)
  have h6 : ∫ m, (σ m 0 * ∫ s, v 0 s ∂q m) - σ m 0 * ∫ s, v 1 s ∂q m ∂(β ∘ₘ finiteLaw p) = 0 := by
    rw [integral_sub (hint 0) (hint 1), h5, h5, h4, sub_self]
  have h7 : 0 ≤ᵐ[β ∘ₘ finiteLaw p] fun m =>
      (σ m 0 * ∫ s, v 0 s ∂q m) - σ m 0 * ∫ s, v 1 s ∂q m := by
    filter_upwards [hties] with m hm
    rcases (h.nonneg m 0 (hmem 0)).eq_or_lt with h8 | h8
    · simp [← h8]
    · exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (hm h8).le h8.le)
  have h8 := (integral_eq_zero_iff_of_nonneg_ae h7 ((hint 0).sub (hint 1))).1 h6
  have h9 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p), σ m 0 = 0 := by
    filter_upwards [h8, hties] with m hm hm'
    by_contra hn
    have h10 : 0 < σ m 0 := lt_of_le_of_ne (h.nonneg m 0 (hmem 0)) (Ne.symm hn)
    have h11 := mul_lt_mul_of_pos_left (hm' h10) h10
    exact absurd (sub_eq_zero.1 hm) h11.ne'
  have h10 : messageProb p r 0 = 0 := by
    have h11 := h.integral_choice (hmem 0) (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h11
    rw [integral_congr_ae h9, integral_zero, integral_finiteLaw hp] at h11
    exact h11
  exact h0.ne' h10

/-- The uniform random choice of an agent without information. -/
theorem uniform_choice_bayes : IsExperiment (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
    MatchesState (thresholdUtility (1 / 2)) ∧ HasBayesMenuRep (finiteLaw fun _ : Fin 2 => (1 / 2))
      (thresholdUtility (1 / 2)) Finset.univ fun _ _ => (1 / 2 : ℝ) := by
  have hr : IsExperiment (fun _ _ : Fin 2 => (1 / 2 : ℝ)) := fun _ =>
    ⟨fun _ => by norm_num, by norm_num⟩
  have hp : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ beliefSet (Fin 2) := hr 0
  refine ⟨hr, (matchesState_thresholdUtility ⟨by norm_num, by norm_num⟩).1,
    (proposition_5_6 hp (fun _ => by norm_num) (fun _ _ _ => by norm_num) fun _ => (hr 0).2).2 ?_⟩
  refine (obedience_iff_joint hp.1 _ fun _ _ _ => by norm_num).2 fun x _ y _ => ?_
  fin_cases x <;> fin_cases y <;> norm_num [thresholdUtility, Fin.sum_univ_two]

/-- **Inequality (5.3) is false as printed** (Strzalecki, p. 70): an agent without information who
wants to match the state and is indifferent may choose at random. Then
`P(s = 1|x = 1) = P(s = 1|x = 0)`, so no number `t` satisfies `P(s = 1|x = 1) ≥ t > P(s = 1|x = 0)`.
The same example shows that Axiom 5.7 does not imply (5.3) for some `t`. -/
theorem equation_5_3_printed_false : ∃ (p : Fin 2 → ℝ) (v r : Fin 2 → Fin 2 → ℝ),
    p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧ (∀ x, 0 < messageProb p r x) ∧
      Accurate r ∧ MatchesState v ∧ HasBayesMenuRep (finiteLaw p) v Finset.univ r ∧
        ¬ ∃ t, t ≤ posterior p r 1 1 ∧ posterior p r 0 1 < t := by
  obtain ⟨hr, hv, h⟩ := uniform_choice_bayes
  refine ⟨_, _, _, hr 0, fun _ => by norm_num, hr, fun x => ?_, le_rfl, hv, h, ?_⟩
  · norm_num [messageProb]
  · rintro ⟨t, h1, h2⟩
    exact absurd (h2.trans_le h1) (lt_irrefl _)

/-! ### Accuracy and Bayes representations -/

/-- **Axiom 5.7 is necessary and sufficient** (Strzalecki, pp. 69-70) for a Bayes representation
with a utility that wants to match the state, for every prior with full support. Neither the two
cases of the book nor positive probability of both actions are needed: the prior probability of
the state `1` is always a possible threshold. -/
theorem claim_5_2_accurate_iff_bayes {p : Fin 2 → ℝ} (hp : p ∈ beliefSet (Fin 2))
    (hp0 : ∀ s, 0 < p s) {r : Fin 2 → Fin 2 → ℝ} (hr : IsExperiment r) :
    Accurate r ↔ ∃ v, MatchesState v ∧ HasBayesMenuRep (finiteLaw p) v Finset.univ r := by
  have e0 := (hr 0).2
  have e1 := (hr 1).2
  have e := hp.2
  rw [Fin.sum_univ_two] at e0 e1 e
  have n := fun s x => (hr s).1 x
  simp only [proposition_5_6 hp hp0 (fun s x _ => n s x) fun s => (hr s).2]
  constructor
  · intro h
    have h1 : r 0 1 ≤ r 1 1 := h
    refine ⟨thresholdUtility (p 1), (matchesState_thresholdUtility
      ⟨hp.1 1, beliefSet_le_one hp 1⟩).1, ?_⟩
    refine (obedience_iff_joint hp.1 _ fun s x _ => n s x).2 fun x _ y _ => ?_
    have h2 : 1 - p 1 = p 0 := by linarith
    have h3 := mul_nonneg (mul_pos (hp0 0) (hp0 1)).le (sub_nonneg.2 h1)
    have h4 : r 0 0 = 1 - r 0 1 := by linarith
    have h5 : r 1 0 = 1 - r 1 1 := by linarith
    fin_cases x <;> fin_cases y <;> simp only [thresholdUtility, Fin.sum_univ_two, h2] <;>
      norm_num <;> (try rw [h4, h5]) <;> linarith
  · rintro ⟨v, hv, h⟩
    by_contra hn
    have h1 : r 1 1 < r 0 1 := not_le.1 hn
    have p1 : 0 < messageProb p r 1 := by
      rw [messageProb, Fin.sum_univ_two]
      exact add_pos_of_pos_of_nonneg (mul_pos (hp0 0) ((n 1 1).trans_lt h1))
        (mul_nonneg (hp.1 1) (n 1 1))
    have p0 : 0 < messageProb p r 0 := by
      rw [messageProb, Fin.sum_univ_two]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hp.1 0) (n 0 0))
        (mul_pos (hp0 1) (by linarith [n 0 0]))
    obtain ⟨h2, h3⟩ := (claim_5_2_obedience_iff hp hr hv).1 h
    exact hn ((claim_5_2_accurate_iff hp0 hr p1 p0).2 ((h3 p0).trans (h2 p1)))

/-! ### Proposition 5.9 -/

/-- **Axiom 5.8** (Strzalecki, p. 70): strong accuracy, for priors `p ξ` and choice probabilities
`r ξ` that depend on the value of the regressor `ξ`. The conditional probabilities
`P(s = 1|x = 1, ξ)` are at least all the `P(s = 1|x = 0, ξ')`, wherever they are defined. -/
def StronglyAccurate {Ξ : Type*} (p : Ξ → Fin 2 → ℝ) (r : Ξ → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ ξ ξ', 0 < messageProb (p ξ) (r ξ) 1 → 0 < messageProb (p ξ') (r ξ') 0 →
    posterior (p ξ') (r ξ') 0 1 ≤ posterior (p ξ) (r ξ) 1 1

/-- Axiom 5.8 with a minimum and a maximum, as printed, for finitely many values of `ξ`. -/
theorem axiom_5_8_min_max {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] {p : Ξ → Fin 2 → ℝ}
    {r : Ξ → Fin 2 → Fin 2 → ℝ} (h : ∀ ξ x, 0 < messageProb (p ξ) (r ξ) x) :
    StronglyAccurate p r ↔
      Finset.univ.sup' Finset.univ_nonempty (fun ξ => posterior (p ξ) (r ξ) 0 1) ≤
        Finset.univ.inf' Finset.univ_nonempty fun ξ => posterior (p ξ) (r ξ) 1 1 := by
  rw [Finset.sup'_le_iff]
  simp only [Finset.le_inf'_iff]
  exact ⟨fun h1 ξ' _ ξ _ => h1 ξ ξ' (h ξ 1) (h ξ' 0),
    fun h1 ξ ξ' _ _ => h1 ξ' (Finset.mem_univ _) ξ (Finset.mem_univ _)⟩

/-- **Proposition 5.9** (Rambachan; Strzalecki, p. 70), corrected: let the priors `p ξ` have full
support. The choice probabilities are strongly accurate if and only if they have Bayes
representations with one utility function, independent of `ξ`, that wants to match the state and is
not indifferent in both states. The set of values of `ξ` is arbitrary. -/
theorem proposition_5_9 {Ξ : Type*} {p : Ξ → Fin 2 → ℝ} (hp : ∀ ξ, p ξ ∈ beliefSet (Fin 2))
    (hp0 : ∀ ξ s, 0 < p ξ s) {r : Ξ → Fin 2 → Fin 2 → ℝ} (hr : ∀ ξ, IsExperiment (r ξ)) :
    StronglyAccurate p r ↔
      ∃ v, MatchesState v ∧ ∀ ξ, HasBayesMenuRep (finiteLaw (p ξ)) v Finset.univ (r ξ) := by
  have key : ∀ v ξ, HasBayesMenuRep (finiteLaw (p ξ)) v Finset.univ (r ξ) ↔
      Obedience (p ξ) v Finset.univ (r ξ) := fun v ξ =>
    proposition_5_6 (hp ξ) (hp0 ξ) (fun s x _ => (hr ξ s).1 x) fun s => (hr ξ s).2
  simp only [key]
  constructor
  · intro h
    have hq : ∀ ξ x, posterior (p ξ) (r ξ) x ∈ beliefSet (Fin 2) := fun ξ x =>
      posterior_mem (hp ξ) fun s => (hr ξ s).1 x
    -- the threshold is the supremum of the lower conditional probabilities
    let T : Set ℝ := insert 0
      {t | ∃ ξ, 0 < messageProb (p ξ) (r ξ) 0 ∧ t = posterior (p ξ) (r ξ) 0 1}
    have hT1 : ∀ t ∈ T, t ≤ 1 := by
      rintro t (rfl | ⟨ξ, -, rfl⟩)
      · exact zero_le_one
      · exact beliefSet_le_one (hq ξ 0) 1
    have hbdd : BddAbove T := ⟨1, hT1⟩
    have hne : T.Nonempty := ⟨0, Set.mem_insert _ _⟩
    have ht : sSup T ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hbdd (Set.mem_insert _ _), csSup_le hne hT1⟩
    obtain ⟨h1, h2⟩ := matchesState_thresholdUtility ht
    refine ⟨_, h1, fun ξ => (claim_5_2_obedience_iff (hp ξ) (hr ξ) h1).2 ?_⟩
    rw [h2]
    refine ⟨fun h3 => csSup_le hne ?_, fun h3 => le_csSup hbdd (Or.inr ⟨ξ, h3, rfl⟩)⟩
    rintro t (rfl | ⟨ξ', h4, rfl⟩)
    · exact (hq ξ 1).1 1
    · exact h ξ ξ' h3 h4
  · rintro ⟨v, hv, h⟩ ξ ξ' h1 h0
    exact (((claim_5_2_obedience_iff (hp ξ') (hr ξ') hv).1 (h ξ')).2 h0).trans
      (((claim_5_2_obedience_iff (hp ξ) (hr ξ) hv).1 (h ξ)).1 h1)

/-- **Proposition 5.9 is false as printed** (Strzalecki, p. 70): the utility zero satisfies (5.2),
and with it all choice probabilities have a Bayes representation, also the ones of an agent who
always takes the wrong action. -/
theorem proposition_5_9_printed_false :
    WeaklyMatchesState (fun _ _ => 0) ∧ ∃ (p : Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ),
      p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧
        HasBayesMenuRep (finiteLaw p) (fun _ _ => 0) Finset.univ r ∧ ¬ Accurate r ∧
          ¬ StronglyAccurate (fun _ : Unit => p) fun _ => r := by
  have hp : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ beliefSet (Fin 2) :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have hr : IsExperiment (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) := by
    intro s
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · fin_cases s <;> simp [Fin.sum_univ_two]
  have hn : ¬ Accurate (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) := by
    norm_num [Accurate]
  refine ⟨⟨le_rfl, le_rfl⟩, _, _, hp, fun _ => by norm_num, hr,
    (proposition_5_6 hp (fun _ => by norm_num) (fun s x _ => (hr s).1 x) fun s => (hr s).2).2
      fun x _ _ y _ => ?_, hn, fun h => ?_⟩
  · simp [expectedUtility]
  · have h1 : ∀ x : Fin 2, 0 < messageProb (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun s x : Fin 2 => if x = s then (0 : ℝ) else 1) x := by
      intro x
      fin_cases x <;> norm_num [messageProb, Fin.sum_univ_two]
    exact hn ((claim_5_2_accurate_iff (fun _ => by norm_num) hr (h1 1) (h1 0)).2
      (h () () (h1 1) (h1 0)))

end Strzalecki.BayesianChoice
