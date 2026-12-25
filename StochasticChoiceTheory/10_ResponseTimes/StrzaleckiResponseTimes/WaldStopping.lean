/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.SignalBeliefs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Optimal stopping with two states and i.i.d. messages

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126): the proof of Theorem 9.5 for
arbitrary message laws. The option has to match the state, time costs `γ` per period, and the
messages are i.i.d. conditional on the state with any two laws given by densities.

* `netValue_step`: the value function at the stopped belief, net of cost, falls by the
  expected loss from waiting.
* `wald_optimal`: stopping the first time that the value function equals the value of an immediate
  choice is optimal, and its value is the value function at the prior.
* `claim_9_3_constant_boundary`: the optimal rule is given by two thresholds for the belief that
  depend neither on time nor on the prior (p. 126 and footnote 10).
* `claim_9_3_symmetric_boundary`: one threshold for the absolute value of the log odds, if a
  symmetry exchanges the two message laws.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M]

/-- The payoff of the Wald model (Strzalecki, p. 125): one if the choice matches the state. -/
def matchUtility (x s : Bool) : ℝ := if s = x then 1 else 0

/-- The belief at time `t`: the posterior probability of the state `true`. -/
noncomputable def belief (S : SignalPair M) (p : ℝ) (t : ℕ) (ω : Bool × (ℕ → M)) : ℝ :=
  posterior S p (history t ω)

theorem belief_mem (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ)
    (ω : Bool × (ℕ → M)) : 0 ≤ belief S p t ω ∧ belief S p t ω ≤ 1 := posterior_mem S h0 h1 _

theorem belief_zero (S : SignalPair M) (p : ℝ) (ω : Bool × (ℕ → M)) : belief S p 0 ω = p :=
  posterior_zero S p _

theorem measurable_belief_filtration (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable[messageFiltration Bool M t] (belief S p t) :=
  (measurable_posterior S p t).comp (measurable_history_filtration t)

theorem measurable_belief (S : SignalPair M) (p : ℝ) (t : ℕ) : Measurable (belief S p t) :=
  (measurable_posterior S p t).comp (measurable_history t)

/-- The conditional expected utility of `true` is the belief. -/
theorem condUtility_true (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    condUtility (iidLaw S p) matchUtility t true =ᵐ[iidLaw S p] belief S p t :=
  condExp_state_true S h0 h1 t

/-- The conditional expected utility of `false` is one minus the belief. -/
theorem condUtility_false (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    condUtility (iidLaw S p) matchUtility t false =ᵐ[iidLaw S p] fun ω => 1 - belief S p t ω := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hs : Measurable fun ω : Bool × (ℕ → M) => matchUtility true ω.1 :=
    (measurable_of_countable (matchUtility true)).comp measurable_fst
  have hi := integrable_of_bounded_iidLaw S h0 h1 hs (C := 1) fun ω => by
    unfold matchUtility; split_ifs <;> simp
  have e : (fun ω : Bool × (ℕ → M) => matchUtility false ω.1) =
      (fun _ => (1 : ℝ)) - fun ω => matchUtility true ω.1 := by
    ext ω
    rcases ω with ⟨s, m⟩
    cases s <;> simp [matchUtility]
  have h := condExp_sub (integrable_const (1 : ℝ)) hi (messageFiltration Bool M t)
  unfold condUtility
  rw [e]
  filter_upwards [h, condUtility_true S h0 h1 t] with ω h2 h3
  rw [h2, Pi.sub_apply, condExp_const ((messageFiltration Bool M).le t)]
  unfold condUtility at h3
  rw [h3]

/-- The value of an immediate choice at a given belief. -/
noncomputable def stopValue (q : ℝ) : ℝ := max q (1 - q)

/-- Under any choice function the conditional expected utility of the choice is the larger of the
belief and its complement. -/
theorem condUtility_choice (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    ∀ᵐ ω ∂(iidLaw S p), ∀ t,
      condUtility (iidLaw S p) matchUtility t (χ t ω) ω = stopValue (belief S p t ω) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [(hχ t).2, condUtility_true S h0 h1 t, condUtility_false S h0 h1 t] with ω h2 h3 h4
  have h5 := h2 true
  have h6 := h2 false
  unfold stopValue
  cases h : χ t ω
  · rw [h] at h5
    rw [h3, h4] at h5
    rw [h4, max_eq_right h5]
  · rw [h] at h6
    rw [h3, h4] at h6
    rw [h3, max_eq_left h6]

/-- There is a choice function: choose `true` when the belief is at least one half. -/
theorem exists_choiceRule (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ χ : ℕ → Bool × (ℕ → M) → Bool, IsChoiceRule (iidLaw S p) matchUtility χ := by
  classical
  refine ⟨fun t ω => decide (1 / 2 ≤ belief S p t ω), fun t => ⟨?_, ?_⟩⟩
  · refine @measurable_to_bool _ (messageFiltration Bool M t) _ ?_
    have : (fun ω => decide (1 / 2 ≤ belief S p t ω)) ⁻¹' {true} =
        belief S p t ⁻¹' Set.Ici (1 / 2) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_Ici]
    rw [this]
    exact measurable_belief_filtration S p t measurableSet_Ici
  · filter_upwards [condUtility_true S h0 h1 t, condUtility_false S h0 h1 t] with ω h3 h4 y
    by_cases h : 1 / 2 ≤ belief S p t ω
    · simp only [h, decide_true]
      cases y
      · rw [h3, h4]; linarith
      · exact le_rfl
    · simp only [h, decide_false]
      cases y
      · exact le_rfl
      · rw [h3, h4]; linarith

/-- The minimum of `n` and of the stopping time. -/
noncomputable def clock {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) : ℕ → ℕ
  | 0 => 0
  | n + 1 => open Classical in clock τ ω n + if (n : WithTop ℕ) < τ ω then 1 else 0

theorem clock_of_le {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) (n : ℕ) (h : (n : WithTop ℕ) ≤ τ ω) :
    clock τ ω n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : WithTop ℕ) < τ ω :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
    simp only [clock, h1, ↓reduceIte, ih h1.le]

theorem clock_of_ge {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) {k : ℕ} (h : τ ω = k) {n : ℕ}
    (hn : k ≤ n) : clock τ ω n = k := by
  induction n, hn using Nat.le_induction with
  | base => exact clock_of_le τ ω k h.ge
  | succ n hn ih =>
    have h1 : ¬ (n : WithTop ℕ) < τ ω := by
      rw [h, not_lt]; exact_mod_cast hn
    simp only [clock, h1, ↓reduceIte, ih, add_zero]

theorem clock_mono {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) : Monotone (clock τ ω) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem clock_le {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) (n : ℕ) : clock τ ω n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [clock]; split_ifs <;> omega

theorem measurable_clock {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Measurable fun ω => clock τ ω n := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact (messageFiltration Bool M).le n _ (hτ.measurableSet_gt n)

/-- A function of the belief at a random time is measurable. -/
theorem measurable_at_time {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => F (N ω) ω := by
  have : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact this.comp (hN.prodMk measurable_id)

/-- The value function as a function of the belief. -/
noncomputable def beliefValue (S : SignalPair M) (γ q : ℝ) : ℝ := valueFn S γ q (1 - q)

/-- The loss from waiting as a function of the belief. -/
noncomputable def beliefLoss (S : SignalPair M) (γ q : ℝ) : ℝ := waitLoss S γ q (1 - q)

theorem measurable_beliefValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable (beliefValue S γ) :=
  (valueFn_isConeValue S hγ).meas.comp (measurable_id.prodMk (measurable_const.sub measurable_id))

theorem beliefValue_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : stopValue q ≤ beliefValue S γ q ∧ 0 ≤ beliefValue S γ q ∧
      beliefValue S γ q ≤ 1 := by
  have hV := valueFn_isConeValue S hγ
  refine ⟨hV.lower _ _ h0 (sub_nonneg.2 h1), cone_nonneg hV h0 (sub_nonneg.2 h1), ?_⟩
  have := hV.upper _ _ h0 (sub_nonneg.2 h1)
  rwa [add_sub_cancel] at this

theorem measurable_beliefCont (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable fun q => contOp S (valueFn S γ) q (1 - q) :=
  (contOp_isConeValue S (valueFn_isConeValue S hγ)).meas.comp
    (measurable_id.prodMk (measurable_const.sub measurable_id))

theorem beliefCont_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : 0 ≤ contOp S (valueFn S γ) q (1 - q) ∧
      contOp S (valueFn S γ) q (1 - q) ≤ 1 := by
  have hV := contOp_isConeValue S (valueFn_isConeValue S hγ)
  refine ⟨cone_nonneg hV h0 (sub_nonneg.2 h1), ?_⟩
  have := hV.upper _ _ h0 (sub_nonneg.2 h1)
  rwa [add_sub_cancel] at this

theorem beliefLoss_eq (S : SignalPair M) (γ q : ℝ) :
    beliefLoss S γ q = beliefValue S γ q - contOp S (valueFn S γ) q (1 - q) + γ := by
  unfold beliefLoss waitLoss beliefValue
  ring

theorem measurable_beliefLoss (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable (beliefLoss S γ) := by
  have : beliefLoss S γ = fun q => beliefValue S γ q - contOp S (valueFn S γ) q (1 - q) + γ :=
    funext (beliefLoss_eq S γ)
  rw [this]
  exact ((measurable_beliefValue S hγ).sub (measurable_beliefCont S hγ)).add_const γ

theorem beliefLoss_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : 0 ≤ beliefLoss S γ q ∧ beliefLoss S γ q ≤ 1 + γ := by
  refine ⟨waitLoss_nonneg S hγ h0 (sub_nonneg.2 h1), ?_⟩
  rw [beliefLoss_eq]
  have := (beliefValue_mem S hγ h0 h1).2.2
  have := (beliefCont_mem S hγ h0 h1).1
  linarith

/-- The value function at the stopped belief, net of the cost of time up to `n`. -/
noncomputable def waldNetValue (S : SignalPair M) (γ p : ℝ) (τ : Bool × (ℕ → M) → WithTop ℕ)
    (n : ℕ) : ℝ :=
  ∫ ω, (beliefValue S γ (belief S p (clock τ ω n) ω) - γ * clock τ ω n) ∂(iidLaw S p)

theorem netValue_zero (S : SignalPair M) {γ p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (τ : Bool × (ℕ → M) → WithTop ℕ) : waldNetValue S γ p τ 0 = beliefValue S γ p := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  simp only [waldNetValue, clock, belief_zero, Nat.cast_zero, mul_zero, sub_zero]
  simp

theorem integrable_stoppedBelief (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {N : Bool × (ℕ → M) → ℕ} (hN : Measurable N) :
    Integrable (fun ω => beliefValue S γ (belief S p (N ω) ω)) (iidLaw S p) := by
  refine integrable_of_bounded_iidLaw S h0 h1 (measurable_at_time
    (F := fun n ω => beliefValue S γ (belief S p n ω))
    (fun n => (measurable_beliefValue S hγ).comp (measurable_belief S p n)) hN) (C := 1) fun ω => ?_
  have hb := belief_mem S h0 h1 (N ω) ω
  have hv := beliefValue_mem S hγ hb.1 hb.2
  rw [abs_of_nonneg hv.2.1]
  exact hv.2.2

theorem integrable_clock (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Integrable (fun ω => (clock τ ω n : ℝ)) (iidLaw S p) := by
  refine integrable_of_bounded_iidLaw S h0 h1
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_clock hτ n)) (C := n)
    fun ω => ?_
  rw [Nat.abs_cast]
  exact_mod_cast clock_le τ ω n

theorem measurable_clockCost (γ : ℝ) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Measurable fun ω => ENNReal.ofReal (γ * clock τ ω n) :=
  (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_clock hτ n)).const_mul γ).ennreal_ofReal

/-- **One step.** The net value of a stopping rule falls from time `n` to time `n + 1` by the
expected loss from waiting on the event that the agent has not stopped by time `n`. -/
theorem netValue_step (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    waldNetValue S γ p τ (n + 1) = waldNetValue S γ p τ n -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hA := hτ.measurableSet_gt n
  have hA' : MeasurableSet {ω | (n : WithTop ℕ) < τ ω} := (messageFiltration Bool M).le n _ hA
  obtain ⟨B, hB, hBA'⟩ := measurableSet_messageFiltration.1 hA
  have hBA : history n ⁻¹' B = {ω | (n : WithTop ℕ) < τ ω} := hBA'
  have hi : ∀ k, Integrable (fun ω => beliefValue S γ (belief S p (clock τ ω k) ω) -
      γ * clock τ ω k) (iidLaw S p) := fun k =>
    (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ k)).sub
      ((integrable_clock S h0 h1 hτ k).const_mul γ)
  have hv : ∀ k, Integrable (fun ω => beliefValue S γ (belief S p k ω)) (iidLaw S p) := fun k =>
    integrable_stoppedBelief S hγ h0 h1 measurable_const
  have hc : Integrable (fun ω => contOp S (valueFn S γ) (belief S p n ω) (1 - belief S p n ω))
      (iidLaw S p) := by
    refine integrable_of_bounded_iidLaw S h0 h1
      ((measurable_beliefCont S hγ).comp (measurable_belief S p n)) (C := 1) fun ω => ?_
    have hb := belief_mem S h0 h1 n ω
    have hv := beliefCont_mem S hγ hb.1 hb.2
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hstep : waldNetValue S γ p τ (n + 1) - waldNetValue S γ p τ n =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, (beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω) - γ) ∂(iidLaw S p) := by
    unfold waldNetValue
    rw [← integral_sub (hi _) (hi _), ← integral_indicator hA']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : (n : WithTop ℕ) < τ ω
    · have h2 : ω ∈ {ω | (n : WithTop ℕ) < τ ω} := h
      simp only [Set.indicator_of_mem h2, clock, h, ↓reduceIte, clock_of_le τ ω n h.le]
      push_cast
      ring
    · have h2 : ω ∉ {ω | (n : WithTop ℕ) < τ ω} := h
      simp only [Set.indicator_of_notMem h2, clock, h, ↓reduceIte, add_zero, sub_self]
  have hK := integral_posterior_succ S (valueFn_isConeValue S hγ) h0 h1 hB
  rw [hBA] at hK
  have hcr := (integrable_const (μ := iidLaw S p) γ).integrableOn
    (s := {ω | (n : WithTop ℕ) < τ ω})
  have e1 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, (beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω) - γ) ∂(iidLaw S p) =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p (n + 1) ω) ∂(iidLaw S p) -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p n ω) ∂(iidLaw S p) -
      ∫ _ω in {ω | (n : WithTop ℕ) < τ ω}, γ ∂(iidLaw S p) := by
    have h2 : IntegrableOn (fun ω => beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω)) {ω | (n : WithTop ℕ) < τ ω} (iidLaw S p) :=
      ((hv _).sub (hv _)).integrableOn
    rw [integral_sub h2 hcr, integral_sub (hv _).integrableOn (hv _).integrableOn]
  have e2 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p n ω) ∂(iidLaw S p) -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, contOp S (valueFn S γ) (belief S p n ω)
        (1 - belief S p n ω) ∂(iidLaw S p) +
      ∫ _ω in {ω | (n : WithTop ℕ) < τ ω}, γ ∂(iidLaw S p) := by
    simp only [beliefLoss_eq]
    have h2 : IntegrableOn (fun ω => beliefValue S γ (belief S p n ω) - contOp S (valueFn S γ)
        (belief S p n ω) (1 - belief S p n ω)) {ω | (n : WithTop ℕ) < τ ω} (iidLaw S p) :=
      ((hv _).sub hc).integrableOn
    rw [integral_add h2 hcr, integral_sub (hv _).integrableOn hc.integrableOn]
  have e3 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p (n + 1) ω)
        ∂(iidLaw S p) = ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, contOp S (valueFn S γ)
        (belief S p n ω) (1 - belief S p n ω) ∂(iidLaw S p) := hK
  linarith

theorem loss_nonneg (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (A : Set (Bool × (ℕ → M))) (n : ℕ) :
    0 ≤ ∫ ω in A, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) :=
  integral_nonneg fun ω => (beliefLoss_mem S hγ (belief_mem S h0 h1 n ω).1
    (belief_mem S h0 h1 n ω).2).1

theorem netValue_antitone (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) : Antitone (waldNetValue S γ p τ) :=
  antitone_nat_of_succ_le fun n => by
    rw [netValue_step S hγ h0 h1 hτ n]
    have := loss_nonneg S hγ h0 h1 {ω | (n : WithTop ℕ) < τ ω} n
    linarith

/-- The expected cost up to time `n` is at most the value of information. -/
theorem netValue_eq (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    waldNetValue S γ p τ n = ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p) -
      ∫ ω, γ * clock τ ω n ∂(iidLaw S p) :=
  integral_sub (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ n))
    ((integrable_clock S h0 h1 hτ n).const_mul γ)

theorem clock_tendsto {Ω : Type*} {τ : Ω → WithTop ℕ} {ω : Ω} (h : τ ω ≠ ⊤) :
    ∀ᶠ n in atTop, clock τ ω n = (τ ω).untopA := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [clock_of_ge τ ω hk.symm hn, ← hk]
  rfl

/-- The cost of a stopping time as an extended nonnegative number. -/
noncomputable def timeCost (P : Measure (Bool × (ℕ → M))) (γ : ℝ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (γ * (τ ω).untopA) ∂P

theorem expectedCost_linear (P : Measure (Bool × (ℕ → M))) (γ : ℝ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) :
    expectedCost P (fun t => γ * t) τ = (timeCost P γ τ : EReal) := by
  simp [expectedCost, timeCost]

/-- The expected cost up to time `n` converges to the expected cost, finite or not. -/
theorem clockCost_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ}
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p)) atTop
      (𝓝 (timeCost (iidLaw S p) γ τ)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (ae_of_all _ fun ω a b hab => ?_) ?_
  · exact (measurable_clockCost γ hτ.1 n).aemeasurable
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hγ)
    exact_mod_cast clock_mono τ ω hab
  · filter_upwards [hτ.2] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clock_tendsto hω] with n hn
    rw [hn]

theorem clockCost_eq (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) =
      ENNReal.ofReal (∫ ω, γ * clock τ ω n ∂(iidLaw S p)) :=
  (ofReal_integral_eq_lintegral_ofReal ((integrable_clock S h0 h1 hτ n).const_mul γ)
    (ae_of_all _ fun _ => mul_nonneg hγ (Nat.cast_nonneg _))).symm

theorem measurable_untopA {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) : Measurable fun ω => (τ ω).untopA := by
  have h : Measurable τ := by
    refine measurable_to_countable' fun k => ?_
    induction k using WithTop.recTopCoe with
    | top =>
      have : τ ⁻¹' {⊤} = ⋂ n : ℕ, {ω | (n : WithTop ℕ) < τ ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
        refine ⟨fun h n => ?_, fun h => ?_⟩
        · change (n : WithTop ℕ) < τ ω
          rw [h]; exact WithTop.coe_lt_top n
        · by_contra hcon
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hcon
          have : (k : WithTop ℕ) < τ ω := h k
          rw [← hk] at this
          exact lt_irrefl _ this
      rw [this]
      exact MeasurableSet.iInter fun n => (messageFiltration Bool M).le n _ (hτ.measurableSet_gt n)
    | coe k => exact (messageFiltration Bool M).le k _ (hτ.measurableSet_eq k)
  exact (measurable_of_countable _).comp h

/-- The expected value at the stopped belief converges to that at the stopping time. -/
theorem stoppedBelief_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    Tendsto (fun n => ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p)) atTop
      (𝓝 (∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p))) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ.1 n)).1)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) ?_
  · have hb := belief_mem S h0 h1 (clock τ ω n) ω
    have hv := beliefValue_mem S hγ hb.1 hb.2
    rw [Real.norm_of_nonneg hv.2.1]
    exact hv.2.2
  · filter_upwards [hτ.2] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clock_tendsto hω] with n hn
    rw [hn]

/-- For a stopping time with finite expected cost the net values converge. -/
theorem netValue_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ)
    (hfin : timeCost (iidLaw S p) γ τ ≠ ⊤) :
    Tendsto (waldNetValue S γ p τ) atTop
      (𝓝 (∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) -
        (timeCost (iidLaw S p) γ τ).toReal)) := by
  have h2 : Tendsto (fun n => ∫ ω, γ * clock τ ω n ∂(iidLaw S p)) atTop
      (𝓝 (timeCost (iidLaw S p) γ τ).toReal) := by
    have h3 := (ENNReal.tendsto_toReal hfin).comp (clockCost_tendsto S hγ hτ)
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [clockCost_eq S hγ h0 h1 hτ.1 n, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => mul_nonneg hγ (Nat.cast_nonneg _)
  exact ((stoppedBelief_tendsto S hγ h0 h1 hτ).sub h2).congr fun n =>
    (netValue_eq S hγ h0 h1 hτ.1 n).symm

/-- The objective of the stopping problem in terms of the belief. -/
theorem objective_eq (S : SignalPair M) {γ p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ τ =
      ((∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) : ℝ) : EReal) -
        (timeCost (iidLaw S p) γ τ : EReal) := by
  unfold stoppingObjective
  rw [expectedCost_linear]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [condUtility_choice S h0 h1 hχ] with ω hω
  exact hω _

theorem integrable_stopValue (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {N : Bool × (ℕ → M) → ℕ} (hN : Measurable N) :
    Integrable (fun ω => stopValue (belief S p (N ω) ω)) (iidLaw S p) := by
  have hm : Measurable stopValue := measurable_id.max (measurable_const.sub measurable_id)
  refine integrable_of_bounded_iidLaw S h0 h1 (measurable_at_time
    (F := fun n ω => stopValue (belief S p n ω))
    (fun n => hm.comp (measurable_belief S p n)) hN) (C := 1) fun ω => ?_
  have hb := belief_mem S h0 h1 (N ω) ω
  unfold stopValue
  rw [abs_of_nonneg (hb.1.trans (le_max_left _ _))]
  exact max_le hb.2 (by linarith)

/-- The first time at which a condition holds; `⊤` if it never holds. -/
noncomputable def firstTime {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) : WithTop ℕ :=
  open Classical in if h : ∃ t, D t ω then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤

/-- `firstTime` is the minimum of the times at which the condition holds. -/
theorem firstTime_eq_iff {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) (t : ℕ) :
    firstTime D ω = t ↔ IsLeast {t | D t ω} t := by
  classical
  unfold firstTime
  constructor
  · intro h
    split_ifs at h with h1
    · have h2 : Nat.find h1 = t := by exact_mod_cast h
      exact ⟨h2 ▸ Nat.find_spec h1, fun s hs => h2 ▸ Nat.find_min' h1 hs⟩
    · exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    have h3 : ∃ t, D t ω := ⟨t, h1⟩
    simp only [h3, ↓reduceDIte]
    have : Nat.find h3 = t := le_antisymm (Nat.find_min' h3 h1) (h2 (Nat.find_spec h3))
    exact_mod_cast this

theorem lt_firstTime_iff {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) (n : ℕ) :
    (n : WithTop ℕ) < firstTime D ω ↔ ∀ t ≤ n, ¬ D t ω := by
  classical
  unfold firstTime
  split_ifs with h
  · rw [← Nat.lt_find_iff h]
    exact WithTop.coe_lt_coe
  · exact ⟨fun _ t _ ht => h ⟨t, ht⟩, fun _ => WithTop.coe_lt_top n⟩

theorem isStoppingTime_firstTime {D : ℕ → Bool × (ℕ → M) → Prop}
    (hD : ∀ t, MeasurableSet[messageFiltration Bool M t] {ω | D t ω}) :
    IsStoppingTime (messageFiltration Bool M) (firstTime D) := by
  intro n
  have : {ω | firstTime D ω ≤ n} = ⋃ t ∈ Set.Iic n, {ω | D t ω} := by
    ext ω
    have := lt_firstTime_iff D ω n
    simp only [Set.mem_iUnion, Set.mem_Iic]
    change firstTime D ω ≤ n ↔ ∃ t, ∃ _ : t ≤ n, D t ω
    rw [← not_lt, this]
    push Not
    simp only [exists_prop]
  change MeasurableSet[messageFiltration Bool M n] {ω | firstTime D ω ≤ (n : WithTop ℕ)}
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t ht =>
    (messageFiltration Bool M).mono ht _ (hD t)

/-- Stopping is optimal at the belief `q`. -/
def StopRegion (S : SignalPair M) (γ q : ℝ) : Prop := beliefValue S γ q ≤ stopValue q

theorem measurableSet_stopRegion (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) (t : ℕ) :
    MeasurableSet[messageFiltration Bool M t] {ω | StopRegion S γ (belief S p t ω)} := by
  have hm : Measurable stopValue := measurable_id.max (measurable_const.sub measurable_id)
  have : MeasurableSet {q | StopRegion S γ q} :=
    measurableSet_le (measurable_beliefValue S hγ) hm
  exact measurable_belief_filtration S p t this

/-- The objective of any stopping rule is at most the value function at the prior. -/
theorem objective_le (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ τ ≤ (beliefValue S γ p : ℝ) := by
  rw [objective_eq S h0 h1 hχ]
  by_cases hfin : timeCost (iidLaw S p) γ τ = ⊤
  · rw [hfin]
    simp
  · have h2 := (netValue_antitone S hγ h0 h1 hτ.1).le_of_tendsto
      (netValue_tendsto S hγ h0 h1 hτ hfin) 0
    rw [netValue_zero S h0 h1] at h2
    have h3 : ∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) ≤
        ∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) :=
      integral_mono (integrable_stopValue S h0 h1 (measurable_untopA hτ.1))
        (integrable_stoppedBelief S hγ h0 h1 (measurable_untopA hτ.1)) fun ω =>
          (beliefValue_mem S hγ (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).1
    rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- The time at which the agent first finds stopping optimal. -/
noncomputable def optimalTime (S : SignalPair M) (γ p : ℝ) : Bool × (ℕ → M) → WithTop ℕ :=
  firstTime fun t ω => StopRegion S γ (belief S p t ω)

theorem isStoppingTime_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) :
    IsStoppingTime (messageFiltration Bool M) (optimalTime S γ p) :=
  isStoppingTime_firstTime (measurableSet_stopRegion S hγ p)

theorem netValue_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (n : ℕ) : waldNetValue S γ p (optimalTime S γ p) n = beliefValue S γ p := by
  have hst := isStoppingTime_optimalTime S hγ p
  induction n with
  | zero => exact netValue_zero S h0 h1 _
  | succ n ih =>
    rw [netValue_step S hγ h0 h1 hst n, ih, sub_eq_self]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
    have h2 := (lt_firstTime_iff _ ω n).1 hω n le_rfl
    have hb := belief_mem S h0 h1 n ω
    exact waitLoss_eq_zero S hγ hb.1 (sub_nonneg.2 hb.2) (not_le.1 h2)

/-- The rule stops with probability one, because its expected cost is bounded. -/
theorem optimalTime_admissible (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) : IsAdmissible (iidLaw S p) (optimalTime S γ p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hst := isStoppingTime_optimalTime S hγ.le p
  refine ⟨hst, ?_⟩
  set τ := optimalTime S γ p with hτ
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) ≤ 1 := by
    intro n
    rw [clockCost_eq S hγ.le h0 h1 hst n, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := netValue_optimalTime S hγ.le h0 h1 n
    rw [netValue_eq S hγ.le h0 h1 hst n] at h2
    have h3 : ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p) ≤
        ∫ _ω, (1 : ℝ) ∂(iidLaw S p) :=
      integral_mono (integrable_stoppedBelief S hγ.le h0 h1 (measurable_clock hst n))
        (integrable_const 1) fun ω =>
          (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).2.2
    have h4 := (beliefValue_mem S hγ.le h0 h1).2.1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    linarith
  have hsup : ∫⁻ ω, ⨆ n, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) ≤ 1 := by
    rw [lintegral_iSup (measurable_clockCost γ hst) ?_]
    · exact iSup_le hbound
    · intro a b hab ω
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hγ.le)
      exact_mod_cast clock_mono τ ω hab
  have hae := ae_lt_top (μ := iidLaw S p) (Measurable.iSup (measurable_clockCost γ hst))
    (lt_of_le_of_lt hsup ENNReal.one_lt_top).ne
  filter_upwards [hae] with ω hω htop
  refine hω.ne (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / γ)
  refine le_trans ?_ (le_iSup _ n)
  rw [clock_of_le τ ω n (by rw [htop]; exact le_top), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hγ] at hn
  linarith

theorem optimalTime_mem (S : SignalPair M) (γ p : ℝ) {ω : Bool × (ℕ → M)}
    (h : optimalTime S γ p ω ≠ ⊤) :
    StopRegion S γ (belief S p (optimalTime S γ p ω).untopA ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
  have h1 := ((firstTime_eq_iff _ ω k).1 hk.symm).1
  rw [← hk]
  exact h1

/-- The value of the optimal rule is the value function at the prior. -/
theorem objective_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {χ : ℕ → Bool × (ℕ → M) → Bool}
    (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ (optimalTime S γ p) =
      (beliefValue S γ p : ℝ) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hτ := optimalTime_admissible S hγ h0 h1
  have hfin : timeCost (iidLaw S p) γ (optimalTime S γ p) ≠ ⊤ := by
    refine (lt_of_le_of_lt (le_of_tendsto' (clockCost_tendsto S hγ.le hτ) (b := 1) fun n => ?_)
      ENNReal.one_lt_top).ne
    rw [clockCost_eq S hγ.le h0 h1 hτ.1 n, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := netValue_optimalTime S hγ.le h0 h1 n
    rw [netValue_eq S hγ.le h0 h1 hτ.1 n] at h2
    have h3 := integral_mono (integrable_stoppedBelief S hγ.le h0 h1 (measurable_clock hτ.1 n))
        (integrable_const (1 : ℝ)) fun ω =>
          (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).2.2
    have h4 := (beliefValue_mem S hγ.le h0 h1).2.1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    linarith
  have h2 := tendsto_nhds_unique (netValue_tendsto S hγ.le h0 h1 hτ hfin)
    (tendsto_const_nhds.congr fun n => (netValue_optimalTime S hγ.le h0 h1 n).symm)
  have h3 : ∫ ω, stopValue (belief S p (optimalTime S γ p ω).untopA ω) ∂(iidLaw S p) =
      ∫ ω, beliefValue S γ (belief S p (optimalTime S γ p ω).untopA ω) ∂(iidLaw S p) := by
    refine integral_congr_ae ?_
    filter_upwards [hτ.2] with ω hω
    exact le_antisymm (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1
      (belief_mem S h0 h1 _ ω).2).1 (optimalTime_mem S γ p hω)
  rw [objective_eq S h0 h1 hχ, h3, ← h2, EReal.coe_sub]
  congr 1
  rw [← EReal.coe_toReal (x := ((timeCost (iidLaw S p) γ (optimalTime S γ p) : ℝ≥0∞) : EReal))
    (by simpa using hfin) (by simp)]
  simp

/-- **Optimality.** Stopping the first time that the value function equals the value of an
immediate choice solves the stopping problem (9.1) with linear cost. -/
theorem wald_optimal (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ (optimalTime S γ p) :=
  ⟨optimalTime_admissible S hγ h0 h1, fun τ' hτ' => by
    rw [objective_optimalTime S hγ h0 h1 hχ]
    exact objective_le S hγ.le h0 h1 hχ hτ'⟩

/-- **Essential uniqueness.** Any solution of the stopping problem (9.1) stops only where stopping
is optimal, and continues only where waiting costs nothing. -/
theorem wald_optimal_unique (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {χ : ℕ → Bool × (ℕ → M) → Bool}
    (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ) :
    ∀ᵐ ω ∂(iidLaw S p), optimalTime S γ p ω ≤ τ ω ∧
      ∀ n : ℕ, (n : WithTop ℕ) < τ ω → beliefLoss S γ (belief S p n ω) = 0 := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hval := hτ.2 _ (optimalTime_admissible S hγ h0 h1)
  rw [objective_optimalTime S hγ h0 h1 hχ, objective_eq S h0 h1 hχ] at hval
  have hfin : timeCost (iidLaw S p) γ τ ≠ ⊤ := by
    intro h
    rw [h] at hval
    simp at hval
  rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hval
  have hanti := netValue_antitone S hγ.le h0 h1 hτ.1.1
  have hlim := netValue_tendsto S hγ.le h0 h1 hτ.1 hfin
  have hle := fun n => hanti.le_of_tendsto hlim n
  have hi1 := integrable_stopValue S h0 h1 (measurable_untopA hτ.1.1)
  have hi2 := integrable_stoppedBelief S hγ.le h0 h1 (measurable_untopA hτ.1.1)
  have hpt : ∀ ω, stopValue (belief S p (τ ω).untopA ω) ≤
      beliefValue S γ (belief S p (τ ω).untopA ω) := fun ω =>
    (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).1
  have hint := integral_mono hi1 hi2 hpt
  have hz := netValue_zero S (γ := γ) h0 h1 τ
  have hle0 := hle 0
  have hEq : ∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) =
      ∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) := by linarith
  have hstop := (integral_eq_iff_of_ae_le hi1 hi2 (ae_of_all _ hpt)).1 hEq
  have hconst : ∀ n, waldNetValue S γ p τ n = beliefValue S γ p := fun n => by
    have h2 := hle n
    have h3 := hanti (Nat.zero_le n)
    linarith
  have hloss : ∀ᵐ ω ∂(iidLaw S p), ∀ n : ℕ, (n : WithTop ℕ) < τ ω →
      beliefLoss S γ (belief S p n ω) = 0 := by
    rw [ae_all_iff]
    intro n
    have h2 := netValue_step S hγ.le h0 h1 hτ.1.1 n
    rw [hconst, hconst] at h2
    have h3 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω)
        ∂(iidLaw S p) = 0 := by linarith
    have hA' := (messageFiltration Bool M).le n _ (hτ.1.1.measurableSet_gt n)
    have hil : Integrable (fun ω => beliefLoss S γ (belief S p n ω)) (iidLaw S p) := by
      refine integrable_of_bounded_iidLaw S h0 h1
        ((measurable_beliefLoss S hγ.le).comp (measurable_belief S p n)) (C := 1 + γ) fun ω => ?_
      have hb := beliefLoss_mem S hγ.le (belief_mem S h0 h1 n ω).1 (belief_mem S h0 h1 n ω).2
      rw [abs_of_nonneg hb.1]
      exact hb.2
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => (beliefLoss_mem S hγ.le
      (belief_mem S h0 h1 n ω).1 (belief_mem S h0 h1 n ω).2).1) hil.integrableOn] at h3
    exact (ae_restrict_iff' hA').1 h3
  filter_upwards [hstop, hloss, hτ.1.2] with ω h2 h3 h4
  refine ⟨?_, h3⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h4
  rw [← hk] at h2 ⊢
  by_contra hcon
  exact (lt_firstTime_iff _ ω k).1 (not_le.1 hcon) k le_rfl (le_of_eq h2.symm)

/-- **Constant boundaries** (Strzalecki, p. 126 and footnote 10). For any two message laws the
stopping problem of the Wald model is solved by stopping the first time that the belief leaves an
interval `(a, b)`. The two boundaries depend neither on time nor on the prior. -/
theorem claim_9_3_constant_boundary (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 / 2 ≤ b ∧ b < 1 ∧
      ∀ p, 0 ≤ p → p ≤ 1 → ∀ χ, IsChoiceRule (iidLaw S p) matchUtility χ →
        IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => belief S p t ω ≤ a ∨ b ≤ belief S p t ω) ∧
        ∀ τ, IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(iidLaw S p),
            firstTime (fun t ω => belief S p t ω ≤ a ∨ b ≤ belief S p t ω) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → a ≤ belief S p n ω ∧ belief S p n ω ≤ b := by
  obtain ⟨c, d, hc0, hc1, hd0, hd1, -, -, hstop, hloss⟩ := valueFn_threshold S hγ
  have ha : ∀ q : ℝ, q ≤ d / (1 + d) ↔ q ≤ d * (1 - q) := fun q => by
    rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  have hb : ∀ q : ℝ, 1 / (1 + c) ≤ q ↔ 1 - q ≤ c * q := fun q => by
    rw [div_le_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨d / (1 + d), 1 / (1 + c), by positivity, ?_, ?_, ?_, fun p h0 h1 χ hχ => ?_⟩
  · rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  · rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith
  · have hreg : (fun (t : ℕ) (ω : Bool × (ℕ → M)) => belief S p t ω ≤ d / (1 + d) ∨
        1 / (1 + c) ≤ belief S p t ω) = fun t ω => StopRegion S γ (belief S p t ω) := by
      funext t ω
      have hq := belief_mem S h0 h1 t ω
      have := hstop _ _ hq.1 (sub_nonneg.2 hq.2) (by linarith)
      exact propext (((or_congr (ha _) (hb _)).trans or_comm).trans this.symm)
    rw [hreg]
    refine ⟨wald_optimal S hγ h0 h1 hχ, fun τ hτ => ?_⟩
    filter_upwards [wald_optimal_unique S hγ h0 h1 hχ hτ] with ω hω
    refine ⟨hω.1, fun n hn => ?_⟩
    have hq := belief_mem S h0 h1 n ω
    have h3 := mt (hloss _ _ hq.1 (sub_nonneg.2 hq.2) (by linarith))
      (by have := hω.2 n hn; unfold beliefLoss at this; exact this.not_gt)
    rw [not_or, not_lt, not_lt] at h3
    constructor
    · rw [div_le_iff₀ (by linarith)]; linarith [h3.2]
    · rw [le_div_iff₀ (by linarith)]; linarith [h3.1]

/-- A symmetry of the message space that exchanges the two message laws. -/
def IsSymmetricPair (S : SignalPair M) : Prop :=
  ∃ θ : M ≃ᵐ M, MeasurePreserving θ S.ref S.ref ∧ (∀ m, S.dl (θ m) = S.dr m) ∧
    ∀ m, S.dr (θ m) = S.dl m

theorem valueIter_symm {S : SignalPair M} (hS : IsSymmetricPair S) (γ : ℝ) (n : ℕ) :
    ∀ x y, valueIter S γ n x y = valueIter S γ n y x := by
  obtain ⟨θ, hθ, hl, hr⟩ := hS
  induction n with
  | zero => exact fun x y => max_comm _ _
  | succ n ih =>
    intro x y
    have : contOp S (valueIter S γ n) x y = contOp S (valueIter S γ n) y x := by
      unfold contOp
      rw [← hθ.integral_comp' (fun m => valueIter S γ n (x * S.dl m) (y * S.dr m))]
      refine integral_congr_ae (ae_of_all _ fun m => ?_)
      simp only [hl, hr]
      exact ih _ _
    simp only [valueIter]
    rw [this, max_comm x y, add_comm x y]

theorem valueFn_symm {S : SignalPair M} (hS : IsSymmetricPair S) (γ x y : ℝ) :
    valueFn S γ x y = valueFn S γ y x := iSup_congr fun n => valueIter_symm hS γ n x y

/-- The posterior log odds `L_t` of the two states (Strzalecki, (9.2)). -/
noncomputable def logOdds (S : SignalPair M) (p : ℝ) (t : ℕ) (ω : Bool × (ℕ → M)) : ℝ :=
  Real.log (belief S p t ω / (1 - belief S p t ω))

/-- With positive densities and a prior that gives positive probability to both states the belief
is never zero or one. -/
theorem belief_pos {S : SignalPair M} (hl : ∀ m, 0 < S.dl m) (hr : ∀ m, 0 < S.dr m) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) (t : ℕ) (ω : Bool × (ℕ → M)) :
    0 < belief S p t ω ∧ belief S p t ω < 1 := by
  have hL : 0 < weightL S p (history t ω) := mul_pos h0 (Finset.prod_pos fun i _ => hl _)
  have hR : 0 < weightR S p (history t ω) :=
    mul_pos (sub_pos.2 h1) (Finset.prod_pos fun i _ => hr _)
  exact ⟨div_pos hL (add_pos hL hR), (div_lt_one (add_pos hL hR)).2 (by linarith)⟩

theorem logOdds_ge_iff {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    -Real.log c ≤ Real.log (q / (1 - q)) ↔ 1 - q ≤ c * q := by
  have h1 : 0 < 1 - q := sub_pos.2 hq1
  rw [← Real.log_inv, Real.log_le_log_iff (inv_pos.2 hc) (div_pos hq0 h1), inv_eq_one_div,
    div_le_div_iff₀ hc h1, one_mul, mul_comm q c]

theorem logOdds_neg (q : ℝ) : Real.log ((1 - q) / (1 - (1 - q))) = -Real.log (q / (1 - q)) := by
  rw [sub_sub_cancel, ← Real.log_inv, inv_div]

theorem abs_logOdds_ge_iff {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    -Real.log c ≤ |Real.log (q / (1 - q))| ↔ 1 - q ≤ c * q ∨ q ≤ c * (1 - q) := by
  have h2 := logOdds_ge_iff (sub_pos.2 hq1) (by linarith : 1 - q < 1) hc
  rw [logOdds_neg, sub_sub_cancel] at h2
  rw [le_abs, logOdds_ge_iff hq0 hq1 hc, h2]

/-- **One symmetric boundary.** If a symmetry of the message space exchanges the two message laws
and the densities are positive, stopping the first time that `|L_t| ≥ k` is optimal, for a constant
`k ≥ 0` that does not depend on the prior. It is positive exactly when waiting is strictly optimal
at even odds. Any other solution differs only when the log odds are equal to `k` in absolute
value. -/
theorem claim_9_3_symmetric_boundary {S : SignalPair M} (hS : IsSymmetricPair S)
    (hl : ∀ m, 0 < S.dl m) (hr : ∀ m, 0 < S.dr m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < k ↔ 1 < valueFn S γ 1 1) ∧
      ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (iidLaw S p) matchUtility χ →
        IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => k ≤ |logOdds S p t ω|) ∧
        ∀ τ, IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(iidLaw S p), firstTime (fun t ω => k ≤ |logOdds S p t ω|) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → |logOdds S p n ω| ≤ k := by
  obtain ⟨c, d, hc0, hc1, hd0, hd1, h11, hsym, hstop, hloss⟩ := valueFn_threshold S hγ
  obtain rfl := hsym (valueFn_symm hS γ)
  refine ⟨-Real.log c, by linarith [Real.log_nonpos hc0.le hc1], ?_, fun p h0 h1 χ hχ => ?_⟩
  · rw [neg_pos, Real.log_neg_iff hc0, ← not_le (a := valueFn S γ 1 1), h11]
    exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hc1 h⟩
  · have hreg : (fun (t : ℕ) (ω : Bool × (ℕ → M)) => -Real.log c ≤ |logOdds S p t ω|) =
        fun t ω => StopRegion S γ (belief S p t ω) := by
      funext t ω
      have hq := belief_pos hl hr h0 h1 t ω
      have := hstop _ _ hq.1.le (sub_nonneg.2 hq.2.le) (by linarith)
      exact propext ((abs_logOdds_ge_iff hq.1 hq.2 hc0).trans this.symm)
    rw [hreg]
    refine ⟨wald_optimal S hγ h0.le h1.le hχ, fun τ hτ => ?_⟩
    filter_upwards [wald_optimal_unique S hγ h0.le h1.le hχ hτ] with ω hω
    refine ⟨hω.1, fun n hn => ?_⟩
    have hq := belief_pos hl hr h0 h1 n ω
    have h3 := mt (hloss _ _ hq.1.le (sub_nonneg.2 hq.2.le) (by linarith))
      (by have := hω.2 n hn; unfold beliefLoss at this; exact this.not_gt)
    rw [not_or, not_lt, not_lt] at h3
    have h4 : 0 < 1 - belief S p n ω := sub_pos.2 hq.2
    unfold logOdds
    rw [abs_le, neg_neg]
    constructor
    · rw [Real.log_le_log_iff hc0 (div_pos hq.1 h4), le_div_iff₀ h4]; exact h3.2
    · rw [← Real.log_inv, Real.log_le_log_iff (div_pos hq.1 h4) (inv_pos.2 hc0), inv_eq_one_div,
        div_le_div_iff₀ h4 hc0]
      linarith [h3.1]

end Strzalecki.ResponseTimes
