/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.MeasurableIntegral
import TopkisComparativeStatics.ParameterizedProblems
import TopkisDynamicStochastic.StochasticOrderSupport

/-!
# Markov decision processes (Topkis, Subsection 3.9.2, pp. 163-164)

A nonstationary discounted decision process with periods `1, …, k`. In period `i` the state `t` is
in `T_i`, the decision `x` is in a finite nonempty set `X_{t,i}`, the return is `r_i(x, t)`, and the
state of the next period has the distribution `F_{x,t,i}`.

* `DecisionModel`: the data. `DecisionModel.graph i` is the set `S_i` of pairs `(x, t)`.
* `DecisionModel.value n i`, `DecisionModel.postValue n i`: the recursion (3.9.1)-(3.9.2) with `n`
  periods after period `i`; `DecisionModel.f k i` and `DecisionModel.g k i` are the functions `f_i`
  and `g_i` of the book for the horizon `k`.
* `IsRegular`: the standing assumptions of pp. 163-164 (finite nonempty decision sets, bounded
  returns, distributions concentrated on the possible states).
* `MeasurableValues`: the value functions are Borel measurable on the sets of states, as the book
  assumes throughout the section (p. 159). `claim_3_9_measurable_values` derives this from
  measurability of the data when the decisions are in a countable set.
* `claim_3_9_value_is_maximum`: `f_i(t)` is the maximum of the expected present value over all
  sequences of decision rules, which is how the book introduces `f_i`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The data of a Markov decision process (Topkis, pp. 163-164): the possible states, the feasible
decisions, the returns and the distributions of the next state in each period, and the discount
factor. -/
structure DecisionModel (α τ : Type*) [MeasurableSpace τ] where
  states : ℕ → Set τ
  decisions : ℕ → τ → Set α
  ret : ℕ → α → τ → ℝ
  trans : ℕ → α → τ → Measure τ
  γ : ℝ

variable {α τ : Type*} [MeasurableSpace τ]

/-- The set `S_i` of pairs `(x, t)` of a feasible decision and a state (Topkis, p. 163). -/
def DecisionModel.graph (P : DecisionModel α τ) (i : ℕ) : Set (α × τ) :=
  {p | p.2 ∈ P.states i ∧ p.1 ∈ P.decisions i p.2}

/-- The section of `S_i` at the decision `x`: the states in which `x` is feasible. -/
def DecisionModel.statesAt (P : DecisionModel α τ) (i : ℕ) (x : α) : Set τ :=
  {t | t ∈ P.states i ∧ x ∈ P.decisions i t}

/-- The maximal expected present value when `n` periods follow period `i` (Topkis, p. 164). -/
noncomputable def DecisionModel.value (P : DecisionModel α τ) : ℕ → ℕ → τ → ℝ
  | 0, i, t => sSup ((fun x => P.ret i x t) '' P.decisions i t)
  | n + 1, i, t => sSup ((fun x => P.ret i x t +
      P.γ * ∫ w, DecisionModel.value P n (i + 1) w ∂P.trans i x t) '' P.decisions i t)

/-- The maximal expected present value given the decision `x` in period `i`, when `n` periods follow
(Topkis, p. 164). -/
noncomputable def DecisionModel.postValue (P : DecisionModel α τ) : ℕ → ℕ → α → τ → ℝ
  | 0, i, x, t => P.ret i x t
  | n + 1, i, x, t => P.ret i x t + P.γ * ∫ w, P.value n (i + 1) w ∂P.trans i x t

/-- The function `f_i(t)` of the book for the horizon `k` (Topkis, p. 164). -/
noncomputable def DecisionModel.f (P : DecisionModel α τ) (k i : ℕ) (t : τ) : ℝ :=
  P.value (k - i) i t

/-- The function `g_i(x, t)` of the book for the horizon `k` (Topkis, p. 164). -/
noncomputable def DecisionModel.g (P : DecisionModel α τ) (k i : ℕ) (x : α) (t : τ) : ℝ :=
  P.postValue (k - i) i x t

/-- The value is the supremum of the values given the decision. -/
theorem DecisionModel.value_eq (P : DecisionModel α τ) (n i : ℕ) (t : τ) :
    P.value n i t = sSup ((fun x => P.postValue n i x t) '' P.decisions i t) := by
  cases n <;> rfl

/-- The **standing assumptions** on the process with periods `1, …, k` (Topkis, pp. 163-164). -/
structure IsRegular (P : DecisionModel α τ) (k : ℕ) : Prop where
  γ_nonneg : 0 ≤ P.γ
  measurable_states : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → MeasurableSet (P.states i)
  finite : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, (P.decisions i t).Finite
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, (P.decisions i t).Nonempty
  bounded : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∃ M, ∀ p ∈ P.graph i, |P.ret i p.1 p.2| ≤ M
  probability : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i, IsProbabilityMeasure (P.trans i p.1 p.2)
  support : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ p ∈ P.graph i, P.trans i p.1 p.2 (P.states (i + 1))ᶜ = 0

/-- The value functions are **Borel measurable** on the sets of states (assumed on p. 159). -/
def MeasurableValues (P : DecisionModel α τ) (k : ℕ) : Prop :=
  ∀ ⦃n i⦄, 1 ≤ i → i + n = k → Measurable fun t : P.states i => P.value n i t

/-- `MeasurableValues` in terms of the functions `f_i`. -/
theorem measurableValues_iff {P : DecisionModel α τ} {k : ℕ} :
    MeasurableValues P k ↔ ∀ i, 1 ≤ i → i ≤ k → Measurable fun t : P.states i => P.f k i t := by
  constructor
  · intro h i h1 h2
    exact h h1 (by omega)
  · intro h n i h1 h2
    have := h i h1 (by omega)
    simpa only [DecisionModel.f, show k - i = n by omega] using this

/-! ### Integrals of functions on the set of states -/

/-- A bounded measurable function on the support is integrable. -/
theorem process_integrable {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hD : MeasurableSet D) (hμ : μ Dᶜ = 0) {V : τ → ℝ} (hV : Measurable fun t : D => V t) {M : ℝ}
    (hM : ∀ t ∈ D, |V t| ≤ M) : Integrable V μ := by
  have hp := stoch_comap_probability hD hμ inferInstance
  have h1 : IntegrableOn V D μ := (integrableOn_iff_comap_subtypeVal hD).2
    (Integrable.of_bound hV.aestronglyMeasurable M (Filter.Eventually.of_forall fun t => hM t t.2))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)] at h1

/-- Bound on the expectation of a function bounded on the support. -/
theorem process_abs_integral_le {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hμ : μ Dᶜ = 0) {V : τ → ℝ} {M : ℝ} (hM : ∀ t ∈ D, |V t| ≤ M) : |∫ w, V w ∂μ| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := V) (C := M)
    (by filter_upwards [mem_ae_iff.2 hμ] with t ht using hM t ht)
  simpa using h

/-- Two functions that agree on the support have the same expectation. -/
theorem process_integral_congr {μ : Measure τ} {D : Set τ} (hμ : μ Dᶜ = 0) {V W : τ → ℝ}
    (h : ∀ t ∈ D, V t = W t) : ∫ w, V w ∂μ = ∫ w, W w ∂μ :=
  integral_congr_ae (by filter_upwards [mem_ae_iff.2 hμ] with t ht using h t ht)

/-- Monotonicity of the expectation for functions ordered on the support. -/
theorem process_integral_mono {μ : Measure τ} {D : Set τ} (hμ : μ Dᶜ = 0) {V W : τ → ℝ}
    (hV : Integrable V μ) (hW : Integrable W μ) (h : ∀ t ∈ D, V t ≤ W t) :
    ∫ w, V w ∂μ ≤ ∫ w, W w ∂μ :=
  integral_mono_ae hV hW (by filter_upwards [mem_ae_iff.2 hμ] with t ht using h t ht)

/-- The difference of two expectations is bounded by a bound on the difference on the support. -/
theorem process_integral_sub_le {μ : Measure τ} [IsProbabilityMeasure μ] {D : Set τ}
    (hμ : μ Dᶜ = 0) {V W : τ → ℝ} (hV : Integrable V μ) (hW : Integrable W μ) {ε : ℝ}
    (h : ∀ t ∈ D, |V t - W t| ≤ ε) : |∫ w, V w ∂μ - ∫ w, W w ∂μ| ≤ ε := by
  rw [← integral_sub hV hW]
  exact process_abs_integral_le hμ h

/-! ### Equations (3.9.1) and (3.9.2) -/

/-- The supremum in the recursion is an attained maximum. -/
theorem value_isGreatest {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {n i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest ((fun x => P.postValue n i x t) '' P.decisions i t) (P.value n i t) := by
  rw [P.value_eq]
  have hne := (hP.nonempty h1 h2 t ht).image fun x => P.postValue n i x t
  have hfin := (hP.finite h1 h2 t ht).image fun x => P.postValue n i x t
  exact ⟨hne.csSup_mem hfin, fun _ hy => le_csSup hfin.bddAbove hy⟩

/-- **Equation (3.9.1)** (Topkis, p. 164): `f_i(t)` is the maximum of `g_i(x, t)` over the feasible
decisions, and the maximum is attained. -/
theorem equation_3_9_1 {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest ((fun x => P.g k i x t) '' P.decisions i t) (P.f k i t) :=
  value_isGreatest hP h1 h2 ht

/-- **Equation (3.9.2)** (Topkis, p. 164), with the starting value `g_k = r_k`. -/
theorem equation_3_9_2 (P : DecisionModel α τ) (k : ℕ) (x : α) (t : τ) :
    P.g k k x t = P.ret k x t ∧ ∀ i, i < k →
      P.g k i x t = P.ret i x t + P.γ * ∫ w, P.f k (i + 1) w ∂P.trans i x t := by
  constructor
  · rw [DecisionModel.g, Nat.sub_self]
    rfl
  · intro i hi
    rw [DecisionModel.g, show k - i = (k - (i + 1)) + 1 by omega]
    rfl

/-- The set of optimal decisions in state `t` of period `i` (Topkis, p. 164). -/
abbrev optimalDecisions (P : DecisionModel α τ) (k i : ℕ) (t : τ) : Set α :=
  optimalSolutions (P.g k i) (P.decisions i) t

/-- The sets of optimal decisions are nonempty (Topkis, p. 164). -/
theorem claim_3_9_optimal_nonempty {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    (optimalDecisions P k i t).Nonempty := by
  obtain ⟨⟨x, hx, he⟩, hmax⟩ := equation_3_9_1 hP h1 h2 ht
  exact ⟨x, hx, fun y hy => (hmax ⟨y, hy, rfl⟩).trans he.ge⟩

/-- A decision is optimal exactly when it is feasible and attains `f_i(t)`. -/
theorem mem_optimalDecisions_iff {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) {x : α} :
    x ∈ optimalDecisions P k i t ↔ x ∈ P.decisions i t ∧ P.g k i x t = P.f k i t := by
  obtain ⟨⟨y, hy, he⟩, hmax⟩ := equation_3_9_1 hP h1 h2 ht
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, le_antisymm (hmax ⟨x, hx, rfl⟩) (he.ge.trans (h y hy))⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun z hz => (hmax ⟨z, hz, rfl⟩).trans h.ge⟩

/-- Each `f_i` is bounded on the states, in terms of the number of remaining periods. -/
theorem value_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∃ M, ∀ t ∈ P.states i, |P.value n i t| ≤ M := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    refine ⟨M, fun t ht => ?_⟩
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP (n := 0) h1 (by omega) ht
    rw [← he]
    exact hM (x, t) ⟨ht, hx⟩
  | succ n ih =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    obtain ⟨M', hM'⟩ := ih (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun t ht => ?_⟩
    obtain ⟨⟨x, hx, he⟩, -⟩ := value_isGreatest hP (n := n + 1) h1 (by omega) ht
    rw [← he]
    have := hP.probability h1 (by omega) (x, t) ⟨ht, hx⟩
    refine (abs_add_le _ _).trans (add_le_add (hM (x, t) ⟨ht, hx⟩) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 (by omega) (x, t) ⟨ht, hx⟩) hM') hP.γ_nonneg

/-- **Boundedness** (Topkis, p. 164): each `f_i` is bounded on `T_i` and each `g_i` is bounded on
`S_i`. -/
theorem claim_3_9_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : (∃ M, ∀ t ∈ P.states i, |P.f k i t| ≤ M) ∧
      ∃ M, ∀ p ∈ P.graph i, |P.g k i p.1 p.2| ≤ M := by
  refine ⟨value_bounded hP _ h1 (by omega), ?_⟩
  obtain ⟨M, hM⟩ := hP.bounded h1 h2
  rcases h2.eq_or_lt with rfl | h3
  · refine ⟨M, fun p hp => ?_⟩
    rw [(equation_3_9_2 P i p.1 p.2).1]
    exact hM p hp
  · obtain ⟨M', hM'⟩ := value_bounded hP (k - (i + 1)) (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun p hp => ?_⟩
    rw [(equation_3_9_2 P k p.1 p.2).2 i h3]
    have := hP.probability h1 h3 p hp
    refine (abs_add_le _ _).trans (add_le_add (hM p hp) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 h3 p hp) hM') hP.γ_nonneg

/-- The next-period value function is integrable for each feasible pair. -/
theorem value_integrable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + (n + 1) = k) {p : α × τ}
    (hp : p ∈ P.graph i) : Integrable (P.value n (i + 1)) (P.trans i p.1 p.2) := by
  have := hP.probability h1 (by omega) p hp
  obtain ⟨M, hM⟩ := value_bounded hP n (i := i + 1) (by omega) (by omega)
  exact process_integrable (hP.measurable_states (by omega) (by omega))
    (hP.support h1 (by omega) p hp) (hm (by omega) (by omega)) hM

/-! ### Decision rules -/

/-- The expected present value from period `i` on, with `n` periods after period `i`, of using the
decision `δ j t` in state `t` of period `j`. -/
noncomputable def DecisionModel.policyValue (P : DecisionModel α τ) (δ : ℕ → τ → α) :
    ℕ → ℕ → τ → ℝ
  | 0, i, t => P.ret i (δ i t) t
  | n + 1, i, t => P.ret i (δ i t) t +
      P.γ * ∫ w, DecisionModel.policyValue P δ n (i + 1) w ∂P.trans i (δ i t) t

/-- A sequence of decision rules is **admissible** for the horizon `k` if the decisions are feasible
and the resulting expected values are Borel measurable functions of the state. -/
structure IsAdmissible (P : DecisionModel α τ) (k : ℕ) (δ : ℕ → τ → α) : Prop where
  feasible : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t
  measurable : ∀ ⦃n i⦄, 1 ≤ i → i + n = k → Measurable fun t : P.states i => P.policyValue δ n i t

/-- The values of an admissible sequence of decision rules are bounded. -/
theorem policyValue_bounded {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {δ : ℕ → τ → α}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k →
      ∃ M, ∀ t ∈ P.states i, |P.policyValue δ n i t| ≤ M := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    exact ⟨M, fun t ht => hM (δ i t, t) ⟨ht, hδ h1 (by omega) t ht⟩⟩
  | succ n ih =>
    intro i h1 h2
    obtain ⟨M, hM⟩ := hP.bounded h1 (by omega)
    obtain ⟨M', hM'⟩ := ih (i := i + 1) (by omega) (by omega)
    refine ⟨M + P.γ * M', fun t ht => ?_⟩
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, hδ h1 (by omega) t ht⟩
    have := hP.probability h1 (by omega) _ hp
    refine (abs_add_le _ _).trans (add_le_add (hM _ hp) ?_)
    rw [abs_mul, abs_of_nonneg hP.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      (hP.support h1 (by omega) _ hp) hM') hP.γ_nonneg

/-- The next-period value of an admissible sequence of decision rules is integrable. -/
theorem policyValue_integrable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    {δ : ℕ → τ → α} (hδ : IsAdmissible P k δ) {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + (n + 1) = k)
    {p : α × τ} (hp : p ∈ P.graph i) :
    Integrable (P.policyValue δ n (i + 1)) (P.trans i p.1 p.2) := by
  have := hP.probability h1 (by omega) p hp
  obtain ⟨M, hM⟩ := policyValue_bounded hP hδ.feasible n (i := i + 1) (by omega) (by omega)
  exact process_integrable (hP.measurable_states (by omega) (by omega))
    (hP.support h1 (by omega) p hp) (hδ.measurable (by omega) (by omega)) hM

/-- No admissible sequence of decision rules does better than the recursion. -/
theorem policyValue_le_value {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {δ : ℕ → τ → α} (hδ : IsAdmissible P k δ) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.policyValue δ n i t ≤ P.value n i t := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2 t ht
    exact (value_isGreatest hP (n := 0) h1 (by omega) ht).2
      ⟨_, hδ.feasible h1 (by omega) t ht, rfl⟩
  | succ n ih =>
    intro i h1 h2 t ht
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, hδ.feasible h1 (by omega) t ht⟩
    refine le_trans ?_ ((value_isGreatest hP (n := n + 1) h1 (by omega) ht).2 ⟨_, hp.2, rfl⟩)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hP.γ_nonneg)
    exact process_integral_mono (hP.support h1 (by omega) _ hp)
      (policyValue_integrable hP hδ h1 h2 hp) (value_integrable hP hm h1 h2 hp)
      (ih (by omega) (by omega))

/-- Decision rules that choose an optimal decision in each state attain the values of the
recursion. -/
theorem policyValue_eq_value {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {δ : ℕ → τ → α}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.policyValue δ n i t = P.value n i t := by
  have key : ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k → ∀ t ∈ P.states i,
      P.postValue n i (δ i t) t = P.value n i t := by
    intro n i h1 h2 t ht
    have h := ((mem_optimalDecisions_iff hP h1 (by omega) ht).1 (hδ h1 (by omega) t ht)).2
    simpa only [DecisionModel.f, DecisionModel.g, show k - i = n by omega] using h
  intro n
  induction n with
  | zero => exact fun {i} h1 h2 t ht => key 0 h1 h2 t ht
  | succ n ih =>
    intro i h1 h2 t ht
    rw [← key (n + 1) h1 h2 t ht]
    have hp : (δ i t, t) ∈ P.graph i := ⟨ht, (hδ h1 (by omega) t ht).1⟩
    simp only [DecisionModel.policyValue, DecisionModel.postValue]
    rw [process_integral_congr (hP.support h1 (by omega) _ hp)
      (ih (i := i + 1) (by omega) (by omega))]

/-- There is an admissible sequence of decision rules that chooses optimal decisions. -/
theorem exists_optimal_rules {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) (hα : Nonempty α) : ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧
      ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t := by
  have h : ∀ (i : ℕ) (t : τ), ∃ x : α, 1 ≤ i → i ≤ k → t ∈ P.states i →
      x ∈ optimalDecisions P k i t := by
    intro i t
    by_cases hc : 1 ≤ i ∧ i ≤ k ∧ t ∈ P.states i
    · obtain ⟨x, hx⟩ := claim_3_9_optimal_nonempty hP hc.1 hc.2.1 hc.2.2
      exact ⟨x, fun _ _ _ => hx⟩
    · exact ⟨hα.some, fun a b c => absurd ⟨a, b, c⟩ hc⟩
  choose δ hδ using h
  have hδ' : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ optimalDecisions P k i t :=
    fun i h1 h2 t ht => hδ i t h1 h2 ht
  refine ⟨δ, ⟨fun i h1 h2 t ht => (hδ' h1 h2 t ht).1, fun n i h1 h2 => ?_⟩, hδ'⟩
  have : (fun t : P.states i => P.policyValue δ n i t) = fun t : P.states i => P.value n i t :=
    funext fun t => policyValue_eq_value hP hδ' n h1 h2 t t.2
  rw [this]
  exact hm h1 h2

/-- **The meaning of `f_i`** (Topkis, p. 164): `f_i(t)` is the maximum, over all admissible
sequences of decision rules, of the expected present value in period `i` of the returns in periods
`i, …, k` given the state `t` in period `i`. -/
theorem claim_3_9_value_is_maximum {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) {t : τ} (ht : t ∈ P.states i) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧ v = P.policyValue δ (k - i) i t}
      (P.f k i t) := by
  constructor
  · obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rules hP hm ⟨(hP.nonempty h1 h2 t ht).some⟩
    exact ⟨δ, hδ, (policyValue_eq_value hP hopt _ h1 (by omega) t ht).symm⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact policyValue_le_value hP hm hδ _ h1 (by omega) t ht

/-- **The meaning of `g_i`** (Topkis, p. 164): `g_i(x, t)` is the maximum over the decision
rules for the later periods `i + 1, …, k`, given the state `t` and the decision `x` in period
`i < k`. -/
theorem claim_3_9_post_value_is_maximum {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hm : MeasurableValues P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) {p : α × τ}
    (hp : p ∈ P.graph i) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissible P k δ ∧ v = P.ret i p.1 p.2 +
      P.γ * ∫ w, P.policyValue δ (k - (i + 1)) (i + 1) w ∂P.trans i p.1 p.2}
      (P.g k i p.1 p.2) := by
  rw [(equation_3_9_2 P k p.1 p.2).2 i h2]
  constructor
  · obtain ⟨δ, hδ, hopt⟩ := exists_optimal_rules hP hm ⟨p.1⟩
    refine ⟨δ, hδ, ?_⟩
    rw [process_integral_congr (hP.support h1 h2 p hp)
      (policyValue_eq_value hP hopt (k - (i + 1)) (i := i + 1) (by omega) (by omega))]
    rfl
  · rintro _ ⟨δ, hδ, rfl⟩
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hP.γ_nonneg)
    exact process_integral_mono (hP.support h1 h2 p hp)
      (policyValue_integrable hP hδ h1 (by omega) hp)
      (value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp)
      (policyValue_le_value hP hm hδ _ (by omega) (by omega))

/-! ### Measurability from the data -/

/-- **Measurable data** of the process with periods `1, …, k`: for each decision `x`, the set of
states in which `x` is feasible is a Borel set, and on it the return and the probability of each
Borel set in the next period are Borel measurable functions of the state. -/
structure MeasurableData (P : DecisionModel α τ) (k : ℕ) : Prop where
  statesAt : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MeasurableSet (P.statesAt i x)
  ret : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, Measurable fun t : P.statesAt i x => P.ret i x t
  trans : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, Measurable fun t : P.statesAt i x => P.trans i x t

/-- The expected value of a function on the states is measurable in the present state. -/
theorem process_measurable_integral {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k) (x : α) {V : τ → ℝ}
    (hV : Measurable fun t : P.states (i + 1) => V t) :
    Measurable fun t : P.statesAt i x => ∫ w, V w ∂P.trans i x t := by
  have hD := hP.measurable_states (i := i + 1) (by omega) (by omega)
  have hW : Measurable ((P.states (i + 1)).indicator V) := by
    refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
    · convert hV using 1
      ext t
      exact Set.indicator_of_mem t.2 V
    · convert (measurable_const : Measurable fun _ : ((P.states (i + 1))ᶜ : Set τ) => (0 : ℝ))
        using 1
      ext t
      exact Set.indicator_of_notMem t.2 V
  let κ : ProbabilityTheory.Kernel (P.statesAt i x) τ := ⟨fun t => P.trans i x t, hd.trans h1 h2 x⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => hP.probability h1 h2 (x, t) t.2⟩
  have h : StronglyMeasurable fun t => ∫ w, (P.states (i + 1)).indicator V w ∂κ t :=
    hW.stronglyMeasurable.integral_kernel
  convert h.measurable using 1
  ext t
  exact process_integral_congr (hP.support h1 h2 (x, t) t.2) fun w hw =>
    (Set.indicator_of_mem hw V).symm

/-- **Measurability of the value functions** (assumed on p. 159 of Topkis): with measurable data and
all decisions in a countable set `C`, each `f_i` is Borel measurable on `T_i`. -/
theorem claim_3_9_measurable_values {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {C : Set α} (hC : C.Countable)
    (hCX : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ C) :
    MeasurableValues P k := by
  have step : ∀ (n i : ℕ), 1 ≤ i → i ≤ k →
      (∀ x, Measurable fun t : P.statesAt i x => P.postValue n i x t) →
        Measurable fun t : P.states i => P.value n i t := by
    intro n i h1 h2 hg
    refine measurable_of_Ioi fun a => ?_
    have he : (fun t : P.states i => P.value n i t) ⁻¹' Set.Ioi a =
        ⋃ x ∈ C, Subtype.val ⁻¹' (Subtype.val ''
          ((fun t : P.statesAt i x => P.postValue n i x t) ⁻¹' Set.Ioi a)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, exists_prop]
      obtain ⟨⟨x, hx, he⟩, hmax⟩ := value_isGreatest hP (n := n) h1 h2 t.2
      constructor
      · intro h
        exact ⟨x, ⟨hCX h1 h2 t t.2 hx, t.2, hx⟩, h.trans_eq he.symm⟩
      · rintro ⟨y, ⟨-, hy⟩, h⟩
        exact h.trans_le (hmax ⟨y, hy.2, rfl⟩)
    rw [he]
    exact MeasurableSet.biUnion hC fun x _ => measurable_subtype_coe
      ((MeasurableEmbedding.subtype_coe (hd.statesAt h1 h2 x)).measurableSet_image.2
        (hg x measurableSet_Ioi))
  intro n
  induction n with
  | zero => exact fun i h1 h2 => step 0 i h1 (by omega) (hd.ret h1 (by omega))
  | succ n ih =>
    intro i h1 h2
    refine step (n + 1) i h1 (by omega) fun x => ?_
    exact (hd.ret h1 (by omega) x).add
      ((process_measurable_integral hP hd h1 (by omega) x (ih (by omega) (by omega))).const_mul _)

/-- Let all decisions be in a countable set `C`. Decision rules are measurable when each decision is
chosen on a Borel set of states. Their expected values are then Borel measurable functions of the
state. -/
theorem isAdmissible_of_measurable {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k)
    (hd : MeasurableData P k) {C : Set α} (hC : C.Countable)
    (hCX : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ C) {δ : ℕ → τ → α}
    (hf : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, δ i t ∈ P.decisions i t)
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MeasurableSet {t | t ∈ P.states i ∧ δ i t = x}) :
    IsAdmissible P k δ := by
  have step : ∀ (i : ℕ), 1 ≤ i → i ≤ k → ∀ G : α → τ → ℝ,
      (∀ x, Measurable fun t : P.statesAt i x => G x t) →
        Measurable fun t : P.states i => G (δ i t) t := by
    intro i h1 h2 G hG A hA
    have he : (fun t : P.states i => G (δ i t) t) ⁻¹' A =
        ⋃ x ∈ C, Subtype.val ⁻¹' ({t | t ∈ P.states i ∧ δ i t = x} ∩ Subtype.val ''
          ((fun t : P.statesAt i x => G x t) ⁻¹' A)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop]
      constructor
      · intro h
        exact ⟨_, ⟨⟨hCX h1 h2 t t.2 (hf h1 h2 t t.2), t.2⟩, rfl⟩, ⟨t.2, hf h1 h2 t t.2⟩, h⟩
      · rintro ⟨x, ⟨-, rfl⟩, -, h⟩
        exact h
    rw [he]
    exact MeasurableSet.biUnion hC fun x _ => measurable_subtype_coe ((hδ h1 h2 x).inter
      ((MeasurableEmbedding.subtype_coe (hd.statesAt h1 h2 x)).measurableSet_image.2 (hG x hA)))
  refine ⟨hf, fun n => ?_⟩
  induction n with
  | zero => exact fun i h1 h2 => step i h1 (by omega) (P.ret i) (hd.ret h1 (by omega))
  | succ n ih =>
    intro i h1 h2
    refine step i h1 (by omega)
      (fun x t => P.ret i x t + P.γ * ∫ w, P.policyValue δ n (i + 1) w ∂P.trans i x t) fun x => ?_
    exact (hd.ret h1 (by omega) x).add
      ((process_measurable_integral hP hd h1 (by omega) x (ih (by omega) (by omega))).const_mul _)

end Topkis.DynamicStochastic
