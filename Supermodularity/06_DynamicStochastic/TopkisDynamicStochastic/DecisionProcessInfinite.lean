/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import TopkisDynamicStochastic.DecisionProcessMonotone

/-!
# The infinite-horizon stationary process (Topkis, Subsection 3.9.2, pp. 165-166)

The data do not depend on the period, and the discount factor is in `(0, 1)`. The book assumes that
the feasible decisions do not depend on the state either; that is the case of a constant function
`X`, and it is not needed here.

* `stationaryModel`: the process. `claim_3_9_horizon_shift` is `f_{i,k} = f_{i+1,k+1}`, and
  `equation_3_9_3` the recursion (3.9.3).
* `claim_3_9_uniform_convergence`: `f_{1,k}` converges uniformly on the states to
  `stationaryLimit`; `equation_3_9_4` is the optimality equation (3.9.4).
* `claim_3_9_blackwell`: the limit is the maximal expected present value over all sequences of
  measurable decision rules (the book cites Blackwell 1965), and `claim_3_9_stationary_optimal`: a
  stationary decision rule is optimal exactly when it chooses maximizers of (3.9.5).
* `claim_3_9_limit_increasing`, `claim_3_9_limit_supermodular`, `claim_3_9_infinite_decisions`: the
  infinite-horizon form of Theorem 3.9.2.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α τ : Type*} [MeasurableSpace τ]

/-- The stationary process with states `T`, feasible decisions `X t`, return `r x t`, distribution
`F x t` of the next state and discount factor `γ` (Topkis, pp. 165-166). -/
def stationaryModel (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ) (F : α → τ → Measure τ) (γ : ℝ) :
    DecisionModel α τ where
  states _ := T
  decisions _ := X
  ret _ := r
  trans _ := F
  γ := γ

/-- In a stationary process the value depends on the number of remaining periods only. -/
theorem stationary_value_eq (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ) (F : α → τ → Measure τ)
    (γ : ℝ) : ∀ n i j : ℕ,
      (stationaryModel T X r F γ).value n i = (stationaryModel T X r F γ).value n j := by
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i j
    ext t
    simp only [DecisionModel.value]
    rw [ih (i + 1) (j + 1)]
    rfl

/-- **Horizon shift** (Topkis, p. 166): `f_{i,k}(t) = f_{i+1,k+1}(t)`. -/
theorem claim_3_9_horizon_shift (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (k i : ℕ) :
    (stationaryModel T X r F γ).f k i = (stationaryModel T X r F γ).f (k + 1) (i + 1) := by
  ext t
  rw [DecisionModel.f, DecisionModel.f, Nat.add_sub_add_right,
    stationary_value_eq T X r F γ (k - i) i (i + 1)]

/-- **Equation (3.9.3)** (Topkis, p. 166): the recursion on the number of periods, with an attained
maximum. -/
theorem equation_3_9_3 {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ} {F : α → τ → Measure τ}
    {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k) {k : ℕ} (hk : 2 ≤ k) {t : τ}
    (ht : t ∈ T) :
    IsGreatest ((fun x => r x t + γ * ∫ w, (stationaryModel T X r F γ).f (k - 1) 1 w ∂F x t) '' X t)
      ((stationaryModel T X r F γ).f k 1 t) := by
  have h := equation_3_9_1 (hP k) le_rfl (by omega) (t := t) ht
  simp only [(equation_3_9_2 _ k _ t).2 1 (by omega)] at h
  have h2 := claim_3_9_horizon_shift T X r F γ (k - 1) 1
  rw [show k - 1 + 1 = k by omega] at h2
  rw [h2]
  exact h

/-! ### Convergence -/

/-- The difference of two present values with the same current return. -/
theorem process_sub_form (a c u v : ℝ) : (a + c * u) - (a + c * v) = c * (u - v) := by ring

/-- The maxima of two functions differ by at most the largest difference of the functions. -/
theorem process_max_sub_le {X : Set α} {a b : α → ℝ} {A B ε : ℝ} (hA : IsGreatest (a '' X) A)
    (hB : IsGreatest (b '' X) B) (h : ∀ x ∈ X, |a x - b x| ≤ ε) : |A - B| ≤ ε := by
  obtain ⟨⟨x, hx, rfl⟩, hA'⟩ := hA
  obtain ⟨⟨y, hy, rfl⟩, hB'⟩ := hB
  have h1 := abs_le.1 (h x hx)
  have h2 := abs_le.1 (h y hy)
  have h3 := hA' ⟨y, hy, rfl⟩
  have h4 := hB' ⟨x, hx, rfl⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Successive values differ by a geometrically decreasing amount. -/
theorem stationary_value_sub_le {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) : ∃ C, ∀ n, ∀ t ∈ T,
      |(stationaryModel T X r F γ).value n 1 t - (stationaryModel T X r F γ).value (n + 1) 1 t| ≤
        C * γ ^ n := by
  set P := stationaryModel T X r F γ with hPdef
  have hγ : 0 ≤ γ := (hP 1).γ_nonneg
  obtain ⟨M, hM⟩ := value_bounded (hP 1) 0 (i := 1) le_rfl (by omega)
  refine ⟨γ * M, fun n => ?_⟩
  induction n with
  | zero =>
    intro t ht
    refine process_max_sub_le (value_isGreatest (hP 2) (n := 0) le_rfl (by omega) ht)
      (value_isGreatest (hP 2) (n := 1) le_rfl (by omega) ht) fun x hx => ?_
    have := (hP 2).probability le_rfl (by omega) (x, t) ⟨ht, hx⟩
    have h1 : P.postValue 0 1 x t - P.postValue 1 1 x t =
        -(γ * ∫ w, P.value 0 1 w ∂F x t) := by
      rw [stationary_value_eq T X r F γ 0 1 2]
      exact sub_add_cancel_left _ _
    rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (process_abs_integral_le
      ((hP 2).support le_rfl (by omega) (x, t) ⟨ht, hx⟩) hM) hγ
  | succ n ih =>
    intro t ht
    refine process_max_sub_le (value_isGreatest (hP (n + 3)) (n := n + 1) le_rfl (by omega) ht)
      (value_isGreatest (hP (n + 3)) (n := n + 2) le_rfl (by omega) ht) fun x hx => ?_
    have hp : (x, t) ∈ P.graph 1 := ⟨ht, hx⟩
    have := (hP 2).probability le_rfl (by omega) (x, t) hp
    have i1 := value_integrable (hP (n + 2)) (hm (n + 2)) (n := n) le_rfl (by omega) hp
    have i2 := value_integrable (hP (n + 3)) (hm (n + 3)) (n := n + 1) le_rfl (by omega) hp
    have h1 : P.postValue (n + 1) 1 x t - P.postValue (n + 2) 1 x t =
        γ * (∫ w, P.value n 2 w ∂F x t - ∫ w, P.value (n + 1) 2 w ∂F x t) := by
      exact process_sub_form (r x t) γ _ _
    rw [h1, abs_mul, abs_of_nonneg hγ]
    refine (mul_le_mul_of_nonneg_left (process_integral_sub_le
      ((hP 2).support le_rfl (by omega) (x, t) hp) i1 i2 fun w hw => ?_) hγ).trans_eq
      (show γ * (γ * M * γ ^ n) = γ * M * γ ^ (n + 1) by ring)
    have := ih w hw
    rwa [stationary_value_eq T X r F γ n 1 2, stationary_value_eq T X r F γ (n + 1) 1 2] at this

/-- The limit `f(t)` of the maximal values `f_{1,k}(t)` as the number `k` of periods goes to
infinity (Topkis, p. 166). -/
noncomputable def stationaryLimit (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (t : τ) : ℝ :=
  Filter.limUnder Filter.atTop fun n => (stationaryModel T X r F γ).value n 1 t

/-- Geometric rate of convergence of the values, uniformly on the states. -/
theorem stationary_rate {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    ∃ C, ∀ n, ∀ t ∈ T,
      |(stationaryModel T X r F γ).value n 1 t - stationaryLimit T X r F γ t| ≤ C * γ ^ n := by
  obtain ⟨C, hC⟩ := stationary_value_sub_le hP hm
  refine ⟨C / (1 - γ), fun n t ht => ?_⟩
  have h0 : ∀ n, dist ((stationaryModel T X r F γ).value n 1 t)
      ((stationaryModel T X r F γ).value (n + 1) 1 t) ≤ C * γ ^ n := fun n => hC n t ht
  have h2 := dist_le_of_le_geometric_of_tendsto γ C hγ h0
    (cauchySeq_of_le_geometric γ C hγ h0).tendsto_limUnder n
  rw [Real.dist_eq] at h2
  exact h2.trans_eq (by ring)

/-- The values converge to the limit in each state. -/
theorem stationary_tendsto {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T) :
    Filter.Tendsto (fun n => (stationaryModel T X r F γ).value n 1 t) Filter.atTop
      (nhds (stationaryLimit T X r F γ t)) := by
  obtain ⟨C, hC⟩ := stationary_value_sub_le hP hm
  have h0 : ∀ n, dist ((stationaryModel T X r F γ).value n 1 t)
      ((stationaryModel T X r F γ).value (n + 1) 1 t) ≤ C * γ ^ n := fun n => hC n t ht
  exact (cauchySeq_of_le_geometric γ C hγ h0).tendsto_limUnder

/-- **Uniform convergence** (Topkis, p. 166): the maximal values `f_{1,k}` converge uniformly on the
set of states as `k` goes to infinity. -/
theorem claim_3_9_uniform_convergence {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    TendstoUniformlyOn (fun k => (stationaryModel T X r F γ).f k 1) (stationaryLimit T X r F γ)
      Filter.atTop T := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  have h0 : Filter.Tendsto (fun k : ℕ => C * γ ^ (k - 1)) Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hP 1).γ_nonneg hγ).comp
      (Filter.tendsto_sub_atTop_nat 1)).const_mul C
    rw [mul_zero] at this
    exact this
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h0.eventually_lt_const hε] with k hk t ht
  rw [dist_comm, Real.dist_eq]
  exact (hC (k - 1) t ht).trans_lt hk

/-- The limit is Borel measurable on the states. -/
theorem stationaryLimit_measurable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    Measurable fun t : T => stationaryLimit T X r F γ t :=
  measurable_of_tendsto_metrizable (fun n => hm (1 + n) (n := n) (i := 1) le_rfl rfl)
    (tendsto_pi_nhds.2 fun t => stationary_tendsto hP hm hγ t.2)

/-- The limit is bounded on the states. -/
theorem stationaryLimit_bounded {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) :
    ∃ M, ∀ t ∈ T, |stationaryLimit T X r F γ t| ≤ M := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  obtain ⟨M, hM⟩ := value_bounded (hP 1) 0 (i := 1) le_rfl (by omega)
  refine ⟨M + C, fun t ht => ?_⟩
  have h1 := abs_le.1 (hC 0 t ht)
  have h2 := abs_le.1 (hM t ht)
  rw [pow_zero, mul_one] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The limit is integrable with respect to the distribution of the next state. -/
theorem stationaryLimit_integrable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T)
    {x : α} (hx : x ∈ X t) : Integrable (stationaryLimit T X r F γ) (F x t) := by
  have := (hP 2).probability le_rfl (by omega) (x, t) ⟨ht, hx⟩
  obtain ⟨M, hM⟩ := stationaryLimit_bounded hP hm hγ
  exact process_integrable ((hP 1).measurable_states le_rfl le_rfl)
    ((hP 2).support le_rfl (by omega) (x, t) ⟨ht, hx⟩) (stationaryLimit_measurable hP hm hγ) hM

/-- The function `g(x, t) = r(x, t) + γ ∫ f(w) dF_{x,t}(w)` of equation (3.9.5) (Topkis, p. 166). -/
noncomputable def stationaryPost (T : Set τ) (X : τ → Set α) (r : α → τ → ℝ)
    (F : α → τ → Measure τ) (γ : ℝ) (x : α) (t : τ) : ℝ :=
  r x t + γ * ∫ w, stationaryLimit T X r F γ w ∂F x t

/-- **Equation (3.9.4)**, the optimality equation (Topkis, p. 166): the limit `f(t)` is the attained
maximum of `r(x, t) + γ ∫ f(w) dF_{x,t}(w)` over the feasible decisions. -/
theorem equation_3_9_4 {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {t : τ} (ht : t ∈ T) :
    IsGreatest ((fun x => stationaryPost T X r F γ x t) '' X t) (stationaryLimit T X r F γ t) := by
  obtain ⟨C, hC⟩ := stationary_rate hP hm hγ
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  have hne := ((hP 1).nonempty le_rfl le_rfl t ht).image fun x => stationaryPost T X r F γ x t
  have hfin := ((hP 1).finite le_rfl le_rfl t ht).image fun x => stationaryPost T X r F γ x t
  have hA : IsGreatest ((fun x => stationaryPost T X r F γ x t) '' X t)
      (sSup ((fun x => stationaryPost T X r F γ x t) '' X t)) :=
    ⟨hne.csSup_mem hfin, fun _ hy => le_csSup hfin.bddAbove hy⟩
  have hclose : ∀ n, |(stationaryModel T X r F γ).value (n + 1) 1 t -
      sSup ((fun x => stationaryPost T X r F γ x t) '' X t)| ≤ γ * (C * γ ^ n) := by
    intro n
    refine process_max_sub_le (value_isGreatest (hP (n + 2)) (n := n + 1) le_rfl (by omega) ht) hA
      fun x hx => ?_
    have hp : (x, t) ∈ (stationaryModel T X r F γ).graph 1 := ⟨ht, hx⟩
    have := (hP 2).probability le_rfl (by omega) (x, t) hp
    have i1 := value_integrable (hP (n + 2)) (hm (n + 2)) (n := n) le_rfl (by omega) hp
    have h1 : (stationaryModel T X r F γ).postValue (n + 1) 1 x t - stationaryPost T X r F γ x t =
        γ * (∫ w, (stationaryModel T X r F γ).value n 2 w ∂F x t -
          ∫ w, stationaryLimit T X r F γ w ∂F x t) := by
      exact process_sub_form (r x t) γ _ _
    rw [h1, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (process_integral_sub_le
      ((hP 2).support le_rfl (by omega) (x, t) hp) i1 (stationaryLimit_integrable hP hm hγ ht hx)
      fun w hw => ?_) hγ0
    rw [← stationary_value_eq T X r F γ n 1 2]
    exact hC n w hw
  have h0 : Filter.Tendsto (fun n : ℕ => γ * (C * γ ^ n)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ).const_mul C).const_mul γ
  have h1 : Filter.Tendsto (fun n => (stationaryModel T X r F γ).value (n + 1) 1 t) Filter.atTop
      (nhds (sSup ((fun x => stationaryPost T X r F γ x t) '' X t))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).trans_le (hclose n)) h0
  rwa [tendsto_nhds_unique
    ((Filter.tendsto_add_atTop_iff_nat 1).2 (stationary_tendsto hP hm hγ ht)) h1]

/-! ### The value over infinitely many periods -/

/-- A sequence of decision rules is **admissible for the infinite horizon** if it is admissible for
each finite horizon. -/
def IsAdmissibleForever (P : DecisionModel α τ) (δ : ℕ → τ → α) : Prop := ∀ k, IsAdmissible P k δ

/-- `v` is the **expected present value over infinitely many periods** of the decision rules `δ`
when the state in period 1 is `t`: the limit of the values over the first `n + 1` periods. -/
def HasInfiniteValue (P : DecisionModel α τ) (δ : ℕ → τ → α) (t : τ) (v : ℝ) : Prop :=
  Filter.Tendsto (fun n => P.policyValue δ n 1 t) Filter.atTop (nhds v)

/-- The values of the first `n + 1` periods of admissible decision rules form a Cauchy sequence, so
that the value over infinitely many periods exists. -/
theorem claim_3_9_infinite_value_exists {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hγ : γ < 1) {δ : ℕ → τ → α} (hδ : IsAdmissibleForever (stationaryModel T X r F γ) δ) {t : τ}
    (ht : t ∈ T) : ∃ v, HasInfiniteValue (stationaryModel T X r F γ) δ t v := by
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  obtain ⟨M, hM⟩ := (hP 1).bounded le_rfl le_rfl
  have key : ∀ n i, 1 ≤ i → ∀ t ∈ T, |(stationaryModel T X r F γ).policyValue δ n i t -
      (stationaryModel T X r F γ).policyValue δ (n + 1) i t| ≤ γ * M * γ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i hi t ht
      have hp : (δ i t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have h1 : (stationaryModel T X r F γ).policyValue δ 0 i t -
          (stationaryModel T X r F γ).policyValue δ (0 + 1) i t =
          -(γ * ∫ w, (stationaryModel T X r F γ).policyValue δ 0 (i + 1) w ∂F (δ i t) t) :=
        sub_add_cancel_left _ _
      rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ0, pow_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (process_abs_integral_le
        ((hP (i + 1)).support hi (by omega) _ hp) fun w hw => ?_) hγ0
      exact hM (δ (i + 1) w, w) ⟨hw, (hδ (i + 1)).feasible (by omega) le_rfl w hw⟩
    | succ n ih =>
      intro i hi t ht
      have hp : (δ i t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have i1 := policyValue_integrable (hP (i + (n + 1))) (hδ _) (n := n) hi rfl hp
      have i2 := policyValue_integrable (hP (i + (n + 1 + 1))) (hδ _) (n := n + 1) hi rfl hp
      have h1 : (stationaryModel T X r F γ).policyValue δ (n + 1) i t -
          (stationaryModel T X r F γ).policyValue δ (n + 1 + 1) i t =
          γ * (∫ w, (stationaryModel T X r F γ).policyValue δ n (i + 1) w ∂F (δ i t) t -
            ∫ w, (stationaryModel T X r F γ).policyValue δ (n + 1) (i + 1) w ∂F (δ i t) t) := by
        exact process_sub_form (r (δ i t) t) γ _ _
      rw [h1, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (process_integral_sub_le
        ((hP (i + 1)).support hi (by omega) _ hp) i1 i2 fun w hw => ih (i + 1) (by omega) w hw)
        hγ0).trans_eq (by ring)
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric γ (γ * M) hγ fun n => key n 1 le_rfl t ht)

/-- No admissible sequence of decision rules has a value over infinitely many periods above the
limit `f(t)`. -/
theorem infinite_value_le {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {δ : ℕ → τ → α}
    (hδ : IsAdmissibleForever (stationaryModel T X r F γ) δ) {t : τ} (ht : t ∈ T) {v : ℝ}
    (hv : HasInfiniteValue (stationaryModel T X r F γ) δ t v) : v ≤ stationaryLimit T X r F γ t :=
  le_of_tendsto_of_tendsto' hv (stationary_tendsto hP hm hγ ht) fun n =>
    policyValue_le_value (hP (1 + n)) (hm _) (hδ _) n le_rfl rfl t ht

/-- The value `V` of an admissible stationary decision rule satisfies `V = r + γ ∫ V dF` along the
rule, and a bounded measurable solution of this equation is the value. -/
theorem stationary_rule_value {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hγ : γ < 1) {d : τ → α} (hδ : IsAdmissibleForever (stationaryModel T X r F γ) fun _ => d)
    {V : τ → ℝ} (hVm : Measurable fun t : T => V t) {M : ℝ} (hVb : ∀ t ∈ T, |V t| ≤ M)
    (hV : ∀ t ∈ T, V t = r (d t) t + γ * ∫ w, V w ∂F (d t) t) {t : τ} (ht : t ∈ T) :
    HasInfiniteValue (stationaryModel T X r F γ) (fun _ => d) t (V t) := by
  have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
  have key : ∀ n i, 1 ≤ i → ∀ t ∈ T,
      |(stationaryModel T X r F γ).policyValue (fun _ => d) n i t - V t| ≤ γ * M * γ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i hi t ht
      have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph 1 :=
        ⟨ht, (hδ 1).feasible le_rfl le_rfl t ht⟩
      have := (hP 2).probability le_rfl (by omega) _ hp
      have h1 : (stationaryModel T X r F γ).policyValue (fun _ => d) 0 i t - V t =
          -(γ * ∫ w, V w ∂F (d t) t) := by
        rw [hV t ht]
        exact sub_add_cancel_left _ _
      rw [h1, abs_neg, abs_mul, abs_of_nonneg hγ0, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (process_abs_integral_le
        ((hP 2).support le_rfl (by omega) _ hp) hVb) hγ0
    | succ n ih =>
      intro i hi t ht
      have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph i :=
        ⟨ht, (hδ i).feasible hi le_rfl t ht⟩
      have := (hP (i + 1)).probability hi (by omega) _ hp
      have hs := (hP (i + 1)).support hi (by omega) _ hp
      have i1 := policyValue_integrable (hP (i + (n + 1))) (hδ _) (n := n) hi rfl hp
      have i2 : Integrable V (F (d t) t) :=
        process_integrable ((hP 1).measurable_states le_rfl le_rfl) hs hVm hVb
      have h1 : (stationaryModel T X r F γ).policyValue (fun _ => d) (n + 1) i t - V t =
          γ * (∫ w, (stationaryModel T X r F γ).policyValue (fun _ => d) n (i + 1) w ∂F (d t) t -
            ∫ w, V w ∂F (d t) t) := by
        rw [hV t ht]
        exact process_sub_form (r (d t) t) γ _ _
      rw [h1, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (process_integral_sub_le hs i1 i2
        fun w hw => ih (i + 1) (by omega) w hw) hγ0).trans_eq (by ring)
  rw [HasInfiniteValue, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (Real.dist_eq _ _).trans_le (key n 1 le_rfl t ht)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ).const_mul (γ * M)

/-- **Optimal stationary decision rules** (Topkis, p. 166): the set of optimal decisions in each
period, given the state `t`, is the set of maximizers of `g(x, t)`. Precisely, an admissible
stationary decision rule attains the maximal value `f(t)` in each state if and only if it chooses a
maximizer of `g(·, t)` in each state. -/
theorem claim_3_9_stationary_optimal {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) {d : τ → α}
    (hδ : IsAdmissibleForever (stationaryModel T X r F γ) fun _ => d) :
    (∀ t ∈ T, HasInfiniteValue (stationaryModel T X r F γ) (fun _ => d) t
      (stationaryLimit T X r F γ t)) ↔
      ∀ t ∈ T, d t ∈ optimalSolutions (stationaryPost T X r F γ) X t := by
  constructor
  · intro h t ht
    have hdt : d t ∈ X t := (hδ 1).feasible le_rfl le_rfl t ht
    have hp : (d t, t) ∈ (stationaryModel T X r F γ).graph 1 := ⟨ht, hdt⟩
    have hprob : IsProbabilityMeasure (F (d t) t) := (hP 2).probability le_rfl (by omega) _ hp
    have hs := (hP 2).support le_rfl (by omega) _ hp
    obtain ⟨M, hM⟩ := (hP 1).bounded le_rfl le_rfl
    have hγ0 : 0 ≤ γ := (hP 1).γ_nonneg
    -- the values of the stationary rule do not depend on the period
    have hshift : ∀ n i j, (stationaryModel T X r F γ).policyValue (fun _ => d) n i =
        (stationaryModel T X r F γ).policyValue (fun _ => d) n j := by
      intro n
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro i j
        ext s
        simp only [DecisionModel.policyValue]
        rw [ih (i + 1) (j + 1)]
        rfl
    -- uniform bound on the values of the rule
    have hbound : ∀ n i, 1 ≤ i → ∀ s ∈ T,
        |(stationaryModel T X r F γ).policyValue (fun _ => d) n i s| ≤ |M| / (1 - γ) := by
      have h1 : 0 < 1 - γ := by linarith
      have h2 : |M| ≤ |M| / (1 - γ) := by
        rw [le_div_iff₀ h1]
        nlinarith [abs_nonneg M]
      intro n
      induction n with
      | zero =>
        intro i hi s hs
        have hq : (d s, s) ∈ (stationaryModel T X r F γ).graph 1 :=
          ⟨hs, (hδ 1).feasible le_rfl le_rfl s hs⟩
        exact ((hM _ hq).trans (le_abs_self M)).trans h2
      | succ n ih =>
        intro i hi s hs
        have hq : (d s, s) ∈ (stationaryModel T X r F γ).graph 1 :=
          ⟨hs, (hδ 1).feasible le_rfl le_rfl s hs⟩
        have := (hP 2).probability le_rfl (by omega) _ hq
        have h3 : |M| + γ * (|M| / (1 - γ)) = |M| / (1 - γ) := by
          field_simp
          ring
        rw [← h3]
        refine (abs_add_le _ _).trans (add_le_add ((hM _ hq).trans (le_abs_self M)) ?_)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (stationaryModel T X r F γ).γ from hγ0)]
        exact mul_le_mul_of_nonneg_left (process_abs_integral_le
          ((hP 2).support le_rfl (by omega) _ hq) (ih (i + 1) (by omega))) hγ0
    have hlim : Filter.Tendsto
        (fun n => ∫ w, (stationaryModel T X r F γ).policyValue (fun _ => d) n 2 w ∂F (d t) t)
        Filter.atTop (nhds (∫ w, stationaryLimit T X r F γ w ∂F (d t) t)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |M| / (1 - γ))
        (fun n => (policyValue_integrable (hP (1 + (n + 1))) (hδ _) (n := n) le_rfl rfl
          hp).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [mem_ae_iff.2 hs] with w hw using hbound n 2 (by omega) w hw
      · filter_upwards [mem_ae_iff.2 hs] with w hw
        have := h w hw
        rw [HasInfiniteValue] at this
        simpa only [hshift _ 1 2] using this
    have h3 : Filter.Tendsto
        (fun n => (stationaryModel T X r F γ).policyValue (fun _ => d) (n + 1) 1 t) Filter.atTop
        (nhds (stationaryPost T X r F γ (d t) t)) :=
      (hlim.const_mul γ).const_add (r (d t) t)
    have h4 := tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).2 (h t ht)) h3
    refine ⟨hdt, fun y hy => ?_⟩
    exact ((equation_3_9_4 hP hm hγ ht).2 ⟨y, hy, rfl⟩).trans h4.le
  · intro h t ht
    obtain ⟨M, hM⟩ := stationaryLimit_bounded hP hm hγ
    refine stationary_rule_value hP hγ hδ (stationaryLimit_measurable hP hm hγ) hM
      (fun s hs => ?_) ht
    obtain ⟨⟨x, hx, he⟩, hmax⟩ := equation_3_9_4 hP hm hγ hs
    exact le_antisymm (he.ge.trans ((h s hs).2 x hx)) (hmax ⟨d s, (h s hs).1, rfl⟩)

/-- The set of states in which a given decision is a maximizer of `g(·, t)` is a Borel set. -/
theorem stationary_optimal_measurable {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1) (y : α) :
    MeasurableSet {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} := by
  obtain ⟨D, hD⟩ : ∃ D : Set τ, D = (stationaryModel T X r F γ).statesAt 1 y := ⟨_, rfl⟩
  have hDT : ∀ t ∈ D, t ∈ T ∧ y ∈ X t := fun t ht => by rwa [hD] at ht
  have hTD : ∀ t ∈ T, y ∈ X t → t ∈ D := fun t h1 h2 => by
    rw [hD]
    exact ⟨h1, h2⟩
  have hDm : MeasurableSet D := by
    rw [hD]
    exact (hd 1).statesAt (i := 1) le_rfl le_rfl y
  have hr : Measurable fun t : D => r y t := by
    subst hD
    exact (hd 1).ret (i := 1) le_rfl le_rfl y
  have hi : Measurable fun t : D => ∫ w, stationaryLimit T X r F γ w ∂F y t := by
    subst hD
    exact process_measurable_integral (hP 2) (hd 2) (i := 1) le_rfl (by omega) y
      (stationaryLimit_measurable hP hm hγ)
  have h1 : Measurable fun t : D => stationaryPost T X r F γ y t := hr.add (hi.const_mul γ)
  have hι : Measurable fun t : D => (⟨t, (hDT t t.2).1⟩ : T) := measurable_subtype_coe.subtype_mk
  obtain ⟨L, hL⟩ : ∃ L, L = stationaryLimit T X r F γ := ⟨_, rfl⟩
  have h0 : Measurable fun t : T => L t := by
    rw [hL]
    exact stationaryLimit_measurable hP hm hγ
  have h2 : Measurable fun t : D => L t := h0.comp hι
  rw [hL] at h2
  have h3 := (MeasurableEmbedding.subtype_coe hDm).measurableSet_image.2
    (measurableSet_eq_fun h1 h2)
  have he : {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} = Subtype.val ''
      {t : D | stationaryPost T X r F γ y t = stationaryLimit T X r F γ t} := by
    ext t
    constructor
    · rintro ⟨ht, hy, hmax⟩
      obtain ⟨⟨z, hz, h4⟩, hmax'⟩ := equation_3_9_4 hP hm hγ ht
      exact ⟨⟨t, hTD t ht hy⟩, le_antisymm (hmax' ⟨y, hy, rfl⟩) (h4.ge.trans (hmax z hz)), rfl⟩
    · rintro ⟨⟨t, htD⟩, h4, rfl⟩
      obtain ⟨ht, hy⟩ := hDT t htD
      exact ⟨ht, hy, fun z hz => ((equation_3_9_4 hP hm hγ ht).2 ⟨z, hz, rfl⟩).trans h4.ge⟩
  rw [he]
  exact h3

/-- With measurable data and decisions in a countable set there is an admissible stationary decision
rule that chooses a maximizer of `g(·, t)` in each state. -/
theorem exists_stationary_rule {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k) (hγ : γ < 1) {C : Set α}
    (hC : C.Countable) (hCX : ∀ t ∈ T, X t ⊆ C) (hα : Nonempty α) :
    ∃ d : τ → α, IsAdmissibleForever (stationaryModel T X r F γ) (fun _ => d) ∧
      ∀ t ∈ T, d t ∈ optimalSolutions (stationaryPost T X r F γ) X t := by
  have hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k := fun k =>
    claim_3_9_measurable_values (hP k) (hd k) hC fun _ _ _ => hCX
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 hC
  have hopt : ∀ t ∈ T, (optimalSolutions (stationaryPost T X r F γ) X t).Nonempty := by
    intro t ht
    obtain ⟨⟨x, hx, h1⟩, hmax⟩ := equation_3_9_4 hP hm hγ ht
    exact ⟨x, hx, fun y hy => (hmax ⟨y, hy, rfl⟩).trans h1.ge⟩
  -- the maximizer with the smallest index
  have h : ∀ t, ∃ x : α, t ∈ T → x ∈ optimalSolutions (stationaryPost T X r F γ) X t ∧
      ∀ y ∈ optimalSolutions (stationaryPost T X r F γ) X t, e x ≤ e y := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _ e
        (((hP 1).finite le_rfl le_rfl t ht).subset fun x hx => hx.1) (hopt t ht)
      exact ⟨x, fun _ => ⟨hx, hmin⟩⟩
    · exact ⟨hα.some, fun h => absurd h ht⟩
  choose d hd' using h
  refine ⟨d, fun k => ?_, fun t ht => (hd' t ht).1⟩
  refine isAdmissible_of_measurable (hP k) (hd k) hC (fun _ _ _ => hCX)
    (fun i _ _ t ht => (hd' t ht).1.1) fun i _ _ x => ?_
  have hO := stationary_optimal_measurable hP hd hm hγ
  by_cases hxC : x ∈ C
  swap
  · convert MeasurableSet.empty (α := τ) using 1
    refine Set.eq_empty_of_forall_notMem fun t ht => hxC ?_
    exact ht.2 ▸ hCX t ht.1 (hd' t ht.1).1.1
  have hset : {t | t ∈ T ∧ d t = x} =
      {t | t ∈ T ∧ x ∈ optimalSolutions (stationaryPost T X r F γ) X t} \
        ⋃ y ∈ C ∩ {y | e y < e x},
          {t | t ∈ T ∧ y ∈ optimalSolutions (stationaryPost T X r F γ) X t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, not_exists]
    constructor
    · rintro ⟨ht, rfl⟩
      exact ⟨⟨ht, (hd' t ht).1⟩, fun y hy h => absurd ((hd' t ht).2 y h.2) (not_le.2 hy.2)⟩
    · rintro ⟨⟨ht, hx⟩, hno⟩
      have h1 := (hd' t ht).2 x hx
      have h2 : d t ∈ C := hCX t ht (hd' t ht).1.1
      rcases h1.eq_or_lt with h3 | h3
      · exact ⟨ht, he h2 hxC h3⟩
      · exact absurd ⟨ht, (hd' t ht).1⟩ (hno (d t) ⟨h2, h3⟩)
  have hres := (hO x).diff (MeasurableSet.biUnion
    (hC.mono (Set.inter_subset_left (t := {y | e y < e x}))) fun y _ => hO y)
  rw [← hset] at hres
  exact hres

/-- **Blackwell's theorem** as the book uses it (Topkis, p. 166): the limit `f(t)` is the maximum,
over all admissible sequences of decision rules, of the expected present value in period 1 of all
returns when the process begins in state `t`. The maximum is attained by one stationary decision
rule for all states. The decisions are assumed to be in a countable set (the book has one finite set
`X`) and the data to be measurable. -/
theorem claim_3_9_blackwell {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hd : ∀ k, MeasurableData (stationaryModel T X r F γ) k) (hγ : γ < 1) {C : Set α}
    (hC : C.Countable) (hCX : ∀ t ∈ T, X t ⊆ C) {t : τ} (ht : t ∈ T) :
    IsGreatest {v | ∃ δ : ℕ → τ → α, IsAdmissibleForever (stationaryModel T X r F γ) δ ∧
      HasInfiniteValue (stationaryModel T X r F γ) δ t v} (stationaryLimit T X r F γ t) := by
  have hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k := fun k =>
    claim_3_9_measurable_values (hP k) (hd k) hC fun _ _ _ => hCX
  constructor
  · obtain ⟨d, hd1, hd2⟩ := exists_stationary_rule hP hd hγ hC hCX
      ⟨((hP 1).nonempty le_rfl le_rfl t ht).some⟩
    exact ⟨fun _ => d, hd1, (claim_3_9_stationary_optimal hP hm hγ hd1).2 hd2 t ht⟩
  · rintro v ⟨δ, hδ, hv⟩
    exact infinite_value_le hP hm hγ hδ ht hv

/-! ### Monotone optimal decisions -/

/-- **The infinite-horizon value is increasing** (Topkis, p. 166), under the hypotheses of Lemma
3.9.4. -/
theorem claim_3_9_limit_increasing [TopologicalSpace τ] [PolishSpace τ] [BorelSpace τ]
    [Preorder τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hI : ∀ k, IncreasingModel (stationaryModel T X r F γ) k) :
    MonotoneOn (stationaryLimit T X r F γ) T := fun _ hs _ ht hst =>
  le_of_tendsto_of_tendsto' (stationary_tendsto hP hm hγ hs) (stationary_tendsto hP hm hγ ht)
    fun n => (value_monotone (hP (1 + n)) (hm _) (hI _) n le_rfl rfl).2 hs ht hst

/-- **The infinite-horizon value is supermodular** (Topkis, p. 166), under the hypotheses of Theorem
3.9.2. The book writes "on `S`" for the set `T` of states. -/
theorem claim_3_9_limit_supermodular [Lattice α] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hS : ∀ k, SupermodularModel (stationaryModel T X r F γ) k) :
    SupermodularOn (stationaryLimit T X r F γ) T := by
  have hT : IsSublattice T := by
    have h1 := (hS 1).sublattice (i := 1) le_rfl le_rfl
    have himg : Prod.snd '' (stationaryModel T X r F γ).graph 1 = T :=
      image_snd_graph (hP 1) le_rfl le_rfl
    rw [← himg]
    exact ⟨by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p ⊔ q, h1.supClosed hp hq, rfl⟩, by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p ⊓ q, h1.infClosed hp hq, rfl⟩⟩
  refine lemma_2_6_1_c hT (F := fun n => (stationaryModel T X r F γ).value n 1) (fun n => ?_)
    fun t ht => stationary_tendsto hP hm hγ ht
  have := theorem_3_9_2_b (hP (1 + n)) (hm _) (hS _) (i := 1) le_rfl (by omega)
  have he : (stationaryModel T X r F γ).f (1 + n) 1 = (stationaryModel T X r F γ).value n 1 := by
    ext t
    rw [DecisionModel.f, Nat.add_sub_cancel_left]
  rw [he] at this
  exact this

/-- **Monotone optimal decisions over an infinite horizon** (Topkis, p. 166): under the hypotheses
of Theorem 3.9.2 the function `g(x, t)` of (3.9.5) is supermodular on `S`, the set of its maximizers
over the feasible decisions is increasing in the state, and there are a greatest and a least
maximizer in each state, both increasing in the state. -/
theorem claim_3_9_infinite_decisions [Lattice α] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {T : Set τ} {X : τ → Set α} {r : α → τ → ℝ}
    {F : α → τ → Measure τ} {γ : ℝ} (hP : ∀ k, IsRegular (stationaryModel T X r F γ) k)
    (hm : ∀ k, MeasurableValues (stationaryModel T X r F γ) k) (hγ : γ < 1)
    (hS : ∀ k, SupermodularModel (stationaryModel T X r F γ) k) :
    SupermodularOn (fun p : α × τ => stationaryPost T X r F γ p.1 p.2)
        {p | p.2 ∈ T ∧ p.1 ∈ X p.2} ∧
      IncreasingCorrOn (optimalSolutions (stationaryPost T X r F γ) X) T ∧
      IncreasingExtremes (optimalSolutions (stationaryPost T X r F γ) X) T := by
  have h := process_supermodular_step (hP 2) (hS 2) (i := 1) le_rfl (by omega)
    (claim_3_9_limit_increasing hP hm hγ fun k => (hS k).increasing)
    (stationaryLimit_measurable hP hm hγ)
    fun p hp => stationaryLimit_integrable hP hm hγ hp.1 hp.2
  exact ⟨h, process_optimal_increasing (hP 1) (i := 1) le_rfl le_rfl
    ((hS 1).sublattice le_rfl le_rfl) h⟩

end Topkis.DynamicStochastic
