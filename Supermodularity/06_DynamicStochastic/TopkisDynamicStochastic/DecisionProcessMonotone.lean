/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularFunctions.Preservation
import TopkisDynamicStochastic.DecisionProcessBasics

/-!
# Monotone values and monotone decisions (Topkis, Lemma 3.9.4 and Theorem 3.9.2, pp. 164-165)

* `IncreasingModel`: the hypotheses of Lemma 3.9.4. `lemma_3_9_4`: each `f_i` is increasing.
* `SupermodularModel`: the hypotheses of Theorem 3.9.2. `theorem_3_9_2_a` to `theorem_3_9_2_d`:
  `g_i` is supermodular on `S_i`, `f_i` is supermodular on `T_i`, and the sets of optimal decisions
  and the greatest and least optimal decisions are increasing in the state.

The states are in any lattice with a Polish topology and a closed order, such as `ℝᵐ`, and the
decisions in any lattice. The step from an increasing function on the set of possible states to
Corollary 3.9.1 uses the module `StochasticOrderSupport`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {α τ : Type*} [MeasurableSpace τ] (P : DecisionModel α τ) (k : ℕ)

/-- The hypotheses of **Lemma 3.9.4** (Topkis, p. 164): decisions feasible in a state are
feasible in each higher state, returns are increasing in the state, and the distribution of the next
state is stochastically increasing in the state. -/
structure IncreasingModel [Preorder τ] : Prop where
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    P.decisions i s ⊆ P.decisions i t
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MonotoneOn (P.ret i x) (P.statesAt i x)
  trans_increasing : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, StochIncreasingOn (P.trans i x) (P.statesAt i x)

/-- The hypotheses of **Theorem 3.9.2** (Topkis, p. 165): those of Lemma 3.9.4, and in addition each
`S_i` is a sublattice, returns are supermodular in the decision and the state, and the distribution
of the next state is stochastically supermodular in the decision and the state. -/
structure SupermodularModel [Lattice α] [Lattice τ] : Prop where
  increasing : IncreasingModel P k
  sublattice : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → IsSublattice (P.graph i)
  ret_supermodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ k →
    SupermodularOn (fun p : α × τ => P.ret i p.1 p.2) (P.graph i)
  trans_supermodular : ∀ ⦃i⦄, 1 ≤ i → i < k →
    StochSupermodularOn (fun p : α × τ => P.trans i p.1 p.2) (P.graph i)

/-! ### Lemma 3.9.4 -/

/-- One step of the backward induction for Lemma 3.9.4: the expected value of a function that is
increasing on the states of the next period is increasing in the present state. -/
theorem process_monotone_step {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hI : IncreasingModel P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k)
    {V : τ → ℝ} (hmono : MonotoneOn V (P.states (i + 1)))
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) (x : α) :
    MonotoneOn (fun t => P.ret i x t + P.γ * ∫ w, V w ∂P.trans i x t) (P.statesAt i x) := by
  have h := corollary_3_9_1_a_support (μ := P.trans i x) (T := P.statesAt i x)
    (fun t ht => hP.probability h1 h2 (x, t) ht)
    (hP.measurable_states (i := i + 1) (by omega) (by omega))
    (fun t ht => hP.support h1 h2 (x, t) ht) (hI.trans_increasing h1 h2 x) hmono hm
    fun t ht => hint (x, t) ht
  intro s hs t ht hst
  exact add_le_add (hI.ret_monotone h1 h2.le x hs ht hst)
    (mul_le_mul_of_nonneg_left (h hs ht hst) hP.γ_nonneg)

/-- A maximum of functions increasing in the parameter over sets that grow with the parameter is
increasing. -/
theorem process_max_monotone {α τ : Type*} [MeasurableSpace τ] [Preorder τ]
    {P : DecisionModel α τ} {k : ℕ} (hI : IncreasingModel P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k)
    {G : α → τ → ℝ} (hG : ∀ x, MonotoneOn (G x) (P.statesAt i x)) {V : τ → ℝ}
    (hV : ∀ t ∈ P.states i, IsGreatest ((fun x => G x t) '' P.decisions i t) (V t)) :
    MonotoneOn V (P.states i) := by
  intro s hs t ht hst
  obtain ⟨⟨x, hx, he⟩, -⟩ := hV s hs
  have hxt := hI.decisions_subset h1 h2 s hs t ht hst hx
  rw [← he]
  exact (hG x ⟨hs, hx⟩ ⟨ht, hxt⟩ hst).trans ((hV t ht).2 ⟨x, hxt, rfl⟩)

/-- The induction for Lemma 3.9.4, on the number of remaining periods. -/
theorem value_monotone {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) :
    ∀ (n : ℕ) {i : ℕ}, 1 ≤ i → i + n = k →
      (∀ x, MonotoneOn (P.postValue n i x) (P.statesAt i x)) ∧
        MonotoneOn (P.value n i) (P.states i) := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    have h : ∀ x, MonotoneOn (P.postValue 0 i x) (P.statesAt i x) :=
      hI.ret_monotone h1 (by omega)
    exact ⟨h, process_max_monotone hI h1 (by omega) h fun t ht =>
      value_isGreatest hP h1 (by omega) ht⟩
  | succ n ih =>
    intro i h1 h2
    have h : ∀ x, MonotoneOn (P.postValue (n + 1) i x) (P.statesAt i x) :=
      process_monotone_step hP hI h1 (by omega) (ih (by omega) (by omega)).2
        (hm (by omega) (by omega)) fun p hp => value_integrable hP hm h1 h2 hp
    exact ⟨h, process_max_monotone hI h1 (by omega) h fun t ht =>
      value_isGreatest hP h1 (by omega) ht⟩

/-- **Lemma 3.9.4** (Topkis, p. 164): if the feasible decisions grow with the state, the returns are
increasing in the state and the distributions of the next state are stochastically increasing in the
state, then `f_i(t)` is increasing in the state `t` on `T_i` for each period `i`. -/
theorem lemma_3_9_4 {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : MonotoneOn (P.f k i) (P.states i) :=
  (value_monotone hP hm hI (k - i) h1 (by omega)).2

/-- **Lemma 3.9.4**, the statement proved in its proof (Topkis, p. 164): `g_i(x, t)` is
increasing in the state `t` on the section of `S_i` at each decision `x`. -/
theorem lemma_3_9_4_post {α τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ] [PolishSpace τ]
    [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) (hm : MeasurableValues P k) (hI : IncreasingModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) (x : α) : MonotoneOn (P.g k i x) (P.statesAt i x) :=
  (value_monotone hP hm hI (k - i) h1 (by omega)).1 x

/-! ### Theorem 3.9.2 -/

/-- The section of `S_i` at a state is the set of feasible decisions. -/
theorem sectionAt_graph {α τ : Type*} [MeasurableSpace τ] (P : DecisionModel α τ) {i : ℕ} {t : τ}
    (ht : t ∈ P.states i) : sectionAt (P.graph i) t = P.decisions i t :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- The set of states is the projection of `S_i`, because there is a feasible decision in each
state. -/
theorem image_snd_graph {α τ : Type*} [MeasurableSpace τ] {P : DecisionModel α τ} {k : ℕ}
    (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    Prod.snd '' P.graph i = P.states i := by
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro ht
    obtain ⟨x, hx⟩ := hP.nonempty h1 h2 t ht
    exact ⟨(x, t), ⟨ht, hx⟩, rfl⟩

/-- One step of the backward induction for Theorem 3.9.2(a): the return plus the expected value of a
function that is increasing on the states of the next period is supermodular on `S_i`. -/
theorem process_supermodular_step {α τ : Type*} [Lattice α] [MeasurableSpace τ]
    [TopologicalSpace τ] [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ]
    {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i < k) {V : τ → ℝ} (hmono : MonotoneOn V (P.states (i + 1)))
    (hm : Measurable fun t : P.states (i + 1) => V t)
    (hint : ∀ p ∈ P.graph i, Integrable V (P.trans i p.1 p.2)) :
    SupermodularOn (fun p : α × τ => P.ret i p.1 p.2 + P.γ * ∫ w, V w ∂P.trans i p.1 p.2)
      (P.graph i) := by
  have h := corollary_3_9_1_b_support (μ := fun p : α × τ => P.trans i p.1 p.2)
    (hS.sublattice h1 h2.le) (hP.probability h1 h2)
    (hP.measurable_states (i := i + 1) (by omega) (by omega)) (hP.support h1 h2)
    (hS.trans_supermodular h1 h2) hmono hm hint
  refine lemma_2_6_1_b (hS.ret_supermodular h1 h2.le) fun p hp q hq => ?_
  have := mul_le_mul_of_nonneg_left (h hp hq) hP.γ_nonneg
  linarith

/-- The set of maximizers of a function that is supermodular on `S_i` over the feasible decisions is
increasing in the state, with increasing greatest and least elements (Theorems 2.8.2 and 2.8.3 for a
decision process). -/
theorem process_optimal_increasing {α τ : Type*} [Lattice α] [MeasurableSpace τ] [Lattice τ]
    {P : DecisionModel α τ} {k : ℕ} (hP : IsRegular P k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k)
    (hsub : IsSublattice (P.graph i)) {G : α → τ → ℝ}
    (hG : SupermodularOn (fun p : α × τ => G p.1 p.2) (P.graph i)) :
    IncreasingCorrOn (optimalSolutions G (P.decisions i)) (P.states i) ∧
      IncreasingExtremes (optimalSolutions G (P.decisions i)) (P.states i) := by
  have h : IncreasingCorrOn (optimalSolutions G (P.decisions i))
      (solvableSet G (P.decisions i) (P.states i)) := by
    intro s hs t ht hst
    have h3 := theorem_2_8_2 hsub hG
      (show (optimalSolutions G (sectionAt (P.graph i)) s).Nonempty by
        rw [optimalSolutions, sectionAt_graph P hs.1]
        exact hs.2)
      (show (optimalSolutions G (sectionAt (P.graph i)) t).Nonempty by
        rw [optimalSolutions, sectionAt_graph P ht.1]
        exact ht.2) hst
    rwa [optimalSolutions, optimalSolutions, sectionAt_graph P hs.1, sectionAt_graph P ht.1] at h3
  exact ⟨problems_increasing_solvable_iff.1 h,
    extremes_of_finite h (hP.nonempty h1 h2) (hP.finite h1 h2)⟩

/-- **Theorem 3.9.2(a)** (Topkis, p. 165): `g_i(x, t)` is supermodular in `(x, t)` on `S_i`. -/
theorem theorem_3_9_2_a {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) :
    SupermodularOn (fun p : α × τ => P.g k i p.1 p.2) (P.graph i) := by
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hS.ret_supermodular h1 le_rfl
  · simp only [(equation_3_9_2 P k _ _).2 i h3]
    exact process_supermodular_step hP hS h1 h3
      (lemma_3_9_4 hP hm hS.increasing (by omega) (by omega))
      (measurableValues_iff.1 hm (i + 1) (by omega) (by omega)) fun p hp =>
        value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp

/-- **Theorem 3.9.2(b)** (Topkis, p. 165): `f_i(t)` is supermodular in the state `t` on `T_i`, so
that the components of the state are complementary. -/
theorem theorem_3_9_2_b {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : SupermodularOn (P.f k i) (P.states i) := by
  have himg := image_snd_graph hP h1 h2
  have h := theorem_2_7_6_max (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)
    (g := P.f k i) fun t ht => by
      rw [himg] at ht
      rw [sectionAt_graph P ht]
      exact equation_3_9_1 hP h1 h2 ht
  rwa [himg] at h

/-- **Theorem 3.9.2(c)** (Topkis, p. 165): the set of optimal decisions in period `i` is increasing
in the state `t` on `T_i`. -/
theorem theorem_3_9_2_c {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : IncreasingCorrOn (optimalDecisions P k i) (P.states i) :=
  (process_optimal_increasing hP h1 h2 (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)).1

/-- **Theorem 3.9.2(d)** (Topkis, p. 165): there are a greatest and a least optimal decision for
each state, and both are increasing in the state. -/
theorem theorem_3_9_2_d {α τ : Type*} [Lattice α] [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Lattice τ] [OrderClosedTopology τ] {P : DecisionModel α τ}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) : IncreasingExtremes (optimalDecisions P k i) (P.states i) :=
  (process_optimal_increasing hP h1 h2 (hS.sublattice h1 h2) (theorem_3_9_2_a hP hm hS h1 h2)).2

/-- **Complementary states** (Topkis, p. 165, text): when the set of states is a product of two
sublattices, the optimal return has increasing differences in the two parts of the state. -/
theorem claim_3_9_states_complementary {α τ₁ τ₂ : Type*} [Lattice α] [Lattice τ₁] [Lattice τ₂]
    [MeasurableSpace (τ₁ × τ₂)] [TopologicalSpace (τ₁ × τ₂)] [PolishSpace (τ₁ × τ₂)]
    [BorelSpace (τ₁ × τ₂)] [OrderClosedTopology (τ₁ × τ₂)] {P : DecisionModel α (τ₁ × τ₂)}
    {k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hS : SupermodularModel P k) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ k) :
    IncreasingDiffOn (fun a b => P.f k i (a, b)) (P.states i) := by
  intro x y s t hxy hst hxs hys hxt hyt
  have h := theorem_3_9_2_b hP hm hS h1 h2 hys hxt
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
    sup_eq_right.2 hst, inf_eq_left.2 hst] at h
  linarith

end Topkis.DynamicStochastic
