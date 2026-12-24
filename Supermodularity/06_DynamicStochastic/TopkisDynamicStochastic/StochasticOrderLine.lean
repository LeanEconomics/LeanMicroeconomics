/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.CDF
import TopkisDynamicStochastic.StochasticOrderBasics

/-!
# Families of distributions on the real line (Topkis, Lemma 3.9.1, p. 161)

For distributions on `ℝ` the stochastic properties can be read off the survival function
`1 - F_t(w)`, where `F_t(w)` is Mathlib's `ProbabilityTheory.cdf (μ t) w`.

* `lemma_3_9_1_a`: a set `𝓕` of functions of `t` that is closed for pointwise convergence contains
  the probabilities of all increasing sets if and only if it contains `t ↦ 1 - F_t(w)` for all `w`.
  The set `𝓕` need not contain constants: `0` and `1` are limits of survival functions.
* `lemma_3_9_1_b`, `lemma_3_9_1_c`, `lemma_3_9_1_d` and their dual versions.
* `stoch_exists_law`: a continuous increasing function with limits `0` and `1` is a distribution
  function, used for the families of Example 3.9.1.

Increasing subsets of the real line are Borel sets, so there is no measurability condition here.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.SupermodularFunctions

/-- An increasing subset of the real line is empty, everything, a closed half-line or an open
half-line (Topkis, p. 161, proof of Lemma 3.9.1). -/
theorem stoch_upperSet_real_cases {S : Set ℝ} (hS : IsUpperSet S) :
    S = ∅ ∨ S = Set.univ ∨ ∃ a, S = Set.Ici a ∨ S = Set.Ioi a := by
  rcases S.eq_empty_or_nonempty with h | hne
  · exact .inl h
  by_cases hb : BddBelow S
  · refine .inr (.inr ⟨sInf S, ?_⟩)
    have hIoi : Set.Ioi (sInf S) ⊆ S := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
      exact hS hyx.le hy
    by_cases ha : sInf S ∈ S
    · exact .inl (Set.Subset.antisymm (fun x hx => csInf_le hb hx) fun x hx => hS hx ha)
    · refine .inr (Set.Subset.antisymm (fun x hx => ?_) hIoi)
      exact lt_of_le_of_ne (csInf_le hb hx) fun e => ha (e ▸ hx)
  · refine .inr (.inl (Set.eq_univ_of_forall fun x => ?_))
    obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hb x
    exact hS hyx.le hy

/-- An increasing subset of the real line is a Borel set. -/
theorem stoch_upperSet_real_measurable {S : Set ℝ} (hS : IsUpperSet S) : MeasurableSet S :=
  hS.ordConnected.measurableSet

/-- The survival function is the probability of an open half-line. -/
theorem stoch_survival_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    1 - ProbabilityTheory.cdf μ w = μ.real (Set.Ioi w) := by
  rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]

/-- **Lemma 3.9.1(a)** (Topkis, p. 161): for distributions on the real line and a set `𝓕` of
functions of the parameter that is closed for pointwise convergence, the probability of each
increasing set is in `𝓕` if and only if `1 - F_t(w)` is in `𝓕` for each real `w`. -/
theorem lemma_3_9_1_a {τ : Type*} (μ : τ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)]
    {𝓕 : Set (τ → ℝ)} (hF : IsClosed 𝓕) :
    (∀ S : Set ℝ, IsUpperSet S → (fun t => (μ t).real S) ∈ 𝓕) ↔
      ∀ w : ℝ, (fun t => 1 - ProbabilityTheory.cdf (μ t) w) ∈ 𝓕 := by
  constructor
  · intro h w
    simp only [stoch_survival_eq]
    exact h _ (isUpperSet_Ioi w)
  · intro h S hS
    rcases stoch_upperSet_real_cases hS with rfl | rfl | ⟨a, rfl | rfl⟩
    · refine hF.mem_of_tendsto (b := Filter.atTop) (tendsto_pi_nhds.2 fun t => ?_)
        (Filter.Eventually.of_forall h)
      rw [measureReal_empty]
      simpa using (ProbabilityTheory.tendsto_cdf_atTop (μ t)).const_sub 1
    · refine hF.mem_of_tendsto (b := Filter.atBot) (tendsto_pi_nhds.2 fun t => ?_)
        (Filter.Eventually.of_forall h)
      rw [probReal_univ]
      simpa using (ProbabilityTheory.tendsto_cdf_atBot (μ t)).const_sub 1
    · refine hF.mem_of_tendsto (b := Filter.atTop)
        (f := fun (n : ℕ) t => 1 - ProbabilityTheory.cdf (μ t) (a - 1 / ((n : ℝ) + 1)))
        (tendsto_pi_nhds.2 fun t => ?_) (Filter.Eventually.of_forall fun n => h _)
      simp only [stoch_survival_eq]
      have hI : ⋂ n : ℕ, Set.Ioi (a - 1 / ((n : ℝ) + 1)) = Set.Ici a := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici]
        constructor
        · intro hx
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          linarith [hx n]
        · intro hx n
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
          linarith
      rw [← hI]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun n => measurableSet_Ioi.nullMeasurableSet) ?_
          ⟨0, measure_ne_top _ _⟩)
      intro n m hnm x hx
      have := Nat.one_div_le_one_div (α := ℝ) hnm
      exact lt_of_le_of_lt (sub_le_sub_left this a) hx
    · have := h a
      simpa only [stoch_survival_eq] using this

/-- Lemma 3.9.1(a) for properties given by linear inequalities on a set `T` of parameters. -/
theorem stoch_linear_cdf_iff {τ J : Type*} {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) (L : J → (T → ℝ) →L[ℝ] ℝ) :
    (∀ S : Set ℝ, IsUpperSet S → MeasurableSet S → ∀ j, 0 ≤ L j fun t => (μ t).real S) ↔
      ∀ w : ℝ, ∀ j, 0 ≤ L j fun t => 1 - ProbabilityTheory.cdf (μ t) w := by
  have hp : ∀ t : T, IsProbabilityMeasure (μ t) := fun t => hμ t t.2
  have hC : IsClosed {g : T → ℝ | ∀ j, 0 ≤ L j g} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (L j).continuous
  have h := lemma_3_9_1_a (fun t : T => μ t) hC
  exact ⟨fun H => h.1 fun S hS => H S hS (stoch_upperSet_real_measurable hS),
    fun H S hS _ => h.2 H S hS⟩

/-- **Lemma 3.9.1(b)** (Topkis, p. 161): distributions on the real line are stochastically
increasing in `t` on `T` if and only if `1 - F_t(w)` is increasing in `t` on `T` for each `w`. -/
theorem lemma_3_9_1_b {τ : Type*} [Preorder τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochIncreasingOn μ T ↔ ∀ w, MonotoneOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochIncreasingOn, stoch_monotoneOn_iff]
  exact stoch_linear_cdf_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.1 j.1.2)

/-- **Lemma 3.9.1(b)** (Topkis, p. 161), decreasing version. -/
theorem lemma_3_9_1_b_decreasing {τ : Type*} [Preorder τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochDecreasingOn μ T ↔ ∀ w, AntitoneOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochDecreasingOn, stoch_antitoneOn_iff]
  exact stoch_linear_cdf_iff hμ (fun j : {p : T × T // p.1 ≤ p.2} => stochDiff j.1.2 j.1.1)

/-- **Lemma 3.9.1(c)** (Topkis, p. 161): on a sublattice `T`, distributions on the real line are
stochastically supermodular if and only if `1 - F_t(w)` is supermodular in `t` for each `w`. -/
theorem lemma_3_9_1_c {τ : Type*} [Lattice τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSupermodularOn μ T ↔
      ∀ w, SupermodularOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochSupermodularOn, stoch_supermodularOn_iff hT]
  exact stoch_linear_cdf_iff hμ (fun j : T × T => stochSquare j.1 j.2
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩)

/-- **Lemma 3.9.1(c)** (Topkis, p. 161), submodular version. -/
theorem lemma_3_9_1_c_submodular {τ : Type*} [Lattice τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : IsSublattice T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochSubmodularOn μ T ↔
      ∀ w, SubmodularOn (fun t => 1 - ProbabilityTheory.cdf (μ t) w) T := by
  simp only [StochSubmodularOn, stoch_submodularOn_iff hT]
  exact stoch_linear_cdf_iff hμ (fun j : T × T => stochSquare
    ⟨j.1 ⊔ j.2, hT.supClosed j.1.2 j.2.2⟩ ⟨j.1 ⊓ j.2, hT.infClosed j.1.2 j.2.2⟩ j.1 j.2)

/-- **Lemma 3.9.1(d)** (Topkis, p. 161): on a convex set `T`, distributions on the real line are
stochastically convex if and only if `1 - F_t(w)` is convex in `t` for each `w`. -/
theorem lemma_3_9_1_d {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {μ : τ → Measure ℝ} {T : Set τ}
    (hT : Convex ℝ T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConvexOn μ T ↔ ∀ w, ConvexOn ℝ T (fun t => 1 - ProbabilityTheory.cdf (μ t) w) := by
  simp only [StochConvexOn, stoch_convexOn_iff hT]
  exact stoch_linear_cdf_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ j.2.1.1 j.2.1.2)

/-- **Lemma 3.9.1(d)** (Topkis, p. 161), concave version. -/
theorem lemma_3_9_1_d_concave {τ : Type*} [AddCommMonoid τ] [Module ℝ τ] {μ : τ → Measure ℝ}
    {T : Set τ} (hT : Convex ℝ T) (hμ : ∀ t ∈ T, IsProbabilityMeasure (μ t)) :
    StochConcaveOn μ T ↔ ∀ w, ConcaveOn ℝ T (fun t => 1 - ProbabilityTheory.cdf (μ t) w) := by
  simp only [StochConcaveOn, stoch_concaveOn_iff hT]
  exact stoch_linear_cdf_iff hμ
    (fun j : (T × T) × {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} =>
      stochChord j.1.1 j.1.2 ⟨j.2.1.1 • (j.1.1 : τ) + j.2.1.2 • (j.1.2 : τ),
        hT j.1.1.2 j.1.2.2 j.2.2.1 j.2.2.2.1 j.2.2.2.2⟩ (-j.2.1.1) (-j.2.1.2))

/-- A continuous increasing function with limits `0` and `1` is the distribution function of a
probability measure. -/
theorem stoch_exists_law {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ w, ProbabilityTheory.cdf μ w = F w := by
  let G : StieltjesFunction ℝ := ⟨F, hmono, fun x => hcont.continuousWithinAt⟩
  exact ⟨G.measure, G.isProbabilityMeasure h0 h1, fun w => by
    rw [ProbabilityTheory.cdf_measure_stieltjesFunction G h0 h1]⟩

end Topkis.DynamicStochastic
