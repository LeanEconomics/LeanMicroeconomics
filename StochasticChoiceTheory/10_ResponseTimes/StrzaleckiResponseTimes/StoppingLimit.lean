/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.StoppingGrid
import StrzaleckiResponseTimes.StoppingBoundary
import StrzaleckiResponseTimes.OptionalSampling

/-!
# Optimal stopping in continuous time: the upper bound

A step in the proof of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130). A process
`X` with continuous paths and independent Gaussian increments (`IsLearningProcess`) is observed at
the cost `c` per unit of time; the agent who stops at time `t` gets `|X t| / 2 - c t`. The proof
that the first time at which `|X|` reaches the boundary `stopLevel` is optimal compares with the
problem on the dyadic grids.

This file has the upper bound: a stopping time, rounded up to the grid (`roundUp`), does not do
better than the value on the grid (`gridProblem`), and the payoffs converge
(`IsLearningProcess.payoff_le`). `StoppingOptimal` has the converse.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process `X` has continuous paths and is adapted to `F`; its increments are independent of
the past, normal, with variance `v t - v s`; and it is the conditional expectation of a square
integrable variable `ζ`. -/
def IsLearningProcess (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ≥0) (ζ : Ω → ℝ)
    (P : Measure Ω) : Prop :=
  (∀ t, Measurable[F t] (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
    (∀ s t, s ≤ t → HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (v t - v s)) P ∧
      Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P) ∧
    MemLp ζ 2 P ∧ ∀ t, X t =ᵐ[P] P[ζ | F t]

/-- The grid time `j / 2ⁿ`. -/
noncomputable def gridTime (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ n

/-- Grid times increase with the index. -/
theorem gridTime_mono (n : ℕ) : Monotone (gridTime n) := fun i j hij => by
  unfold gridTime
  gcongr

/-- The information at the grid times. -/
noncomputable def gridFiltration (F : Filtration ℝ≥0 mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq j := F (gridTime n j)
  mono' := fun _ _ hij => F.mono (gridTime_mono n hij)
  le' := fun _ => F.le _

variable {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → ℝ≥0} {ζ : Ω → ℝ}

/-- On a grid the process is a Gaussian walk. -/
theorem IsLearningProcess.isGaussWalk (h : IsLearningProcess F X v ζ P) (n : ℕ) :
    IsGaussWalk (gridFiltration F n) (fun j => X (gridTime n j)) (gridVar v n) P :=
  ⟨fun _ => h.1 _, integrable_condExp.congr (h.2.2.2.2 _).symm,
    fun j => h.2.2.1 _ _ (gridTime_mono n (Nat.le_succ j))⟩

/-- The process at a time with finitely many grid values has second moment at most that of `ζ`. -/
theorem IsLearningProcess.lintegral_sq_le [IsProbabilityMeasure P]
    (h : IsLearningProcess F X v ζ P) (n : ℕ) {ρ : Ω → ℕ}
    (hρ : ∀ j, MeasurableSet[F (gridTime n j)] {ω | ρ ω ≤ j}) :
    ∫⁻ ω, ‖X (gridTime n (ρ ω)) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P := by
  set A : ℕ → Set Ω := fun j => {ω | ρ ω = j} with hA
  have hAF : ∀ j, MeasurableSet[F (gridTime n j)] (A j) := fun j => by
    rcases j with _ | j
    · convert! hρ 0 using 1
      ext ω
      simp [hA]
    · have e : A (j + 1) = {ω | ρ ω ≤ j + 1} \ {ω | ρ ω ≤ j} := by
        ext ω
        simp only [hA, Set.mem_ofPred_eq, Set.mem_sdiff]
        omega
      rw [e]
      exact (hρ (j + 1)).diff (F.mono (gridTime_mono n (Nat.le_succ j)) _ (hρ j))
  have hAm : ∀ j, MeasurableSet (A j) := fun j => F.le _ _ (hAF j)
  have hdis : Pairwise (Function.onFun Disjoint A) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω (h1 : ρ ω = i) (h2 : ρ ω = j)
    exact hij (h1.symm.trans h2)
  have huniv : ⋃ j, A j = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨ρ ω, rfl⟩
  have e : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω, g ω ∂P = ∑' j, ∫⁻ ω in A j, g ω ∂P := fun g => by
    rw [← lintegral_iUnion hAm hdis, huniv, Measure.restrict_univ]
  rw [e, e]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc ∫⁻ ω in A j, ‖X (gridTime n (ρ ω)) ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω in A j, ‖(P[ζ | F (gridTime n j)]) ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (hAm j), ae_restrict_of_ae (h.2.2.2.2 (gridTime n j))]
          with ω h1 h2
        have h1' : ρ ω = j := h1
        rw [h1', h2]
    _ ≤ _ := lintegral_sq_condExp_le (F.le _) (h.2.2.2.1.integrable one_le_two) (hAF j)

/-- The process at a random time is a random variable. -/
theorem IsLearningProcess.measurable_comp (h : IsLearningProcess F X v ζ P) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) : Measurable fun ω => X (τ ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable (u := X) h.2.1
    fun t => (h.1 t).mono (F.le t) le_rfl).comp (hτ.prodMk measurable_id)

/-- A random grid index is measurable. -/
theorem measurable_gridIndex {n : ℕ} {ρ : Ω → ℕ}
    (hρ : ∀ j, MeasurableSet[F (gridTime n j)] {ω | ρ ω ≤ j}) : Measurable ρ :=
  measurable_of_Iic fun j => F.le _ _ (hρ j)

/-- **Convergence of the rewards.** If grid times converge almost surely to `τ`, the mean of
`|X|` converges, and `X τ` is square integrable. -/
theorem IsLearningProcess.tendsto_reward [IsProbabilityMeasure P]
    (h : IsLearningProcess F X v ζ P) {ρ : ℕ → Ω → ℕ}
    (hρ : ∀ n j, MeasurableSet[F (gridTime n j)] {ω | ρ n ω ≤ j}) {τ : Ω → ℝ≥0}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (τ ω))) :
    Integrable (fun ω => |X (τ ω) ω| / 2) P ∧
      (∀ n, Integrable (fun ω => |X (gridTime n (ρ n ω)) ω| / 2) P) ∧
      Tendsto (fun n => ∫ ω, |X (gridTime n (ρ n ω)) ω| / 2 ∂P) atTop
        (𝓝 (∫ ω, |X (τ ω) ω| / 2 ∂P)) := by
  have hC := lintegral_sq_ne_top h.2.2.2.1
  have hm : ∀ n, Measurable fun ω => X (gridTime n (ρ n ω)) ω := fun n =>
    h.measurable_comp ((measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρ n)))
  have hb := fun n => h.lintegral_sq_le n (hρ n)
  have habs : ∀ x : ℝ, ‖|x|‖ₑ = ‖x‖ₑ := fun x => by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  obtain ⟨h1, h2⟩ := tendsto_integral_of_sq_le (f := fun n ω => |X (gridTime n (ρ n ω)) ω|)
    (g := fun ω => |X (τ ω) ω|) hC
    (fun n => (continuous_abs.measurable.comp (hm n)).aestronglyMeasurable)
    (fun n => by simp only [habs]; exact hb n) (by
      filter_upwards [hlim] with ω hω
      exact ((h.2.1 ω).abs.tendsto _).comp hω)
  refine ⟨(h1.integrable one_le_two).div_const 2, fun n => ?_, ?_⟩
  · have h3 : MemLp (fun ω => X (gridTime n (ρ n ω)) ω) 2 P :=
      memLp_two_of_lintegral (hm n).aestronglyMeasurable (ne_top_of_le_ne_top hC (hb n))
    exact ((h3.integrable one_le_two).abs).div_const 2
  · simp only [integral_div]
    exact h2.div_const 2

/-- The value of the problem on the grid with mesh `2⁻ⁿ` and horizon `2ⁿ`. -/
noncomputable def gridProblem (v : ℝ≥0 → ℝ≥0) (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    ℝ := ∫ ω, gridValue (gridVar v n) (c / 2 ^ n) (4 ^ n) 0 (X (gridTime n 0) ω) ∂P

/-- A stopping time, rounded up to the grid and cut off at the horizon. -/
noncomputable def roundUp (E : Set Ω) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  open Classical in if ω ∈ E then min ⌈τ ω * 2 ^ n⌉₊ (4 ^ n) else 4 ^ n

/-- The rounded time is known on the grid. -/
theorem measurableSet_roundUp {E : Set Ω} {τ : Ω → ℝ≥0}
    (hτ : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) (n j : ℕ) :
    MeasurableSet[F (gridTime n j)] {ω | roundUp E τ n ω ≤ j} := by
  by_cases hj : 4 ^ n ≤ j
  · have e : {ω | roundUp E τ n ω ≤ j} = Set.univ := Set.eq_univ_of_forall fun ω => by
      simp only [roundUp, Set.mem_ofPred_eq]
      split_ifs
      · exact (min_le_right _ _).trans hj
      · exact hj
    rw [e]
    exact MeasurableSet.univ
  · have e : {ω | roundUp E τ n ω ≤ j} = E ∩ {ω | τ ω ≤ gridTime n j} := by
      ext ω
      simp only [roundUp, Set.mem_ofPred_eq, Set.mem_inter_iff, gridTime]
      rw [le_div_iff₀ (by positivity)]
      split_ifs with hω
      · rw [min_le_iff, Nat.ceil_le]
        simp [hω, hj]
      · simp [hω, hj]
    rw [e]
    exact hτ _

/-- **The upper bound**: a stopping time with finite mean, rounded up to the grid, does not do
better than the grid value, and its payoff converges to the payoff of the stopping time. -/
theorem IsLearningProcess.payoff_le [IsProbabilityMeasure P] (h : IsLearningProcess F X v ζ P)
    (c : ℝ) {E : Set Ω} {τ : Ω → ℝ≥0} (hτ : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t}))
    (hE : ∀ᵐ ω ∂P, ω ∈ E) (hi : Integrable (fun ω => (τ ω : ℝ)) P) :
    Integrable (fun ω => |X (τ ω) ω| / 2) P ∧ ∃ J : ℕ → ℝ, (∀ n, J n ≤ gridProblem v c X P n) ∧
      Tendsto J atTop (𝓝 (∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P)) := by
  set ρ := roundUp E τ with hρ
  have hρm := measurableSet_roundUp (F := F) hτ
  have hρN : ∀ n ω, ρ n ω ≤ 4 ^ n := fun n ω => by
    simp only [hρ, roundUp]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hle : ∀ n, ∀ ω ∈ E, (gridTime n (ρ n ω) : ℝ) ≤ τ ω + 1 := fun n ω hω => by
    have h1 : gridTime n (ρ n ω) ≤ dyadicUp n (τ ω) := by
      simp only [hρ, roundUp, hω, ↓reduceIte, gridTime, dyadicUp]
      gcongr
      exact min_le_left _ _
    have h2 := h1.trans (dyadicUp_le n (τ ω))
    have h3 : (1 / 2 : ℝ≥0) ^ n ≤ 1 := pow_le_one₀ zero_le (by
      rw [← NNReal.coe_le_coe]; norm_num)
    exact_mod_cast h2.trans (add_le_add_right h3 _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (τ ω)) := by
    filter_upwards [hE] with ω hω
    refine (tendsto_dyadicUp (τ ω)).congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (τ ω)
    filter_upwards [eventually_ge_atTop M] with n hn
    simp only [hρ, roundUp, hω, ↓reduceIte, gridTime, dyadicUp]
    rw [min_eq_left]
    refine Nat.ceil_le.2 ?_
    have h1 : τ ω ≤ 2 ^ n := hM.trans (by
      calc (M : ℝ≥0) ≤ n := by exact_mod_cast hn
        _ ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    push_cast
    calc τ ω * 2 ^ n ≤ 2 ^ n * 2 ^ n := by gcongr
      _ = 4 ^ n := by rw [← mul_pow]; norm_num
  have hgm : ∀ n, Measurable fun ω => (gridTime n (ρ n ω) : ℝ) := fun n =>
    ((measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρm n))).coe_nnreal_real
  have hti : ∀ n, Integrable (fun ω => (gridTime n (ρ n ω) : ℝ)) P := fun n => by
    refine (hi.add (integrable_const 1)).mono' (hgm n).aestronglyMeasurable ?_
    filter_upwards [hE] with ω hω
    rw [NNReal.norm_eq]
    exact hle n ω hω
  obtain ⟨r1, r2, r3⟩ := h.tendsto_reward hρm hlim
  refine ⟨r1, fun n => ∫ ω, |X (gridTime n (ρ n ω)) ω| / 2 ∂P
    - c * ∫ ω, (gridTime n (ρ n ω) : ℝ) ∂P, fun n => ?_, r3.sub (Tendsto.const_mul c ?_)⟩
  · obtain ⟨h1, h2⟩ := integral_stopped_le (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n)
      (ν := ρ n) (hρm n) (hρN n)
    refine le_trans ?_ h2
    beta_reduce
    rw [← integral_const_mul, ← integral_sub (r2 n) ((hti n).const_mul c)]
    refine integral_mono ((r2 n).sub ((hti n).const_mul c)) h1 fun ω => ?_
    have h3 := abs_le_gridValue (gridVar v n) (c / 2 ^ n) (4 ^ n - ρ n ω) (ρ n ω)
      (X (gridTime n (ρ n ω)) ω)
    have h4 : c * (gridTime n (ρ n ω) : ℝ) = c / 2 ^ n * (ρ n ω : ℝ) := by
      simp only [gridTime]; push_cast; ring
    simp only [netValue, h4]
    linarith
  · refine tendsto_integral_of_dominated_convergence (fun ω => (τ ω : ℝ) + 1)
      (fun n => (hgm n).aestronglyMeasurable) (hi.add (integrable_const 1)) (fun n => ?_) ?_
    · filter_upwards [hE] with ω hω
      rw [NNReal.norm_eq]
      exact hle n ω hω
    · filter_upwards [hlim] with ω hω
      exact (NNReal.continuous_coe.tendsto _).comp hω

end Strzalecki.ResponseTimes
