/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.StoppingLimit
import Mathlib.MeasureTheory.Function.Floor

/-!
# Optimal stopping in continuous time: the first hitting time is optimal

The main step of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130), for a process
`X` with independent Gaussian increments (`IsLearningProcess`) and the payoff `|X t| / 2 - c t`. The
first time at which `|X|` reaches the decreasing boundary `stopLevel` is finite almost surely, has
a finite mean, and is optimal among all stopping times with finite mean (`stopLevel_optimal`).

On each grid, follow the grid rule (`gridStop`), but stop at the first grid time after the boundary
has been reached (`gridRule`). The loss is small, because after that time waiting is worth little
(`excess_le_overshoot`). These rules converge to the first hitting time, because before the
boundary is reached waiting is strictly better on all fine grids (`eventually_lt_gridStop`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → ℝ≥0} {ζ : Ω → ℝ} {L : ℝ≥0} {c : ℝ}

/-- At the horizon stopping is optimal, so there is a grid index where it is. -/
theorem exists_gridStop (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ∃ j, j ≤ 4 ^ n ∧
    levelValue v c n (4 ^ n - j) j (m (gridTime n j)) ≤ |m (gridTime n j)| / 2 :=
  ⟨4 ^ n, le_rfl, by simp [levelValue, gridValue]⟩

open Classical in
/-- The rule that is optimal on the grid: stop at the first index where stopping is optimal. -/
noncomputable def gridStop (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℕ :=
  Nat.find (exists_gridStop v c m n)

open Classical in
/-- The grid rule, stopped at the first grid time after the boundary has been reached. -/
noncomputable def gridRule (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℕ :=
  if Hits (stopLevel v c) m then
    min (gridStop v c m n) (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1) else gridStop v c m n

/-- The grid rule stops by the horizon, at a point where stopping is optimal. -/
theorem gridStop_spec (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : gridStop v c m n ≤ 4 ^ n ∧
    levelValue v c n (4 ^ n - gridStop v c m n) (gridStop v c m n)
      (m (gridTime n (gridStop v c m n))) ≤ |m (gridTime n (gridStop v c m n))| / 2 := by
  classical
  exact Nat.find_spec (exists_gridStop v c m n)

/-- The modified rule stops no later than the grid rule. -/
theorem gridRule_le (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) :
    gridRule v c m n ≤ gridStop v c m n := by
  unfold gridRule
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Before the grid rule stops, waiting is strictly better. -/
theorem lt_of_lt_gridStop {m : ℝ≥0 → ℝ} {n j : ℕ} (hj : j < gridStop v c m n) :
    |m (gridTime n j)| / 2 < levelValue v c n (4 ^ n - j) j (m (gridTime n j)) := by
  classical
  have h1 := Nat.find_min (exists_gridStop v c m n) hj
  rw [not_and, not_le] at h1
  exact h1 (hj.le.trans (gridStop_spec v c m n).1)

/-- **Before the boundary is reached the grid rules do not stop**, on fine grids. -/
theorem eventually_lt_gridStop (hv : IsLearningCurve v L) {m : ℝ≥0 → ℝ} (hm : Continuous m)
    {T : ℝ≥0} (hT : ∀ s ≤ T, Waiting v c s (m s)) :
    ∀ᶠ n in atTop, T < gridTime n (gridStop v c m n) := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨φ, hφ, hφT⟩ := extraction_of_frequently_atTop hn
  simp only [not_lt] at hφT
  obtain ⟨s, hs, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).tendsto_subseq
    (x := fun i => gridTime (φ i) (gridStop v c m (φ i))) fun i => ⟨zero_le, hφT i⟩
  obtain ⟨n₀, N₀, j₀, h1, h2⟩ := hT s hs.2
  have hcV : Continuous (levelValue v c n₀ N₀ j₀) := (niceFn_gridValue _ _ _ _).continuous
  have e1 := hlim.eventually (gt_mem_nhds h1)
  have e2 : ∀ᶠ i in atTop, |m (gridTime (φ (ψ i)) (gridStop v c m (φ (ψ i))))| / 2
      < levelValue v c n₀ N₀ j₀ (m (gridTime (φ (ψ i)) (gridStop v c m (φ (ψ i))))) := by
    have h3 : IsOpen {r : ℝ≥0 | |m r| / 2 < levelValue v c n₀ N₀ j₀ (m r)} :=
      isOpen_lt (by fun_prop) (hcV.comp hm)
    exact hlim.eventually (h3.mem_nhds h2)
  have hmono := hφ.comp hψ
  obtain ⟨M, hM⟩ := exists_nat_ge (T + N₀)
  obtain ⟨i, h3, h4, h5⟩ := (e1.and (e2.and (hmono.tendsto_atTop.eventually_ge_atTop
    (max n₀ M)))).exists
  have h6 := hφT (ψ i)
  simp only [Function.comp_apply] at h3 h4 h5 h6
  set n := φ (ψ i) with hn'
  set j := gridStop v c m n with hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((le_max_left _ _).trans h5)
  have hMn : M ≤ n := (le_max_right _ _).trans h5
  have hspec := gridStop_spec v c m n
  rw [← hj] at hspec
  have h7 : j ≤ 2 ^ k * j₀ := by
    have h8 : (j : ℝ≥0) < ((2 ^ k * j₀ : ℕ) : ℝ≥0) := by
      have h9 : (j : ℝ≥0) / 2 ^ n < (j₀ : ℝ≥0) / 2 ^ n₀ := h3
      rw [div_lt_iff₀ (by positivity)] at h9
      refine h9.trans_eq ?_
      rw [hk, pow_add]
      push_cast
      field_simp
    exact (Nat.cast_lt.1 h8).le
  have h8 : 2 ^ k * N₀ ≤ 4 ^ n - j := by
    refine Nat.le_sub_of_add_le ?_
    have h9 : (j : ℝ≥0) ≤ T * 2 ^ n := by
      have : (j : ℝ≥0) / 2 ^ n ≤ T := h6
      rwa [div_le_iff₀ (by positivity)] at this
    have h10 : ((2 ^ k * N₀ + j : ℕ) : ℝ≥0) ≤ ((4 ^ n : ℕ) : ℝ≥0) := by
      push_cast
      have h11 : (2 : ℝ≥0) ^ k ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
      have h12 : (M : ℝ≥0) ≤ 2 ^ n := by
        exact_mod_cast hMn.trans (Nat.lt_two_pow_self (n := n)).le
      calc (2 : ℝ≥0) ^ k * N₀ + j ≤ 2 ^ n * N₀ + T * 2 ^ n := by gcongr
        _ = (T + N₀) * 2 ^ n := by ring
        _ ≤ 2 ^ n * 2 ^ n := by gcongr; exact hM.trans h12
        _ = 4 ^ n := by rw [← mul_pow]; norm_num
    exact Nat.cast_le.1 h10
  have h9 := levelValue_refine hv c n₀ N₀ j₀ k (m (gridTime n j))
  rw [← hk] at h9
  have h10 := gridValue_mono (gridVar v n) (c / 2 ^ n) (2 ^ k * j₀) (m (gridTime n j)) h8
  have h11 := gridValue_antitone (antitone_gridVar hv n) (c / 2 ^ n) (4 ^ n - j)
    (m (gridTime n j)) h7
  have h12 := hspec.2
  unfold levelValue at h9 h12 h4
  beta_reduce at h10 h11
  linarith

/-- **After the boundary has been reached, waiting is worth little**: the gain at a later grid time
is at most the change of the process since the hitting time. -/
theorem excess_le_overshoot (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) (hh : Hits (stopLevel v c) m) {n N j : ℕ}
    (hj : hitTime (stopLevel v c) m < gridTime n j) :
    levelValue v c n N j (m (gridTime n j)) - |m (gridTime n j)| / 2
      ≤ |m (gridTime n j) - m (hitTime (stopLevel v c) m)| := by
  set U := hitTime (stopLevel v c) m with hU
  have h1 : stopLevel v c U ≤ |m U| :=
    boundary_le_hitTime (isClosed_stopLevel_hit hv hL hc hm) hh
  have h2 : ¬ Waiting v c U (m U) := by rw [waiting_iff hv hL hc, not_lt]; exact h1
  have h3 : levelValue v c n N j (m U) ≤ |m U| / 2 := by
    by_contra hn
    exact h2 ⟨n, N, j, hj, not_le.1 hn⟩
  have h4 := (abs_le.1 ((niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).1
    (m (gridTime n j)) (m U))).2
  have h5 := abs_sub_abs_le_abs_sub (m U) (m (gridTime n j))
  rw [abs_sub_comm] at h5
  unfold levelValue at h3 ⊢
  linarith

/-- The loss from the modified rule: at most `L / (16 c)`, and at most the change of the process
between the hitting time and the next grid time. -/
noncomputable def ruleLoss (v : ℝ≥0 → ℝ≥0) (L : ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  open Classical in if Hits (stopLevel v c) m then min (L / (4 * c) / 4)
    |m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)) - m (hitTime (stopLevel v c) m)|
  else 0

/-- The next grid time is after the hitting time. -/
theorem lt_next_gridTime (U : ℝ≥0) (n : ℕ) : U < gridTime n (⌊U * 2 ^ n⌋₊ + 1) := by
  unfold gridTime
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  exact Nat.lt_floor_add_one _

/-- The next grid times converge to the hitting time. -/
theorem tendsto_next_gridTime (U : ℝ≥0) :
    Tendsto (fun n => gridTime n (⌊U * 2 ^ n⌋₊ + 1)) atTop (𝓝 U) := by
  have h : Tendsto (fun n : ℕ => U + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (U + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (lt_next_gridTime U n).le) fun n => ?_
  simp only [gridTime]
  push_cast
  rw [add_div, one_div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

/-- The net value under the modified rule is the payoff plus at most `ruleLoss`. -/
theorem netValue_gridRule_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) (n : ℕ) :
    levelValue v c n (4 ^ n - gridRule v c m n) (gridRule v c m n)
        (m (gridTime n (gridRule v c m n)))
      ≤ |m (gridTime n (gridRule v c m n))| / 2 + ruleLoss v L c m n := by
  have hK := levelValue_excess_le hv hL hc
  have hL' : (0 : ℝ) < L := hL
  have hspec := (gridStop_spec v c m n).2
  unfold gridRule ruleLoss
  split_ifs with hh
  · rcases le_total (gridStop v c m n) (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1) with h | h
    · rw [min_eq_left h]
      have : 0 ≤ min ((L : ℝ) / (4 * c) / 4)
        |m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1))
          - m (hitTime (stopLevel v c) m)| := le_min (by positivity) (abs_nonneg _)
      linarith
    · rw [min_eq_right h]
      have h1 := excess_le_overshoot hv hL hc hm hh (N := 4 ^ n
        - (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)) (lt_next_gridTime _ n)
      have h2 := le_min (hK n (4 ^ n - (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1))
        (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)
        (m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)))) h1
      linarith
  · linarith

/-- The loss tends to zero along each path. -/
theorem tendsto_ruleLoss (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ} (hm : Continuous m) :
    Tendsto (ruleLoss v L c m) atTop (𝓝 0) := by
  have hL' : (0 : ℝ) < L := hL
  unfold ruleLoss
  split_ifs with hh
  · set U := hitTime (stopLevel v c) m
    have h1 : Tendsto (fun n => |m (gridTime n (⌊U * 2 ^ n⌋₊ + 1)) - m U|) atTop (𝓝 |m U - m U|) :=
      (((hm.tendsto U).comp (tendsto_next_gridTime U)).sub_const _).abs
    rw [sub_self, abs_zero] at h1
    have h2 := (tendsto_const_nhds (x := (L : ℝ) / (4 * c) / 4)).min h1
    rwa [min_eq_right (by positivity)] at h2
  · exact tendsto_const_nhds

/-- **The rules converge**: to the hitting time, if the boundary is reached; otherwise they
exceed every bound. -/
theorem tendsto_gridRule (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) :
    (Hits (stopLevel v c) m → Tendsto (fun n => gridTime n (gridRule v c m n)) atTop
      (𝓝 (hitTime (stopLevel v c) m))) ∧
    (¬ Hits (stopLevel v c) m → ∀ T : ℝ≥0, ∀ᶠ n in atTop, T < gridTime n (gridRule v c m n)) := by
  have hwait : ∀ s, ¬ stopLevel v c s ≤ |m s| → Waiting v c s (m s) := fun s hs =>
    (waiting_iff hv hL hc _ _).2 (not_le.1 hs)
  constructor
  · intro hh
    set U := hitTime (stopLevel v c) m with hU
    have e : ∀ n, gridTime n (gridRule v c m n)
        = min (gridTime n (gridStop v c m n)) (gridTime n (⌊U * 2 ^ n⌋₊ + 1)) := fun n => by
      simp only [gridRule, hh, ↓reduceIte]
      exact (gridTime_mono n).map_min
    simp only [e]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h1 := eventually_lt_gridStop hv hm (T := a) fun s hs => hwait s fun h =>
        absurd (hitTime_le h) (not_le.2 (hs.trans_lt ha))
      filter_upwards [h1] with n hn
      exact lt_min hn (ha.trans (lt_next_gridTime U n))
    · filter_upwards [(tendsto_next_gridTime U).eventually (gt_mem_nhds hb)] with n hn
      exact (min_le_right _ _).trans_lt hn
  · intro hh T
    have h1 := eventually_lt_gridStop hv hm (T := T) fun s _ => hwait s fun h => hh ⟨s, h⟩
    simp only [gridRule, hh, ↓reduceIte]
    exact h1

/-- The first hitting time of the boundary is a stopping time. -/
theorem IsLearningProcess.measurableSet_stop (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) :
    MeasurableSet[F t] ({ω | Hits (stopLevel v c) (X · ω)}
      ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ t}) := by
  have e : {ω | Hits (stopLevel v c) (X · ω)} ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ t}
      = {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|} := by
    ext ω
    exact hits_and_hitTime_le_iff (isClosed_stopLevel_hit hv hL hc (h.2.1 ω)) t
  rw [e]
  exact measurableSet_exists_stopLevel_hit hv hL hc h.1 h.2.1 t

/-- The modified grid rule is a stopping time of the grid. -/
theorem IsLearningProcess.measurableSet_gridRule (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (n j : ℕ) :
    MeasurableSet[F (gridTime n j)] {ω | gridRule v c (X · ω) n ≤ j} := by
  classical
  have h1 : MeasurableSet[F (gridTime n j)] {ω | gridStop v c (X · ω) n ≤ j} := by
    have e : {ω | gridStop v c (X · ω) n ≤ j} = ⋃ i ∈ Set.Iic j, {ω | i ≤ 4 ^ n ∧
        levelValue v c n (4 ^ n - i) i (X (gridTime n i) ω) ≤ |X (gridTime n i) ω| / 2} := by
      ext ω
      simp only [gridStop, Nat.find_le_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic,
        exists_prop]
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable _) fun i hi => ?_
    have h2 : Measurable[F (gridTime n j)] (X (gridTime n i)) :=
      (h.1 _).mono (F.mono (gridTime_mono n hi)) le_rfl
    have h3 : Measurable (levelValue v c n (4 ^ n - i) i) :=
      (niceFn_gridValue _ _ _ _).continuous.measurable
    exact (MeasurableSet.const _).inter (measurableSet_le (h3.comp h2)
      ((continuous_abs.measurable.comp h2).div_const 2))
  have h2 : MeasurableSet[F (gridTime n j)] ({ω | Hits (stopLevel v c) (X · ω)}
      ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}) := by
    have e : {ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}
        = ⋃ r ∈ {r | r ∈ Set.range (TopologicalSpace.denseSeq ℝ≥0) ∧ r < gridTime n j},
          ({ω | Hits (stopLevel v c) (X · ω)} ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ r}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨r, hr, h5, h6⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h4
        exact ⟨r, ⟨hr, h6⟩, h3, h5.le⟩
      · rintro ⟨r, ⟨-, h5⟩, h3, h6⟩
        exact ⟨h3, h6.trans_lt h5⟩
    rw [e]
    refine MeasurableSet.biUnion ((Set.countable_range _).mono fun r hr => hr.1) fun r hr => ?_
    exact F.mono hr.2.le _ (h.measurableSet_stop hv hL hc r)
  have e : {ω | gridRule v c (X · ω) n ≤ j} = {ω | gridStop v c (X · ω) n ≤ j} ∪
      ({ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}) := by
    ext ω
    simp only [gridRule, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, gridTime]
    rw [lt_div_iff₀ (by positivity)]
    split_ifs with hh
    · rw [min_le_iff, Nat.succ_le_iff, Nat.floor_lt zero_le]
      simp [hh]
    · simp [hh]
  rw [e]
  exact h1.union h2

/-- **The first hitting time of the boundary is optimal.** It is finite almost surely, has a finite
mean, and its payoff `E |X τ| / 2 - c E τ` is the largest among all stopping times `τ` with finite
mean. A stopping time is given by a function `τ` and the event `E` where it is finite, with
`E ∩ {τ ≤ t}` known at time `t`. -/
theorem stopLevel_optimal [IsProbabilityMeasure P] (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) :
    (∀ᵐ ω ∂P, Hits (stopLevel v c) (X · ω)) ∧
    Integrable (fun ω => (hitTime (stopLevel v c) (X · ω) : ℝ)) P ∧
    ∀ (E : Set Ω) (τ : Ω → ℝ≥0), (∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) →
      (∀ᵐ ω ∂P, ω ∈ E) → Integrable (fun ω => (τ ω : ℝ)) P →
      ∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P
        ≤ ∫ ω, |X (hitTime (stopLevel v c) (X · ω)) ω| / 2 ∂P
          - c * ∫ ω, (hitTime (stopLevel v c) (X · ω) : ℝ) ∂P := by
  have hL' : (0 : ℝ) < L := hL
  set U : Ω → ℝ≥0 := fun ω => hitTime (stopLevel v c) (X · ω) with hU
  set ρ : ℕ → Ω → ℕ := fun n ω => gridRule v c (X · ω) n with hρ
  have hρm : ∀ n j, MeasurableSet[F (gridTime n j)] {ω | ρ n ω ≤ j} :=
    h.measurableSet_gridRule hv hL hc
  have hρN : ∀ n ω, ρ n ω ≤ 4 ^ n := fun n ω =>
    (gridRule_le v c _ n).trans (gridStop_spec v c _ n).1
  set T : ℕ → Ω → ℝ≥0 := fun n ω => gridTime n (ρ n ω) with hT
  have hTm : ∀ n, Measurable (T n) := fun n =>
    (measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρm n))
  have hTi : ∀ n, Integrable (fun ω => (T n ω : ℝ)) P := fun n => by
    refine Integrable.of_bound (hTm n).coe_nnreal_real.aestronglyMeasurable
      (gridTime n (4 ^ n) : ℝ) (Eventually.of_forall fun ω => ?_)
    rw [NNReal.norm_eq]
    exact NNReal.coe_le_coe.2 (gridTime_mono n (hρN n ω))
  have hC := lintegral_sq_ne_top h.2.2.2.1
  have hXm : ∀ n, Measurable fun ω => X (T n ω) ω := fun n => h.measurable_comp (hTm n)
  have hX2 : ∀ n, MemLp (fun ω => X (T n ω) ω) 2 P := fun n =>
    memLp_two_of_lintegral (hXm n).aestronglyMeasurable
      (ne_top_of_le_ne_top hC (h.lintegral_sq_le n (hρm n)))
  have hXi : ∀ n, Integrable (fun ω => |X (T n ω) ω| / 2) P := fun n =>
    ((hX2 n).integrable one_le_two).abs.div_const 2
  -- the losses
  set ℓ : ℕ → Ω → ℝ := fun n ω => ruleLoss v L c (X · ω) n with hℓ
  have hℓ0 : ∀ n ω, 0 ≤ ℓ n ω ∧ ℓ n ω ≤ L / (4 * c) / 4 := fun n ω => by
    simp only [hℓ, ruleLoss]
    split_ifs
    · exact ⟨le_min (by positivity) (abs_nonneg _), min_le_left _ _⟩
    · exact ⟨le_rfl, by positivity⟩
  have hEv : MeasurableSet {ω | Hits (stopLevel v c) (X · ω)} :=
    measurableSet_of_forall_inter_le (h.measurableSet_stop hv hL hc)
  have hUm : Measurable U := by
    refine measurable_of_Iic fun r => ?_
    have e : U ⁻¹' Set.Iic r = ({ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ r})
        ∪ ({ω | Hits (stopLevel v c) (X · ω)}ᶜ ∩ {_ω | (0 : ℝ≥0) ≤ r}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hω : Hits (stopLevel v c) (X · ω)
      · simp [hω, hU]
      · have h0 : U ω = 0 := by
          have h1 : {t | stopLevel v c t ≤ |X t ω|} = ∅ :=
            Set.eq_empty_of_forall_notMem fun t ht => hω ⟨t, ht⟩
          rw [hU]
          simp only [hitTime]
          rw [h1, NNReal.sInf_empty]
        simp [hω, h0]
    rw [e]
    exact (F.le r _ (h.measurableSet_stop hv hL hc r)).union
      (hEv.compl.inter (MeasurableSet.const _))
  have hℓm : ∀ n, Measurable (ℓ n) := fun n => by
    classical
    have h1 : Measurable fun ω => gridTime n (⌊U ω * 2 ^ n⌋₊ + 1) :=
      (measurable_of_countable fun i : ℕ => gridTime n (i + 1)).comp
        (Nat.measurable_floor.comp (hUm.mul_const _))
    have h2 := (h.measurable_comp h1).sub (h.measurable_comp hUm)
    have e : ℓ n = fun ω => if ω ∈ {ω | Hits (stopLevel v c) (X · ω)} then
        min ((L : ℝ) / (4 * c) / 4) |X (gridTime n (⌊U ω * 2 ^ n⌋₊ + 1)) ω - X (U ω) ω| else 0 := by
      funext ω
      simp only [hℓ, ruleLoss, Set.mem_ofPred_eq]
      congr 1
    rw [e]
    exact Measurable.ite hEv (measurable_const.min (continuous_abs.measurable.comp h2))
      measurable_const
  have hℓi : ∀ n, Integrable (ℓ n) P := fun n =>
    Integrable.of_bound (hℓm n).aestronglyMeasurable (L / (4 * c) / 4)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hℓ0 n ω).1]
        exact (hℓ0 n ω).2)
  have hℓlim : Tendsto (fun n => ∫ ω, ℓ n ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (F := ℓ) (f := fun _ => 0)
      (fun _ => (L : ℝ) / (4 * c) / 4) (fun n => (hℓm n).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hℓ0 n ω).1]
        exact (hℓ0 n ω).2)
      (Eventually.of_forall fun ω => tendsto_ruleLoss hL hc (h.2.1 ω))
    simpa using h1
  -- the grid value is attained by the modified rule up to the loss
  have key : ∀ n, gridProblem v c X P n + c * ∫ ω, (T n ω : ℝ) ∂P
      ≤ ∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P := fun n => by
    have h1 := integral_stopped_eq (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n) (ν := ρ n)
      (hρm n) (hρN n) fun ω j hj => lt_of_lt_gridStop (hj.trans_le (gridRule_le v c _ n))
    have h2 := (integral_stopped_le (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n) (ν := ρ n)
      (hρm n) (hρN n)).1
    have h3 : gridProblem v c X P n = ∫ ω, netValue (gridVar v n) (c / 2 ^ n) (4 ^ n)
        (fun j => X (gridTime n j)) (ρ n ω) ω ∂P := h1.symm
    have h4 : ∫ ω, netValue (gridVar v n) (c / 2 ^ n) (4 ^ n)
          (fun j => X (gridTime n j)) (ρ n ω) ω ∂P
        ≤ ∫ ω, (|X (T n ω) ω| / 2 + ℓ n ω - c * (T n ω : ℝ)) ∂P := by
      refine integral_mono h2 (((hXi n).add (hℓi n)).sub ((hTi n).const_mul c)) fun ω => ?_
      have h5 := netValue_gridRule_le hv hL hc (h.2.1 ω) n
      have h6 : c * (T n ω : ℝ) = c / 2 ^ n * (ρ n ω : ℝ) := by
        simp only [hT, gridTime]; push_cast; ring
      have h7 : levelValue v c n (4 ^ n - ρ n ω) (ρ n ω) (X (T n ω) ω)
          ≤ |X (T n ω) ω| / 2 + ℓ n ω := h5
      simp only [netValue, h6]
      unfold levelValue at h7
      linarith
    have h5 : ∫ ω, (|X (T n ω) ω| / 2 + ℓ n ω - c * (T n ω : ℝ)) ∂P
        = ∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - c * ∫ ω, (T n ω : ℝ) ∂P := by
      have h6 : Integrable (fun ω => |X (T n ω) ω| / 2 + ℓ n ω) P := (hXi n).add (hℓi n)
      rw [integral_sub h6 ((hTi n).const_mul c), integral_add (hXi n) (hℓi n),
        integral_const_mul]
    linarith
  have hlint : ∀ n, ∫⁻ ω, (T n ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (hTi n)
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
  -- a bound on the mean times
  set B : ℝ := (1 + (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal + L / (4 * c) / 4) / c with hB
  have hbound : ∀ n, ∫ ω, (T n ω : ℝ) ∂P ≤ B := fun n => by
    have h1 : 0 ≤ gridProblem v c X P n := integral_nonneg fun ω =>
      (by positivity : (0 : ℝ) ≤ _).trans (abs_le_gridValue _ _ _ _ _)
    have h2 : ∫ ω, ℓ n ω ∂P ≤ L / (4 * c) / 4 := by
      have := integral_mono (hℓi n) (integrable_const (μ := P) ((L : ℝ) / (4 * c) / 4))
        fun ω => (hℓ0 n ω).2
      simpa using this
    have h3 : ∫ ω, |X (T n ω) ω| / 2 ∂P ≤ 1 + (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal := by
      have h4 := (hX2 n).integrable_sq
      have h5 : ∫ ω, X (T n ω) ω ^ 2 ∂P ≤ (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
          h4.aestronglyMeasurable]
        refine ENNReal.toReal_mono hC (le_trans (le_of_eq ?_) (h.lintegral_sq_le n (hρm n)))
        refine lintegral_congr fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      have h6 : ∫ ω, |X (T n ω) ω| / 2 ∂P ≤ ∫ ω, (1 + X (T n ω) ω ^ 2) ∂P := by
        refine integral_mono (hXi n) ((integrable_const 1).add h4) fun ω => ?_
        have h7 := sq_abs (X (T n ω) ω)
        beta_reduce
        nlinarith [sq_nonneg (|X (T n ω) ω| - 1), abs_nonneg (X (T n ω) ω)]
      rw [integral_add (integrable_const 1) h4] at h6
      simp only [integral_const, probReal_univ, one_smul] at h6
      linarith
    rw [hB, le_div_iff₀ hc]
    linarith [key n]
  have hfatou : ∫⁻ ω, liminf (fun n => (T n ω : ℝ≥0∞)) atTop ∂P
      ≤ liminf (fun n => ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P)) atTop := by
    simp only [← hlint]
    exact lintegral_liminf_le fun n => (hTm n).coe_nnreal_ennreal
  have hfin : ∫⁻ ω, liminf (fun n => (T n ω : ℝ≥0∞)) atTop ∂P ≤ ENNReal.ofReal B := by
    refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (ENNReal.ofReal_le_ofReal (hbound n))
  have hae : ∀ᵐ ω ∂P, Hits (stopLevel v c) (X · ω) := by
    have h1 := ae_lt_top (Measurable.liminf fun n => (hTm n).coe_nnreal_ennreal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)
    filter_upwards [h1] with ω hω
    by_contra hn
    refine hω.ne (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_gridRule hv hL hc (h.2.1 ω)).2 hn r] with n h2
    exact ENNReal.coe_le_coe.2 h2.le
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (U ω)) := by
    filter_upwards [hae] with ω hω
    exact (tendsto_gridRule hv hL hc (h.2.1 ω)).1 hω
  have hliminf : ∫⁻ ω, (U ω : ℝ≥0∞) ∂P
      ≤ liminf (fun n => ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P)) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hfatou
    filter_upwards [hlim] with ω hω
    exact ((ENNReal.continuous_coe.tendsto _).comp hω).liminf_eq.symm
  have hUi : Integrable (fun ω => (U ω : ℝ)) P := by
    refine ⟨hUm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ ω, ‖(U ω : ℝ)‖ₑ ∂P = ∫⁻ ω, (U ω : ℝ≥0∞) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, NNReal.norm_eq, ENNReal.ofReal_coe_nnreal]
    change ∫⁻ ω, ‖(U ω : ℝ)‖ₑ ∂P < ∞
    rw [h1]
    refine lt_of_le_of_lt (hliminf.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_))
      (ENNReal.ofReal_lt_top (r := B))
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (ENNReal.ofReal_le_ofReal (hbound n))
  refine ⟨hae, hUi, fun E τ hτ hE hi => ?_⟩
  obtain ⟨-, J, hJ, hJlim⟩ := h.payoff_le c hτ hE hi
  obtain ⟨-, -, hR⟩ := h.tendsto_reward hρm hlim
  set q₀ := ∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P
  set A := ∫ ω, |X (U ω) ω| / 2 ∂P
  have hA : Tendsto (fun n => (∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - J n) / c) atTop
      (𝓝 ((A + 0 - q₀) / c)) := ((hR.add hℓlim).sub hJlim).div_const c
  rw [add_zero] at hA
  have hle : ∀ n, ∫ ω, (T n ω : ℝ) ∂P
      ≤ (∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - J n) / c := fun n => by
    rw [le_div_iff₀ hc]
    linarith [key n, hJ n]
  have hnn : 0 ≤ (A - q₀) / c := ge_of_tendsto' hA fun n =>
    (integral_nonneg fun ω => NNReal.coe_nonneg _).trans (hle n)
  have h1 : ENNReal.ofReal (∫ ω, (U ω : ℝ) ∂P) ≤ ENNReal.ofReal ((A - q₀) / c) := by
    rw [ofReal_integral_eq_lintegral_ofReal hUi
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
    refine hliminf.trans ((liminf_le_liminf (Eventually.of_forall fun n =>
      ENNReal.ofReal_le_ofReal (hle n))).trans (le_of_eq ?_))
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hA).liminf_eq
  have h2 := (ENNReal.ofReal_le_ofReal_iff hnn).1 h1
  rw [le_div_iff₀ hc] at h2
  change q₀ ≤ A - c * ∫ ω, (U ω : ℝ) ∂P
  linarith

end Strzalecki.ResponseTimes
