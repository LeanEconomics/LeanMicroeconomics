/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.StoppingValue
import StrzaleckiResponseTimes.HittingTime

/-!
# The stopping boundary of the Chernoff model

The function `k` of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130). The process
is the posterior mean difference; by time `t` it has accumulated the variance `v t`, where later
periods add less variance (`IsLearningCurve`). At time `t` in state `x` waiting is worthwhile
(`Waiting v c t x`) if on some dyadic grid, from some grid time after `t`, the value with finitely
many steps is above `|x| / 2`. The boundary `stopLevel v c t` is the supremum of the states
`x ≥ 0` where waiting is worthwhile.

Main facts: `waiting_iff` (waiting is worthwhile if and only if `|x| < stopLevel v c t`),
`antitone_stopLevel` (the boundary is decreasing), `isClosed_stopLevel_hit` and
`measurableSet_exists_stopLevel_hit` (the first hitting time of the boundary is attained and is a
stopping time, although the boundary need not be known to be continuous).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The accumulated variance `v` is increasing, grows less in later periods, and grows at most at
the rate `L`. -/
def IsLearningCurve (v : ℝ≥0 → ℝ≥0) (L : ℝ≥0) : Prop :=
  Monotone v ∧ (∀ h, Antitone fun q => v (q + h) - v q) ∧ ∀ q h, v (q + h) - v q ≤ L * h

/-- The variance added in step `j` of the grid with mesh `2⁻ⁿ`. -/
noncomputable def gridVar (v : ℝ≥0 → ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  v (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) - v ((j : ℝ≥0) / 2 ^ n)

/-- The value function on the grid with mesh `2⁻ⁿ`, when waiting costs `c` per unit of time. -/
noncomputable def levelValue (v : ℝ≥0 → ℝ≥0) (c : ℝ) (n N j : ℕ) (x : ℝ) : ℝ :=
  gridValue (gridVar v n) (c / 2 ^ n) N j x

variable {v : ℝ≥0 → ℝ≥0} {L : ℝ≥0} {c : ℝ}

/-- Later steps of a grid add less variance. -/
theorem antitone_gridVar (hv : IsLearningCurve v L) (n : ℕ) : Antitone (gridVar v n) := by
  intro i j hij
  have h := hv.2.1 (1 / 2 ^ n) (show (i : ℝ≥0) / 2 ^ n ≤ (j : ℝ≥0) / 2 ^ n by gcongr)
  simpa only [gridVar, Nat.cast_add, Nat.cast_one, add_div] using h

/-- A step of the grid adds at most the variance `L 2⁻ⁿ`. -/
theorem gridVar_le (hv : IsLearningCurve v L) (n j : ℕ) :
    (gridVar v n j : ℝ) ≤ L * (1 / 2 ^ n) := by
  have h := hv.2.2 ((j : ℝ≥0) / 2 ^ n) (1 / 2 ^ n)
  have h' : gridVar v n j ≤ L * (1 / 2 ^ n) := by
    simpa only [gridVar, Nat.cast_add, Nat.cast_one, add_div] using h
  exact_mod_cast h'

/-- A step is two steps of the next finer grid. -/
theorem gridVar_split (hv : IsLearningCurve v L) (n j : ℕ) :
    gridVar v n j = gridVar v (n + 1) (2 * j) + gridVar v (n + 1) (2 * j + 1) := by
  have e1 : ((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1) = (j : ℝ≥0) / 2 ^ n := by
    push_cast; field_simp; ring
  have e2 : ((2 * j + 1 + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1) = ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    push_cast; field_simp; ring
  have h1 : v (((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1)) ≤ v (((2 * j + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1)) :=
    hv.1 (by gcongr; omega)
  have h2 : v (((2 * j + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1))
      ≤ v (((2 * j + 1 + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1)) := hv.1 (by gcongr; omega)
  unfold gridVar
  rw [← e1, ← e2]
  exact ((add_comm _ _).trans (tsub_add_tsub_cancel h2 h1)).symm

/-- The value on a finer grid is at least as large. -/
theorem levelValue_refine (hv : IsLearningCurve v L) (c : ℝ) (n N j m : ℕ) (x : ℝ) :
    levelValue v c n N j x ≤ levelValue v c (n + m) (2 ^ m * N) (2 ^ m * j) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    have h := gridValue_refine (u := gridVar v (n + m)) (u' := gridVar v (n + m + 1))
      (gridVar_split hv (n + m)) (c / 2 ^ (n + m)) (2 ^ m * N) (2 ^ m * j) x
    have e : c / 2 ^ (n + m) / 2 = c / 2 ^ (n + m + 1) := by rw [pow_succ]; field_simp
    rw [e] at h
    rw [show 2 ^ (m + 1) * N = 2 * (2 ^ m * N) by ring,
      show 2 ^ (m + 1) * j = 2 * (2 ^ m * j) by ring]
    exact h

/-- At time `t` in state `x` waiting is worthwhile. -/
def Waiting (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∃ n N j : ℕ, t < (j : ℝ≥0) / 2 ^ n ∧ |x| / 2 < levelValue v c n N j x

/-- The stopping boundary: the supremum of the states where waiting is worthwhile. -/
noncomputable def stopLevel (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) : ℝ :=
  sSup {x | 0 ≤ x ∧ Waiting v c t x}

/-- If waiting is worthwhile, it is so closer to zero and earlier. -/
theorem Waiting.mono {t s : ℝ≥0} {x y : ℝ} (h : Waiting v c t x) (hst : s ≤ t) (hyx : |y| ≤ |x|) :
    Waiting v c s y := by
  obtain ⟨n, N, j, h1, h2⟩ := h
  refine ⟨n, N, j, hst.trans_lt h1, ?_⟩
  have h3 := (niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).excess_antitone hyx
  unfold levelValue at h2 ⊢
  linarith

/-- The pairs of a time and a state where waiting is worthwhile form an open set. -/
theorem isOpen_waiting (v : ℝ≥0 → ℝ≥0) (c : ℝ) : IsOpen {p : ℝ≥0 × ℝ | Waiting v c p.1 p.2} := by
  have e : {p : ℝ≥0 × ℝ | Waiting v c p.1 p.2} = ⋃ (n : ℕ) (N : ℕ) (j : ℕ),
      {p : ℝ≥0 × ℝ | p.1 < (j : ℝ≥0) / 2 ^ n} ∩ {p | |p.2| / 2 < levelValue v c n N j p.2} := by
    ext p
    simp only [Waiting, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [e]
  refine isOpen_iUnion fun n => isOpen_iUnion fun N => isOpen_iUnion fun j => ?_
  have h1 := (niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).continuous
  exact (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (by fun_prop) (h1.comp continuous_snd))

/-- Waiting is not worthwhile for `|x| ≥ L / (4 c)`. -/
theorem Waiting.lt (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {t : ℝ≥0} {x : ℝ}
    (h : Waiting v c t x) : |x| < L / (4 * c) := by
  obtain ⟨n, N, j, -, h2⟩ := h
  by_contra hn
  rw [not_lt] at hn
  have hL' : (0 : ℝ) < L := hL
  refine h2.ne' (gridValue_eq_of_large (a := L / (4 * c)) (by positivity) (by positivity)
    (fun j => ?_) N j hn)
  refine (gridVar_le hv n j).trans (le_of_eq ?_)
  field_simp

/-- The gain from waiting is at most `L / (16 c)`. -/
theorem levelValue_excess_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (n N j : ℕ)
    (x : ℝ) : levelValue v c n N j x - |x| / 2 ≤ L / (4 * c) / 4 := by
  have hL' : (0 : ℝ) < L := hL
  refine gridValue_excess_le (by positivity) (fun j => ?_) N j x
  refine (gridVar_le hv n j).trans (le_of_eq ?_)
  field_simp

/-- **Waiting is worthwhile exactly below the boundary.** -/
theorem waiting_iff (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) (x : ℝ) :
    Waiting v c t x ↔ |x| < stopLevel v c t := by
  have hbdd : BddAbove {x | 0 ≤ x ∧ Waiting v c t x} :=
    ⟨L / (4 * c), fun y hy => (le_abs_self y).trans (hy.2.lt hv hL hc).le⟩
  constructor
  · intro h
    have h1 : Waiting v c t |x| := h.mono le_rfl (abs_abs x).le
    have h2 : IsOpen {y : ℝ | Waiting v c t y} :=
      (isOpen_waiting v c).preimage (Continuous.prodMk_right t)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h2 |x| h1
    have h3 : Waiting v c t (|x| + ε / 2) := hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith)
    have h4 := le_csSup hbdd ⟨by positivity, h3⟩
    unfold stopLevel
    linarith
  · intro h
    have hne : {x | 0 ≤ x ∧ Waiting v c t x}.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      rw [stopLevel, hn, Real.sSup_empty] at h
      exact absurd h (not_lt.2 (abs_nonneg x))
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne h
    exact hy.2.mono le_rfl (hxy.le.trans (le_abs_self y))

/-- The boundary is nonnegative. -/
theorem stopLevel_nonneg (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) : 0 ≤ stopLevel v c t :=
  Real.sSup_nonneg fun _ hx => hx.1

/-- The boundary is bounded by `L / (4 c)`. -/
theorem stopLevel_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) :
    stopLevel v c t ≤ L / (4 * c) :=
  Real.sSup_le (fun y hy => (le_abs_self y).trans (hy.2.lt hv hL hc).le) (by positivity)

/-- **The boundary is decreasing in time.** -/
theorem antitone_stopLevel (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) :
    Antitone (stopLevel v c) := by
  intro s t hst
  refine le_of_forall_lt fun x hx => ?_
  rcases lt_or_ge x 0 with h | h
  · exact h.trans_le (stopLevel_nonneg v c s)
  · rw [← abs_of_nonneg h] at hx ⊢
    exact (waiting_iff hv hL hc s x).1 (((waiting_iff hv hL hc t x).2 hx).mono hst le_rfl)

/-- The times at which a continuous path is outside the boundary form a closed set. -/
theorem isClosed_stopLevel_hit (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c)
    {m : ℝ≥0 → ℝ} (hm : Continuous m) : IsClosed {t | stopLevel v c t ≤ |m t|} := by
  have e : {t | stopLevel v c t ≤ |m t|} = {t | Waiting v c t (m t)}ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, waiting_iff hv hL hc, not_lt]
  rw [e]
  exact ((isOpen_waiting v c).preimage (continuous_id.prodMk hm)).isClosed_compl

/-- **Whether the boundary has been reached by time `t` is known at time `t`.** -/
theorem measurableSet_exists_stopLevel_hit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω)
    (t : ℝ≥0) : MeasurableSet[F t] {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|} := by
  set d : ℕ → ℝ≥0 := fun i => min (TopologicalSpace.denseSeq ℝ≥0 i) t with hd
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with he
  set e' : ℕ → ℝ≥0 := fun m => 1 / ((m : ℝ≥0) + 1) with he'
  have hee : ∀ m, ((e' m : ℝ≥0) : ℝ) = e m := fun m => by simp [he, he']
  have hepos : ∀ m, 0 < e m := fun m => by positivity
  have hS : {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|}
      = ⋂ m : ℕ, ⋃ i : ℕ, {ω | stopLevel v c (d i + e' m) ≤ |X (d i) ω| + e m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, h⟩ m
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.1 (hX ω) s (e m) (hepos m)
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_dist_lt s
        (lt_min hδ (hepos m))
      have h1 : dist (d i) s ≤ dist (TopologicalSpace.denseSeq ℝ≥0 i) s := by
        rw [NNReal.dist_eq, NNReal.dist_eq, hd]
        have h2 : s = min s t := (min_eq_left hs).symm
        conv_lhs => rw [h2]
        push_cast
        exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      rw [dist_comm] at hi
      have h3 := h1.trans_lt hi
      have h4 := hb (d i) (h3.trans_le (min_le_left _ _))
      have h5 := h3.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at h4
      rw [NNReal.dist_eq] at h5
      refine ⟨i, ?_⟩
      have h6 : s ≤ d i + e' m := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, hee]
        linarith [(abs_lt.1 h5).1]
      refine (antitone_stopLevel hv hL hc h6).trans (h.trans ?_)
      have h7 := abs_sub_abs_le_abs_sub (X s ω) (X (d i) ω)
      rw [abs_sub_comm] at h7
      linarith
    · intro h
      choose i hi using h
      obtain ⟨s, hs, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).tendsto_subseq
        (x := fun m => d (i m)) fun m => ⟨zero_le, min_le_right _ _⟩
      refine ⟨s, hs.2, ?_⟩
      by_contra hn
      rw [not_le, ← waiting_iff hv hL hc] at hn
      have hn' : Waiting v c s |X s ω| := hn.mono le_rfl (abs_abs _).le
      have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have he0' : Tendsto e' atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simp only [hee, NNReal.coe_zero]
        exact he0
      have h1 : Tendsto (fun m => d (i (φ m)) + e' (φ m)) atTop (𝓝 (s + 0)) :=
        hlim.add (he0'.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun m => |X (d (i (φ m))) ω| + e (φ m)) atTop (𝓝 (|X s ω| + 0)) :=
        (((hX ω).abs.tendsto s).comp hlim).add (he0.comp hφ.tendsto_atTop)
      rw [add_zero] at h1 h2
      have h3 := (h1.prodMk_nhds h2).eventually ((isOpen_waiting v c).mem_nhds hn')
      obtain ⟨m, hm⟩ := h3.exists
      have h4 := (waiting_iff hv hL hc _ _).1 hm
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hepos _).le)] at h4
      exact absurd (hi (φ m)) (not_le.2 h4)
  rw [hS]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun i => ?_
  have h1 : Measurable[F t] (X (d i)) := (had _).mono (F.mono (min_le_right _ _)) le_rfl
  exact measurableSet_le measurable_const ((continuous_abs.measurable.comp h1).add_const _)

end Strzalecki.ResponseTimes
