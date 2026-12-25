/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Hitting times of a symmetric boundary

Strzalecki, *Stochastic Choice Theory*, Definitions 9.6 and 9.8 (pp. 126, 128) stop a path `m` at
`τ = inf {t ≥ 0 : |m t| ≥ c t}`. This module treats `τ` for one path (`Hits`, `hitTime`): the
infimum is attained, and with a continuous boundary `|m τ| = c τ`. For a process with continuous
paths it proves that the hitting event, the hitting time and the value of the process at that time
are known when the hitting occurs (`measurableSet_hit_event`). Mathlib has hitting times with these
properties for discrete time only.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The path `m` reaches the boundary `c`, above or below, at some time. -/
def Hits (c m : ℝ≥0 → ℝ) : Prop := ∃ t, c t ≤ |m t|

/-- The first time the path `m` reaches the boundary `c`, above or below: the infimum of
`{t : |m t| ≥ c t}` (Strzalecki, pp. 126 and 128). It is `0` if the boundary is never reached. -/
noncomputable def hitTime (c m : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | c t ≤ |m t|}

/-- Before the hitting time the path is strictly inside the boundary. -/
theorem lt_boundary_of_lt_hitTime {c m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : t < hitTime c m) :
    |m t| < c t := by
  by_contra hn
  exact absurd h (not_lt.2 (csInf_le (OrderBot.bddBelow _) (not_lt.1 hn)))

/-- The hitting time is at most any time at which the path is at or beyond the boundary. -/
theorem hitTime_le {c m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : c t ≤ |m t|) : hitTime c m ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

/-- The boundary is reached at the hitting time. -/
theorem boundary_le_hitTime {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m) :
    c (hitTime c m) ≤ |m (hitTime c m)| :=
  hcl.csInf_mem h (OrderBot.bddBelow _)

/-- For a continuous path and a continuous boundary the set of hitting times is closed. -/
theorem isClosed_hitSet {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m) :
    IsClosed {t | c t ≤ |m t|} := isClosed_le hc hm.abs

/-- The boundary is reached by time `t` if and only if it is reached and the hitting time is at
most `t`. -/
theorem hits_and_hitTime_le_iff {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (t : ℝ≥0) :
    (Hits c m ∧ hitTime c m ≤ t) ↔ ∃ s ≤ t, c s ≤ |m s| :=
  ⟨fun h => ⟨_, h.2, boundary_le_hitTime hcl h.1⟩,
    fun ⟨s, hs, h⟩ => ⟨⟨s, h⟩, (hitTime_le h).trans hs⟩⟩

/-- With a continuous boundary, a continuous path that starts inside is exactly on the boundary at
the hitting time. -/
theorem abs_eq_boundary {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m)
    (h0 : |m 0| ≤ c 0) (h : Hits c m) : |m (hitTime c m)| = c (hitTime c m) := by
  refine le_antisymm ?_ (boundary_le_hitTime (isClosed_hitSet hc hm) h)
  rcases eq_or_ne (hitTime c m) 0 with h1 | h1
  · rwa [h1]
  · have hne : (𝓝[<] (hitTime c m)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h1⟩
    have h2 : Tendsto (fun t => |m t|) (𝓝[<] (hitTime c m)) (𝓝 |m (hitTime c m)|) :=
      hm.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto c (𝓝[<] (hitTime c m)) (𝓝 (c (hitTime c m))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ t in 𝓝[<] (hitTime c m), |m t| ≤ c t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (lt_boundary_of_lt_hitTime ht).le
    exact le_of_tendsto_of_tendsto h2 h3 h4

/-! ## The hitting time, capped at a fixed time -/

open Classical in
/-- The hitting time if the boundary is reached by time `t`, and `t` otherwise. -/
noncomputable def cappedHit (c m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  if ∃ s ≤ t, c s ≤ |m s| then hitTime c m else t

/-- The capped hitting time is at most the cap. -/
theorem cappedHit_le (c m : ℝ≥0 → ℝ) (t : ℝ≥0) : cappedHit c m t ≤ t := by
  unfold cappedHit
  split_ifs with h
  · obtain ⟨s, hs, h1⟩ := h
    exact (hitTime_le h1).trans hs
  · exact le_rfl

/-- If the boundary is reached, the capped hitting time is at most the hitting time. -/
theorem cappedHit_le_hitTime {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m)
    (t : ℝ≥0) : cappedHit c m t ≤ hitTime c m := by
  unfold cappedHit
  split_ifs with h1
  · exact le_rfl
  · by_contra hn
    exact h1 ((hits_and_hitTime_le_iff hcl t).1 ⟨h, (not_le.1 hn).le⟩)

/-- If the boundary is reached, the capped hitting time is the hitting time for large caps. -/
theorem cappedHit_eq {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m)
    {t : ℝ≥0} (ht : hitTime c m ≤ t) : cappedHit c m t = hitTime c m :=
  ite_eq_left ((hits_and_hitTime_le_iff hcl t).1 ⟨h, ht⟩)

/-- If the boundary is never reached, the capped hitting time is the cap. -/
theorem cappedHit_of_not_hits {c m : ℝ≥0 → ℝ} (h : ¬ Hits c m) (t : ℝ≥0) :
    cappedHit c m t = t :=
  ite_eq_right fun ⟨s, _, h1⟩ => h ⟨s, h1⟩

/-- Up to the capped hitting time a continuous path that starts inside a continuous boundary does
not leave it. -/
theorem abs_cappedHit_le {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m)
    (h0 : |m 0| ≤ c 0) (t : ℝ≥0) : |m (cappedHit c m t)| ≤ c (cappedHit c m t) := by
  unfold cappedHit
  split_ifs with h
  · obtain ⟨s, hs, h1⟩ := h
    exact (abs_eq_boundary hc hm h0 ⟨s, h1⟩).le
  · by_contra hn
    exact h ⟨t, le_rfl, (not_le.1 hn).le⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Whether a process with continuous paths becomes nonnegative by time `t` is known at time
`t`. -/
theorem measurableSet_exists_nonneg {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (had : ∀ t, Measurable[F t] (Y t)) (hc : ∀ ω, Continuous fun t => Y t ω) (t : ℝ≥0) :
    MeasurableSet[F t] {ω | ∃ s ≤ t, 0 ≤ Y s ω} := by
  have : Nonempty (Set.Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  set u : ℕ → Set.Iic t := TopologicalSpace.denseSeq (Set.Iic t) with hu
  have hK : CompactSpace (Set.Iic t) := by
    rw [← isCompact_iff_compactSpace, ← Set.Icc_bot]
    exact isCompact_Icc
  have e : {ω | ∃ s ≤ t, 0 ≤ Y s ω} = ⋂ n : ℕ, ⋃ k : ℕ, {ω | -(1 / ((n : ℝ) + 1)) < Y (u k) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hYc : Continuous fun s : Set.Iic t => Y s ω := (hc ω).comp continuous_subtype_val
    constructor
    · rintro ⟨s, hs, h⟩ n
      have ho : IsOpen {r : Set.Iic t | -(1 / ((n : ℝ) + 1)) < Y r ω} :=
        isOpen_lt continuous_const hYc
      have hne : ({r : Set.Iic t | -(1 / ((n : ℝ) + 1)) < Y r ω}).Nonempty := ⟨⟨s, hs⟩, by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [Set.mem_ofPred_eq]
        linarith⟩
      exact (TopologicalSpace.denseRange_denseSeq (Set.Iic t)).exists_mem_open ho hne
    · intro h
      obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hYc.continuousOn
      refine ⟨s, s.2, ?_⟩
      have hl : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine le_of_tendsto hl (Eventually.of_forall fun n => ?_)
      obtain ⟨k, hk⟩ := h n
      exact hk.le.trans (hs (Set.mem_univ (u k)))
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  exact F.mono (u k).2 _ (measurableSet_lt measurable_const (had (u k)))

/-- Whether a process with continuous paths reaches a continuous boundary by time `t` is known at
time `t`. -/
theorem measurableSet_exists_hit {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω) (hc : Continuous c)
    (t : ℝ≥0) : MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|} := by
  have h := measurableSet_exists_nonneg (F := F) (Y := fun t ω => |X t ω| - c t)
    (fun t => (continuous_abs.measurable.comp (had t)).sub_const _) (fun ω => (hX ω).abs.sub hc) t
  simpa only [sub_nonneg] using h

/-- **The hitting time and the value of the process at that time are known when the boundary is
reached.** For a boundary `c` such that the hitting sets are closed and the event of hitting by
time `t` is known at time `t`, and every Borel set `B` of pairs of a time and a value, the event
that the boundary is reached by time `t` with `(τ, X_τ) ∈ B` is known at time `t`. -/
theorem measurableSet_hit_event {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω)
    (hcl : ∀ ω, IsClosed {t | c t ≤ |X t ω|})
    (hm : ∀ t, MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|})
    {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) (t : ℝ≥0) :
    MeasurableSet[F t] ({ω | Hits c (X · ω) ∧
      (hitTime c (X · ω), X (hitTime c (X · ω)) ω) ∈ B} ∩ {ω | hitTime c (X · ω) ≤ t}) := by
  classical
  set A : Set Ω := {ω | ∃ s ≤ t, c s ≤ |X s ω|} with hA
  have hiff := fun ω s => hits_and_hitTime_le_iff (hcl ω) s
  set g : Ω → ℝ≥0 := fun ω => if ω ∈ A then hitTime c (X · ω) else t with hg
  have hgle : ∀ ω, g ω ≤ t := fun ω => by
    simp only [hg]
    split_ifs with h
    · exact ((hiff ω t).2 h).2
    · exact le_rfl
  have hgm : Measurable[F t] g := by
    refine measurable_of_Iic fun s => ?_
    rcases le_or_gt t s with hs | hs
    · have : g ⁻¹' Set.Iic s = Set.univ := Set.eq_univ_of_forall fun ω => (hgle ω).trans hs
      rw [this]
      exact MeasurableSet.univ
    · have : g ⁻¹' Set.Iic s = {ω | ∃ r ≤ s, c r ≤ |X r ω|} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hg]
        constructor
        · intro h
          split_ifs at h with hω
          · exact (hiff ω s).1 ⟨((hiff ω t).2 hω).1, h⟩
          · exact absurd h (not_le.2 hs)
        · intro h
          have h1 := (hiff ω s).2 h
          have hω : ω ∈ A := (hiff ω t).1 ⟨h1.1, h1.2.trans hs.le⟩
          rw [ite_eq_left hω]
          exact h1.2
      rw [this]
      exact F.mono hs.le _ (hm s)
  have hXm : Measurable[F t] fun ω => X (min (g ω) t) ω := by
    have h1 := @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ≥0 _ _ _ _ _ _ _ _ _ (F t)
      (fun s ω => X (min s t) ω) (fun ω => (hX ω).comp (continuous_id.min continuous_const))
      (fun s => (had _).mono (F.mono (min_le_right s t)) le_rfl)
    exact h1.comp (hgm.prodMk (@measurable_id Ω (F t)))
  have e : {ω | Hits c (X · ω) ∧ (hitTime c (X · ω), X (hitTime c (X · ω)) ω) ∈ B} ∩
      {ω | hitTime c (X · ω) ≤ t} = A ∩ {ω | (g ω, X (min (g ω) t) ω) ∈ B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hω : ω ∈ A
    · have h1 := (hiff ω t).2 hω
      have h2 : g ω = hitTime c (X · ω) := ite_eq_left hω
      rw [h2, min_eq_left h1.2]
      simp only [h1.1, h1.2, hω, true_and, and_true]
    · have h1 : ¬ (Hits c (X · ω) ∧ hitTime c (X · ω) ≤ t) := fun h => hω ((hiff ω t).1 h)
      simp only [hω, false_and, iff_false]
      tauto
  rw [e]
  exact (hm t).inter ((hgm.prodMk hXm) hB)

/-- Whether the capped hitting time is at most `s` is known at time `s`. -/
theorem measurableSet_cappedHit_le {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (hcl : ∀ ω, IsClosed {t | c t ≤ |X t ω|})
    (hm : ∀ t, MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|}) (t s : ℝ≥0) :
    MeasurableSet[F s] {ω | cappedHit c (X · ω) t ≤ s} := by
  rcases le_or_gt t s with hs | hs
  · have : {ω | cappedHit c (X · ω) t ≤ s} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (cappedHit_le _ _ _).trans hs
    rw [this]
    exact MeasurableSet.univ
  · have : {ω | cappedHit c (X · ω) t ≤ s} = {ω | ∃ r ≤ s, c r ≤ |X r ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        unfold cappedHit at h
        split_ifs at h with hω
        · exact (hits_and_hitTime_le_iff (hcl ω) s).1
            ⟨((hits_and_hitTime_le_iff (hcl ω) t).2 hω).1, h⟩
        · exact absurd h (not_le.2 hs)
      · intro h
        have h1 := (hits_and_hitTime_le_iff (hcl ω) s).2 h
        exact (cappedHit_le_hitTime (hcl ω) h1.1 t).trans h1.2
    rw [this]
    exact hm s

end Strzalecki.ResponseTimes
