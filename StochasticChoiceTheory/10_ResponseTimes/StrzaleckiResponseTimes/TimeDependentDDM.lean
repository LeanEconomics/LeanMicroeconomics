/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.MeanHittingTime

/-!
# The drift-diffusion model with a time-dependent boundary

Strzalecki, *Stochastic Choice Theory*, Sections 9.4 and 9.5 (pp. 126-129).

* `ddmSignal`: equation (9.5), `M t = t δ + σ B t` (`claim_9_4_signal_law`);
* `InducedBy`: a joint distribution of choice and time is induced by a process and a boundary;
* `IsDDMPlus`: **Definition 9.8**, the time-dependent drift-diffusion model;
* `theorem_9_9`: at almost every time `t` the conditional probability of `ℓ` is the logit
  probability with `δ b(t) / σ²`;
* `isDDMPlus_exists`, `isDDMPlus_unique`: a bounded continuous boundary has exactly one
  distribution;
* `corollary_9_9_decreasing_accuracy`: a decreasing boundary gives decreasing accuracy.

**Hypotheses.** Theorem 9.9 is printed for an arbitrary boundary `b : T → ℝ₊`. It needs `b` to be
continuous, with `b 0 > 0`: see `BoundaryCounterexamples`. That the boundary is reached with
probability one is part of the statement that `ρ` is a probability distribution on `A × T`. The
boundary may reach zero later (a collapsing boundary). With continuous time, `ρ_t` is determined
for almost every `t` only, with respect to the distribution of the response time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Equation (9.5)** (Strzalecki, p. 126): the cumulative signal `M t = t δ + σ B t`. -/
def ddmSignal (B : ℝ≥0 → Ω → ℝ) (δ σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := t * δ + σ * B t ω

/-- The signal of equation (9.5) has the law `N(t δ, t σ²)` (Strzalecki, p. 126). -/
theorem claim_9_4_signal_law {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (δ σ : ℝ) (t : ℝ≥0) :
    HasLaw (ddmSignal B δ σ t) (gaussianReal (t * δ) (.mk (σ ^ 2) (sq_nonneg σ) * t)) P := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_eval t) σ)
    (t * δ)
  simp only [mul_zero, zero_add] at h
  exact h

/-- The joint distribution `ρ` of choice and time is induced by the process `M` and the boundary
`b`: `τ` is the first time at which `|M t| ≥ b t`, it is finite almost surely, the choice `χ` is a
random variable, `ℓ` (`true`) if `M τ = b τ` and `r` (`false`) if `M τ = -b τ`, and `ρ` is the law
of `(χ, τ)`. As in the book, nothing is said about the choice when `M τ` is neither `b τ` nor
`-b τ`. -/
def InducedBy (ρ : Measure (Bool × ℝ≥0)) (b : ℝ≥0 → ℝ) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ χ : Ω → Bool, AEMeasurable χ P ∧ (∀ᵐ ω ∂P, Hits b (M · ω)) ∧
    (∀ᵐ ω ∂P, M (hitTime b (M · ω)) ω = b (hitTime b (M · ω)) → χ ω = true) ∧
    (∀ᵐ ω ∂P, M (hitTime b (M · ω)) ω = -b (hitTime b (M · ω)) → χ ω = false) ∧
    ρ = P.map fun ω => (χ ω, hitTime b (M · ω))

/-- **Definition 9.8** (Strzalecki, p. 128). The probability distribution `ρ` on `{ℓ, r} × [0, ∞)`
has a time-dependent drift-diffusion representation, `ρ ∼ DDM⁺(δ, σ, b)`: it is induced by the
boundary `b` and the signal `M t = δ t + σ B t` of a Brownian motion `B`. -/
def IsDDMPlus (ρ : Measure (Bool × ℝ≥0)) (δ σ : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧
      InducedBy ρ b P (ddmSignal B δ σ)

/-! ## Reduction to path space -/

/-- A Brownian motion is almost surely equal, at all times together, to a measurable process all
of whose paths are continuous. -/
theorem exists_continuous_modification {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : ∃ Φ : Ω → PathSpace, Measurable Φ ∧
      P.map Φ = wienerMeasure ∧ ∀ᵐ ω ∂P, (Φ ω).1 = (B · ω) := by
  classical
  set N : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact hB.cont
  set B' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else B t ω with hB'
  have hc : ∀ ω, Continuous fun t => B' t ω := fun ω => by
    by_cases h : ω ∈ N
    · simp only [hB', h, ↓reduceIte]
      exact continuous_const
    · simp only [hB', h, ↓reduceIte]
      by_contra hn
      exact h (subset_toMeasurable _ _ hn)
  have hm' : ∀ t, Measurable (B' t) := fun t => Measurable.ite hNm measurable_const (hm t)
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hpre : IsPreBrownianReal B' P := hB.toIsPreBrownianReal.congr fun t => by
    filter_upwards [hae] with ω hω
    simp only [hB', hω, ↓reduceIte]
  refine ⟨pathOf B' hc, measurable_pathOf hm' hc, map_pathOf_eq_wienerMeasure hpre hm' hc, ?_⟩
  filter_upwards [hae] with ω hω
  funext t
  simp only [pathOf, hB', hω, ↓reduceIte]

/-- Dividing a path and a boundary by the same positive number does not change whether the
boundary is reached. -/
theorem hits_scale {σ : ℝ} (hσ : 0 < σ) {b m m' : ℝ≥0 → ℝ} (h : ∀ t, m t = σ * m' t) :
    Hits b m ↔ Hits (fun t => b t / σ) m' := by
  simp only [Hits, h, abs_mul, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm σ]

/-- Dividing a path and a boundary by the same positive number does not change the hitting
time. -/
theorem hitTime_scale {σ : ℝ} (hσ : 0 < σ) {b m m' : ℝ≥0 → ℝ} (h : ∀ t, m t = σ * m' t) :
    hitTime b m = hitTime (fun t => b t / σ) m' := by
  simp only [hitTime, h, abs_mul, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm σ]

/-- A path that reaches a continuous nonnegative boundary, positive at the start, is almost surely
off zero at that time: the upper and the lower boundary are reached at different points. -/
theorem ae_boundary_pos {a : ℝ≥0 → ℝ} (ha : Continuous a) (h0 : 0 < a 0) (hn : ∀ t, 0 ≤ a t)
    (θ : ℝ) : ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 →
      0 < a (hitTime a (driftPath θ w).1) := by
  have hP := isProbabilityMeasure_wienerMeasure
  set z : ℝ≥0 := sInf {t | a t = 0} with hz
  have hcl : IsClosed {t | a t = 0} := isClosed_eq ha continuous_const
  have hnull : z ≠ 0 → ∀ᵐ w ∂wienerMeasure, (driftPath θ w).1 z ≠ 0 := fun hz0 => by
    have h1 := isPreBrownianReal_coordinate.hasLaw_eval z
    have h2 : NullSingletonClass (gaussianReal 0 z) := nullSingletonClass_gaussianReal hz0
    have h3 : wienerMeasure {w | w.1 z = -(θ * z)} = 0 := by
      have h4 : (gaussianReal 0 z) {-(θ * z)} = 0 := measure_singleton _
      rw [← h1.map_eq,
        Measure.map_apply (measurable_coordinate z) (measurableSet_singleton _)] at h4
      exact h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with w hw hw2
    refine hw ?_
    simp only [driftPath] at hw2
    linarith
  by_cases hz0 : z = 0
  · refine Eventually.of_forall fun w _ => lt_of_le_of_ne (hn _) fun h => ?_
    have h1 : a z = 0 := hcl.csInf_mem ⟨_, h.symm⟩ (OrderBot.bddBelow _)
    rw [hz0] at h1
    exact h0.ne' h1
  · filter_upwards [hnull hz0] with w hw hh
    refine lt_of_le_of_ne (hn _) fun h => hw ?_
    have h1 : a z = 0 := hcl.csInf_mem ⟨_, h.symm⟩ (OrderBot.bddBelow _)
    have h2 : z ≤ hitTime a (driftPath θ w).1 := csInf_le (OrderBot.bddBelow _) h.symm
    have h3 : hitTime a (driftPath θ w).1 ≤ z := hitTime_le (by rw [h1]; exact abs_nonneg _)
    have h4 := le_antisymm h2 h3
    by_cases hs : (driftPath θ w).1 0 = 0 ∨ |(driftPath θ w).1 0| ≤ a 0
    · have h5 := abs_eq_boundary ha (driftPath θ w).2
        (by rcases hs with hs | hs
            · rw [hs, abs_zero]; exact h0.le
            · exact hs) hh
      rw [← h4, h1] at h5
      exact abs_eq_zero.1 h5
    · push Not at hs
      have h5 : hitTime a (driftPath θ w).1 ≤ 0 := hitTime_le hs.2.le
      rw [← h4] at h5
      exact absurd (nonpos_iff_eq_zero.1 h5) hz0

/-- **The time-dependent model on path space.** If `ρ ∼ DDM⁺(δ, σ, b)` with a continuous
nonnegative boundary, positive at the start, then the boundary `b / σ` is reached almost surely by
Brownian motion with drift `δ / σ`, and `ρ` gives `ℓ` and `r` with a time in `S` the probabilities
of leaving through the upper and the lower boundary at such a time. -/
theorem isDDMPlus_path_law {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    (∀ᵐ w ∂wienerMeasure, Hits (fun t => b t / σ) (driftPath (δ / σ) w).1) ∧
    ∀ S : Set ℝ≥0, MeasurableSet S →
      ρ ({true} ×ˢ S) = wienerMeasure {w | driftPath (δ / σ) w ∈ upperHit (fun t => b t / σ) ∧
        hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 ∈ S} ∧
      ρ ({false} ×ˢ S) = wienerMeasure {w | driftPath (δ / σ) w ∈ lowerHit (fun t => b t / σ) ∧
        hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 ∈ S} := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  obtain ⟨Φ, hΦm, hΦ, hΦB⟩ := exists_continuous_modification hB hBm
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have ha0 : 0 < a 0 := div_pos h0 hσ
  have han : ∀ t, 0 ≤ a t := fun t => div_nonneg (hn t) hσ.le
  have hscale : ∀ᵐ ω ∂P, ∀ t, ddmSignal B δ σ t ω = σ * (driftPath θ (Φ ω)).1 t := by
    filter_upwards [hΦB] with ω hω t
    simp only [ddmSignal, driftPath, hω, hθ]
    field_simp
    ring
  have hset : ∀ E : Set PathSpace, MeasurableSet E → wienerMeasure E = P (Φ ⁻¹' E) := fun E hE => by
    rw [← hΦ, Measure.map_apply hΦm hE]
  have hhits : ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 := by
    have hE : MeasurableSet {w : PathSpace | Hits a (driftPath θ w).1} :=
      measurable_driftPath θ (measurableSet_hits hac)
    rw [ae_iff]
    refine (hset _ hE.compl).trans (ae_iff.1 ?_)
    filter_upwards [hhit, hscale] with ω h1 h2
    exact (hits_scale hσ h2).1 h1
  refine ⟨hhits, fun S hS => ?_⟩
  have hpos : ∀ᵐ ω ∂P, Hits a (driftPath θ (Φ ω)).1 →
      0 < a (hitTime a (driftPath θ (Φ ω)).1) :=
    ae_of_ae_map hΦm.aemeasurable (by rw [hΦ]; exact ae_boundary_pos hac ha0 han θ)
  have hzero : ∀ᵐ ω ∂P, (driftPath θ (Φ ω)).1 0 = 0 :=
    ae_of_ae_map hΦm.aemeasurable (by rw [hΦ]; exact ae_driftPath_zero θ)
  have hall : ∀ᵐ ω ∂P, hitTime b (ddmSignal B δ σ · ω) = hitTime a (driftPath θ (Φ ω)).1 ∧
      (χ ω = true ↔ driftPath θ (Φ ω) ∈ upperHit a) ∧
      (χ ω = false ↔ driftPath θ (Φ ω) ∈ lowerHit a) := by
    filter_upwards [hhit, hup, hlow, hscale, hpos, hzero] with ω k1 k2 k3 k4 k5 k6
    have e1 := hitTime_scale (b := b) hσ k4
    have k7 : Hits a (driftPath θ (Φ ω)).1 := (hits_scale hσ k4).1 k1
    have k8 := abs_eq_boundary hac (driftPath θ (Φ ω)).2 (by rw [k6, abs_zero]; exact ha0.le) k7
    have k9 := k5 k7
    rw [e1, k4] at k2 k3
    set T := hitTime a (driftPath θ (Φ ω)).1 with hT
    have e2 : b T = σ * a T := by rw [ha]; field_simp
    rw [e2] at k2 k3
    refine ⟨e1, ?_⟩
    simp only [upperHit, lowerHit, Set.mem_ofPred_eq, k7, true_and]
    rw [← hT]
    rcases abs_choice ((driftPath θ (Φ ω)).1 T) with h1 | h1
    · have h2 : (driftPath θ (Φ ω)).1 T = a T := h1.symm.trans k8
      have h3 := k2 (by rw [h2])
      refine ⟨by simp [h2, h3], ?_⟩
      rw [h3, h2]
      constructor
      · intro h4; exact absurd h4 (by decide)
      · intro h4; linarith
    · have h2 : (driftPath θ (Φ ω)).1 T = -a T := by linarith
      have h3 := k3 (by rw [h2]; ring)
      refine ⟨?_, by simp [h2, h3]⟩
      rw [h3, h2]
      constructor
      · intro h4; exact absurd h4 (by decide)
      · intro h4; linarith
  have hpair : AEMeasurable (fun ω => (χ ω, hitTime b (ddmSignal B δ σ · ω))) P := by
    refine hχ.prodMk ⟨fun ω => hitTime a (driftPath θ (Φ ω)).1,
      (measurable_hitTime hac).comp ((measurable_driftPath θ).comp hΦm), ?_⟩
    filter_upwards [hall] with ω hω using hω.1
  have hmeas : ∀ x : Bool, ρ ({x} ×ˢ S)
      = P {ω | χ ω = x ∧ hitTime b (ddmSignal B δ σ · ω) ∈ S} := fun x => by
    rw [hmap, Measure.map_apply_of_aemeasurable hpair ((measurableSet_singleton x).prod hS)]
    rfl
  constructor
  · refine (hmeas _).trans (Eq.trans ?_
      (hset _ (measurable_driftPath θ (measurableSet_upperHit hac hS))).symm)
    refine measure_congr ?_
    filter_upwards [hall] with ω hω
    refine propext ?_
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hω.1, hω.2.1]
  · refine (hmeas _).trans (Eq.trans ?_
      (hset _ (measurable_driftPath θ (measurableSet_lowerHit hac hS))).symm)
    refine measure_congr ?_
    filter_upwards [hall] with ω hω
    refine propext ?_
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hω.1, hω.2.2]

/-- The probability of a set of times is the sum over the two options. -/
theorem timeLaw_bool (ρ : Measure (Bool × ℝ≥0)) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    timeLaw ρ S = ρ ({true} ×ˢ S) + ρ ({false} ×ˢ S) := by
  rw [timeLaw_apply ρ hS, ← measure_union ?_ ((measurableSet_singleton _).prod hS)]
  · congr 1
    ext ⟨x, t⟩
    cases x <;> simp
  · rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨h1, -⟩ ⟨h2, -⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- Two measures on `{ℓ, r} × T` that agree on each option and each set of times are equal. -/
theorem measure_bool_ext {ρ ρ' : Measure (Bool × ℝ≥0)} (h : ∀ (x : Bool) (S : Set ℝ≥0),
    MeasurableSet S → ρ ({x} ×ˢ S) = ρ' ({x} ×ˢ S)) : ρ = ρ' := by
  refine Measure.ext fun E hE => ?_
  have e : E = ({true} ×ˢ {t | (true, t) ∈ E}) ∪ ({false} ×ˢ {t | (false, t) ∈ E}) := by
    ext ⟨x, t⟩
    cases x <;> simp
  have hm : ∀ x : Bool, MeasurableSet {t | (x, t) ∈ E} := fun x => measurable_prodMk_left hE
  have hd : Disjoint ({true} ×ˢ {t | (true, t) ∈ E} : Set (Bool × ℝ≥0))
      ({false} ×ˢ {t | (false, t) ∈ E}) := by
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨h1, -⟩ ⟨h2, -⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  rw [e, measure_union hd ((measurableSet_singleton _).prod (hm _)),
    measure_union hd ((measurableSet_singleton _).prod (hm _)), h _ _ (hm _), h _ _ (hm _)]

/-- **The distribution of the response time** in the time-dependent model is the distribution of
the first time at which Brownian motion with drift `δ / σ` reaches the boundary `b / σ`. -/
theorem isDDMPlus_timeLaw {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    timeLaw ρ = wienerMeasure.map
      fun w => hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 := by
  obtain ⟨hh, hlaw⟩ := isDDMPlus_path_law hσ hb h0 hn h
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have ha0 : 0 < a 0 := div_pos h0 hσ
  have hpos := ae_boundary_pos hac ha0 (fun t => div_nonneg (hn t) hσ.le) θ
  refine Measure.ext fun S hS => ?_
  have hm : MeasurableSet {w | driftPath θ w ∈ lowerHit a ∧
      hitTime a (driftPath θ w).1 ∈ S} := measurable_driftPath θ (measurableSet_lowerHit hac hS)
  have hm' : Measurable fun w => hitTime a (driftPath θ w).1 :=
    (measurable_hitTime hac).comp (measurable_driftPath θ)
  rw [timeLaw_bool ρ hS, (hlaw S hS).1, (hlaw S hS).2, ← measure_union₀ hm.nullMeasurableSet,
    Measure.map_apply hm' hS]
  · refine measure_congr ?_
    filter_upwards [hh, ae_driftPath_zero θ] with w hw h1
    refine propext ?_
    change (_ ∧ _ ∨ _ ∧ _) ↔ _ ∈ S
    rw [← or_and_right]
    refine and_iff_right ?_
    have h2 := abs_eq_boundary hac (driftPath θ w).2 (by rw [h1, abs_zero]; exact ha0.le) hw
    rcases abs_choice ((driftPath θ w).1 (hitTime a (driftPath θ w).1)) with h3 | h3
    · exact Or.inl ⟨hw, h3.symm.trans h2⟩
    · exact Or.inr ⟨hw, by linarith⟩
  · refine measure_mono_null ?_ (ae_iff.1 hpos)
    rintro w ⟨⟨h1, -⟩, h2, -⟩ h3
    have h4 := h3 h1.1
    have h5 := h1.2.symm.trans h2.2
    linarith

/-- Multiplying the drift, the noise and the boundary by the same positive number does not change
the distribution of choice and time. -/
theorem isDDMPlus_scale {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} {c : ℝ} (hc : 0 < c)
    (h : IsDDMPlus ρ δ σ b) : IsDDMPlus ρ (c * δ) (c * σ) fun t => c * b t := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  have hs : ∀ ω t, ddmSignal B (c * δ) (c * σ) t ω = c * ddmSignal B δ σ t ω := fun ω t => by
    simp only [ddmSignal]; ring
  have e : (fun t => c * b t / c) = b := by funext t; field_simp
  have hτ : ∀ ω, hitTime (fun t => c * b t) (ddmSignal B (c * δ) (c * σ) · ω)
      = hitTime b (ddmSignal B δ σ · ω) := fun ω => by
    rw [hitTime_scale hc (hs ω), e]
  refine ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hhit] with ω hω
    rw [hits_scale hc (hs ω), e]
    exact hω
  · filter_upwards [hup] with ω hω h1
    rw [hτ, hs] at h1
    exact hω (mul_left_cancel₀ hc.ne' h1)
  · filter_upwards [hlow] with ω hω h1
    rw [hτ, hs, ← mul_neg] at h1
    exact hω (mul_left_cancel₀ hc.ne' h1)
  · simp only [hτ]
    exact hmap

/-- Exchanging the two options changes the sign of the drift. -/
theorem isDDMPlus_swap {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ}
    (hb : Continuous b) (h : IsDDMPlus ρ δ σ b) :
    IsDDMPlus (ρ.map (Prod.map not id)) (-δ) σ b := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  have hs : ∀ ω t, ddmSignal (-B) (-δ) σ t ω = -ddmSignal B δ σ t ω := fun ω t => by
    simp only [ddmSignal, Pi.neg_apply]; ring
  have hτ : ∀ ω, hitTime b (ddmSignal (-B) (-δ) σ · ω) = hitTime b (ddmSignal B δ σ · ω) :=
    fun ω => by simp only [hitTime, hs, abs_neg]
  have hm : Measurable (Prod.map not id : Bool × ℝ≥0 → Bool × ℝ≥0) :=
    (measurable_of_countable not).prodMap measurable_id
  have hae : AEMeasurable (fun ω => (χ ω, hitTime b (ddmSignal B δ σ · ω))) P := by
    obtain ⟨Φ, hΦm, -, hΦB⟩ := exists_continuous_modification hB hBm
    have hX : ∀ t, Measurable fun ω => t * δ + σ * (Φ ω).1 t := fun t =>
      ((measurable_coordinate t).comp hΦm).const_mul σ |>.const_add _
    have hXc : ∀ ω, Continuous fun t : ℝ≥0 => (t : ℝ) * δ + σ * (Φ ω).1 t := fun ω =>
      (NNReal.continuous_coe.mul_const δ).add ((Φ ω).2.const_mul σ)
    refine hχ.prodMk ⟨_, (measurable_hitTime hb).comp (measurable_pathOf hX hXc), ?_⟩
    filter_upwards [hΦB] with ω hω
    simp only [Function.comp, pathOf, ddmSignal, hω]
  refine ⟨?_, Ω, mΩ, P, -B, hB.neg, fun t => (hBm t).neg, fun ω => !χ ω,
    (measurable_of_countable not).comp_aemeasurable hχ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · filter_upwards [hhit] with ω hω
    simp only [Hits, hs, abs_neg]
    exact hω
  · filter_upwards [hlow] with ω hω h1
    rw [hτ, hs] at h1
    simp [hω (by linarith)]
  · filter_upwards [hup] with ω hω h1
    rw [hτ, hs] at h1
    simp [hω (by linarith)]
  · simp only [hτ]
    rw [hmap, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hae]
    rfl

/-! ## Theorem 9.9 -/

/-- The conditional choice probabilities of Theorem 9.9: logit in `δ b(t) / σ²`. -/
noncomputable def ddmChoice (δ σ : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : Bool) : ℝ :=
  if x then logitShare (δ * b t / σ ^ 2) else logitShare (-(δ * b t / σ ^ 2))

/-- **Theorem 9.9** (Fudenberg, Strack and Strzalecki; Strzalecki, p. 129). If
`ρ ∼ DDM⁺(δ, σ, b)`, with a continuous boundary `b ≥ 0` and `b 0 > 0`, then
`ρ_t(ℓ) = e^(δ b(t) / σ²) / (e^(δ b(t) / σ²) + e^(-δ b(t) / σ²))`. -/
theorem theorem_9_9 {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    IsChoiceGiven ρ (ddmChoice δ σ b) := by
  obtain ⟨-, hlaw⟩ := isDDMPlus_path_law hσ hb h0 hn h
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have hup : ∀ S, MeasurableSet S →
      ρ ({true} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a :=
    fun S hS => (hlaw S hS).1.trans (drift_upper_law hac θ hS)
  have hlow : ∀ S, MeasurableSet S →
      ρ ({false} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (hitDensity a (-θ) t) ∂hitMeasure a :=
    fun S hS => (hlaw S hS).2.trans (drift_lower_law hac θ hS)
  have hd1 := (measurable_hitDensity hac θ).ennreal_ofReal
  have hd2 := (measurable_hitDensity hac (-θ)).ennreal_ofReal
  have hT : timeLaw ρ = (hitMeasure a).withDensity
      fun t => ENNReal.ofReal (hitDensity a θ t) + ENNReal.ofReal (hitDensity a (-θ) t) := by
    refine Measure.ext fun S hS => ?_
    rw [timeLaw_bool ρ hS, hup S hS, hlow S hS, withDensity_apply _ hS, lintegral_add_left hd1]
  have hκm : ∀ s : ℝ, Measurable fun t => logitShare (s * (δ * b t / σ ^ 2)) := fun s =>
    continuous_logitShare.measurable.comp (by have := hb.measurable; fun_prop)
  have hκ : ∀ x, Measurable fun t => ddmChoice δ σ b t x := fun x => by
    cases x
    · simpa [ddmChoice] using hκm (-1)
    · simpa [ddmChoice] using hκm 1
  have hshare : ∀ (c : ℝ) (t : ℝ≥0), c ^ 2 = θ ^ 2 → ENNReal.ofReal (hitDensity a c t)
      = (ENNReal.ofReal (hitDensity a c t) + ENNReal.ofReal (hitDensity a (-c) t))
        * ENNReal.ofReal (logitShare (c * a t)) := fun c t hc => by
    have p1 : ∀ c' : ℝ, 0 < hitDensity a c' t := fun c' => Real.exp_pos _
    rw [← ENNReal.ofReal_add (p1 _).le (p1 _).le, ← ENNReal.ofReal_mul (add_pos (p1 _) (p1 _)).le]
    congr 1
    have e1 : ∀ c' : ℝ, hitDensity a c' t = Real.exp (c' * a t) * Real.exp (-(c' ^ 2 * t / 2)) :=
      fun c' => by rw [hitDensity, sub_eq_add_neg, Real.exp_add]
    rw [e1, e1, logitShare, neg_sq, neg_mul]
    field_simp
  have harg : ∀ t, θ * a t = δ * b t / σ ^ 2 := fun t => by
    rw [hθ, ha]; field_simp
  refine ⟨hκ, fun t x => ?_, fun x S hS => ?_⟩
  · unfold ddmChoice
    split_ifs <;> exact (logitShare_pos _).le
  · have h5 := setLIntegral_withDensity_eq_setLIntegral_mul (hitMeasure a) (hd1.add hd2)
      (hκ x).ennreal_ofReal hS
    rw [hT]
    refine Eq.trans ?_ h5.symm
    cases x
    · rw [hlow S hS]
      refine lintegral_congr fun t => ?_
      refine (hshare (-θ) t (by ring)).trans ?_
      rw [neg_neg, add_comm, neg_mul, harg]
      simp [ddmChoice]
    · rw [hup S hS]
      refine lintegral_congr fun t => ?_
      refine (hshare θ t rfl).trans ?_
      rw [harg]
      simp [ddmChoice]

/-- **Theorem 9.9** for the conditional distribution: for almost every response time `t`, the
regular conditional probability `ρ_t(ℓ)` is the logit probability. -/
theorem theorem_9_9_conditional {ρ : Measure (Bool × ℝ≥0)} [IsFiniteMeasure ρ] {δ σ : ℝ}
    {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t)
    (h : IsDDMPlus ρ δ σ b) : ∀ᵐ t ∂timeLaw ρ, (choiceAt ρ t).real {true}
      = Real.exp (δ * b t / σ ^ 2)
        / (Real.exp (δ * b t / σ ^ 2) + Real.exp (-(δ * b t / σ ^ 2))) := by
  have h1 := ((isChoiceGiven_iff ρ _).1 (theorem_9_9 hσ hb h0 hn h)).2.2
  filter_upwards [h1] with t ht
  exact ht true

/-- The distribution of the time-dependent model is determined by its parameters. -/
theorem isDDMPlus_unique {ρ ρ' : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b)
    (h' : IsDDMPlus ρ' δ σ b) : ρ = ρ' := by
  refine measure_bool_ext fun x S hS => ?_
  have h1 := (isDDMPlus_path_law hσ hb h0 hn h).2 S hS
  have h2 := (isDDMPlus_path_law hσ hb h0 hn h').2 S hS
  cases x
  · exact h1.2.trans h2.2.symm
  · exact h1.1.trans h2.1.symm

/-- A boundary with a finite upper bound is reached almost surely, whatever the drift. -/
theorem ae_hits_of_bounded {a : ℝ≥0 → ℝ} {K : ℝ} (hK : ∀ t, a t ≤ K) (θ : ℝ) :
    ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 := by
  filter_upwards [ae_hits_const (a := max K 1) (by positivity) θ] with w hw
  obtain ⟨t, ht⟩ := hw
  exact ⟨t, ((hK t).trans (le_max_left _ _)).trans ht⟩

/-- **Existence.** For every drift, every noise `σ > 0` and every continuous boundary that is
reached with probability one, there is a distribution `ρ ∼ DDM⁺(δ, σ, b)`. -/
theorem isDDMPlus_exists_of_hits {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b)
    (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t)
    (hh : ∀ᵐ w ∂wienerMeasure, Hits (fun t => b t / σ) (driftPath (δ / σ) w).1) :
    ∃ ρ, IsDDMPlus ρ δ σ b := by
  classical
  have hP := isProbabilityMeasure_wienerMeasure
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have han : ∀ t, 0 ≤ a t := fun t => div_nonneg (hn t) hσ.le
  set W : ℝ≥0 → PathSpace → ℝ := fun t w => w.1 t with hW
  have hB : IsBrownianReal W wienerMeasure :=
    ⟨isPreBrownianReal_coordinate, Eventually.of_forall fun w => w.2⟩
  have hscale : ∀ (w : PathSpace) t, ddmSignal W δ σ t w = σ * (driftPath θ w).1 t := fun w t => by
    simp only [ddmSignal, driftPath, hW, hθ]
    field_simp
    ring
  set χ : PathSpace → Bool := fun w => decide (driftPath θ w ∈ upperHit a) with hχ
  have hχm : Measurable χ := by
    refine measurable_to_bool ?_
    have e : χ ⁻¹' {true} = driftPath θ ⁻¹' upperHit a := by
      ext w; simp [hχ]
    rw [e]
    exact measurable_driftPath θ (measurableSet_upperHit_self hac)
  have hτ : (fun w => hitTime b (ddmSignal W δ σ · w)) = fun w => hitTime a (driftPath θ w).1 :=
    funext fun w => hitTime_scale hσ (hscale w)
  have hτm : Measurable fun w => hitTime b (ddmSignal W δ σ · w) := by
    rw [hτ]
    exact (measurable_hitTime hac).comp (measurable_driftPath θ)
  refine ⟨wienerMeasure.map fun w => (χ w, hitTime b (ddmSignal W δ σ · w)), ?_,
    PathSpace, inferInstance, wienerMeasure, W, hB, measurable_coordinate, χ,
    hχm.aemeasurable, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply (hχm.prodMk hτm) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · filter_upwards [hh] with w hw
    exact (hits_scale hσ (hscale w)).2 hw
  · filter_upwards [hh] with w hw h1
    rw [congrFun hτ w, hscale] at h1
    refine decide_eq_true ⟨hw, ?_⟩
    change _ = b _ / σ
    rw [← h1]
    field_simp
  · filter_upwards [hh, ae_boundary_pos hac (div_pos h0 hσ) han θ] with w hw h2 h1
    rw [congrFun hτ w, hscale] at h1
    refine decide_eq_false fun h3 => ?_
    have h4 := h2 hw
    have h5 : b (hitTime a (driftPath θ w).1) = σ * a (hitTime a (driftPath θ w).1) := by
      rw [ha]; field_simp
    rw [h3.2, h5] at h1
    have := mul_pos hσ h4
    linarith

/-- A bounded continuous boundary has a distribution `ρ ∼ DDM⁺(δ, σ, b)`. -/
theorem isDDMPlus_exists (δ : ℝ) {σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b)
    (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) {K : ℝ} (hK : ∀ t, b t ≤ K) : ∃ ρ, IsDDMPlus ρ δ σ b :=
  isDDMPlus_exists_of_hits hσ hb h0 hn
    (ae_hits_of_bounded (K := K / σ) (fun t => div_le_div_of_nonneg_right (hK t) hσ.le) _)

/-- **A decreasing boundary gives decreasing accuracy** (Strzalecki, p. 129). For a drift
`δ > 0`, so that `ℓ` is the correct option, `ρ_t(ℓ)` is a decreasing function of the response
time `t`; it is strictly decreasing where the boundary is. For `δ < 0` the same holds for
`ρ_t(r)`. -/
theorem corollary_9_9_decreasing_accuracy {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ}
    (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (hanti : Antitone b)
    (h : IsDDMPlus ρ δ σ b) : IsChoiceGiven ρ (ddmChoice δ σ b) ∧
      (0 < δ → (Antitone fun t => ddmChoice δ σ b t true) ∧
        ∀ s t, b t < b s → ddmChoice δ σ b t true < ddmChoice δ σ b s true) ∧
      (δ < 0 → (Antitone fun t => ddmChoice δ σ b t false) ∧
        ∀ s t, b t < b s → ddmChoice δ σ b t false < ddmChoice δ σ b s false) := by
  have hs2 : 0 < σ ^ 2 := by positivity
  refine ⟨theorem_9_9 hσ hb h0 hn h, fun hδ => ⟨fun s t hst => ?_, fun s t hst => ?_⟩,
    fun hδ => ⟨fun s t hst => ?_, fun s t hst => ?_⟩⟩
  · simp only [ddmChoice, ↓reduceIte]
    refine strictMono_logitShare.monotone ?_
    have := hanti hst
    gcongr
  · simp only [ddmChoice, ↓reduceIte]
    refine strictMono_logitShare ?_
    gcongr
  · simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
    refine strictMono_logitShare.monotone ?_
    rw [← neg_div, ← neg_div, ← neg_mul, ← neg_mul]
    have h1 := hanti hst
    have h2 : 0 < -δ := neg_pos.2 hδ
    gcongr
  · simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
    refine strictMono_logitShare ?_
    rw [← neg_div, ← neg_div, ← neg_mul, ← neg_mul]
    have h2 : 0 < -δ := neg_pos.2 hδ
    gcongr

end Strzalecki.ResponseTimes
