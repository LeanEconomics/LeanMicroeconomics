/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.LearningCurve
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exercise 1.7 (i): the marginal condition derived from optimality of the path

Tirole, Exercise 1.7, p. 72, and the Answers, p. 89 ("For a formal proof, use the Pontryagin
theory of optimal control").

The monopolist chooses an output path `q` on `[0, ∞)`; experience is
`ω(t) = ω₀ + ∫₀ᵗ q`, and the objective is
`J(q) = ∫₀^∞ [R(q(t)) − c(ω(t))q(t)] e^{−rt} dt` (`learningObjective`).
Instead of Pontryagin's principle we use a direct variational argument.

* `learning_gateaux`: for every continuous, compactly supported variation `h`, the map
  `ε ↦ J(q + εh)` is differentiable at `0` with derivative
  `∫₀^∞ h(t)[e^{−rt}R'(q(t)) − Ψ(t)] dt`, where `Ψ(t) = ∫_t^∞ r c(ω(s)) e^{−rs} ds`
  (`discountedTail`) is `e^{−rt}A(t)`. The future-cost effect of `h` (it shifts experience at
  all later dates) is handled exactly, by writing the cost as `d/dt` of a primitive of `c`
  along the path and integrating by parts twice; only continuity of `c` is used.
* `exercise_1_7_i_necessity`: if `q` is not improved by any small smooth compactly supported
  variation on `(0, ∞)`, then `R'(q(t)) = A(t)` for every `t > 0` (fundamental lemma of the
  calculus of variations, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* `exercise_1_7_i_derivation`: under the book's hypotheses (`c > 0`, `c' < 0`), the same
  condition in the printed form `MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`.
* `exercise_1_7_i_necessity_instance`: all hypotheses of `exercise_1_7_i_necessity`, optimality
  included, hold for a concrete model.

Departures (docs/corrections.md, correction 15): the admissible paths are continuous with
`0 ≤ q ≤ Q` (bounded output); `R` is differentiable on `ℝ` with continuous `R'`; optimality is
needed only against small variations `q + εh`.
-/

namespace TIO.Monopoly

open Set Filter Topology MeasureTheory

/-- Experience along the output path `q`: `ω(t) = ω₀ + ∫₀ᵗ q(s) ds` (Tirole, Exercise 1.7,
p. 72: `dω/dt = q`). -/
noncomputable def experience (ω₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ := ω₀ + ∫ s in (0 : ℝ)..t, q s

/-- The monopolist's objective `∫₀^∞ [R(q(t)) − c(ω(t))q(t)] e^{−rt} dt` (Tirole, Exercise 1.7,
p. 72). -/
noncomputable def learningObjective (r ω₀ : ℝ) (R c q : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, (R (q t) - c (experience ω₀ q t) * q t) * Real.exp (-(r * t))

/-- A primitive of the unit cost, `G(x) = ∫_{ω₀}^x c`. -/
noncomputable def costPrimitive (ω₀ : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in ω₀..x, c y

/-- The discounted tail `Ψ(t) = ∫_t^∞ r U(s) e^{−rs} ds`, equal to `e^{−rt}A(t)`. -/
noncomputable def discountedTail (r : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, r * U s * Real.exp (-(r * s))

theorem experience_hasDerivAt {q : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (experience ω₀ q) (q t) t :=
  ((hq.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add ω₀

theorem experience_continuous {q : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) :
    Continuous (experience ω₀ q) :=
  continuous_iff_continuousAt.2 (fun t => (experience_hasDerivAt ω₀ hq t).continuousAt)

theorem experience_ge {q : ℝ → ℝ} (ω₀ : ℝ) (hq0 : ∀ t, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) :
    ω₀ ≤ experience ω₀ q t := by
  unfold experience
  have := intervalIntegral.integral_nonneg (μ := volume) ht (fun s _ => hq0 s)
  linarith

theorem experience_zero (ω₀ : ℝ) (q : ℝ → ℝ) : experience ω₀ q 0 = ω₀ := by
  simp [experience]

theorem experience_add {q h : ℝ → ℝ} (ω₀ : ℝ) (hq : Continuous q) (hh : Continuous h)
    (ε t : ℝ) : experience ω₀ (fun s => q s + ε * h s) t =
      experience ω₀ q t + ε * ∫ s in (0 : ℝ)..t, h s := by
  unfold experience
  rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
    ((hh.intervalIntegrable _ _).const_mul ε), intervalIntegral.integral_const_mul]
  ring

theorem primitive_abs_le {h : ℝ → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) {t : ℝ}
    (ht : 0 ≤ t) : |∫ s in (0 : ℝ)..t, h s| ≤ ∫ x, |h x| := by
  have hi : Integrable (fun x => |h x|) := (hh.integrable_of_hasCompactSupport hs).abs
  calc |∫ s in (0 : ℝ)..t, h s| ≤ ∫ s in (0 : ℝ)..t, |h s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ = ∫ s in Ioc 0 t, |h s| := intervalIntegral.integral_of_le ht
    _ ≤ ∫ x, |h x| := setIntegral_le_integral hi (Eventually.of_forall (fun x => abs_nonneg _))

/-- A continuous function bounded on `(0, ∞)`, times `e^{−rt}`, is integrable on `(0, ∞)`. -/
theorem expw_integrable {r K : ℝ} {g : ℝ → ℝ} (hr : 0 < r) (hg : Continuous g)
    (hK : ∀ t, 0 < t → |g t| ≤ K) :
    IntegrableOn (fun t => g t * Real.exp (-(r * t))) (Ioi 0) := by
  have h0 : IntegrableOn (fun s => Real.exp (-(r * s))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_discount hr 0 0) (fun s _ => ?_) measurableSet_Ioi
    simp only [sub_zero]
  refine h0.bdd_mul hg.aestronglyMeasurable (c := K) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
  rw [Real.norm_eq_abs]
  exact hK s hs

theorem exp_neg_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun s => Real.exp (-(r * s))) (-r * Real.exp (-(r * x))) x := by
  have h1 : HasDerivAt (fun s => -(r * s)) (-r) x :=
    (((hasDerivAt_id' x).const_mul r).neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

theorem exp_neg_tendsto {r : ℝ} (hr : 0 < r) (K : ℝ) :
    Tendsto (fun t => K * Real.exp (-(r * t))) atTop (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hr))
  simpa using h.const_mul K

theorem costPrimitive_hasDerivAt {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) (x : ℝ) :
    HasDerivAt (costPrimitive ω₀ c) (c x) x :=
  (hc.integral_hasStrictDerivAt ω₀ x).hasDerivAt

theorem costPrimitive_continuous {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) :
    Continuous (costPrimitive ω₀ c) :=
  continuous_iff_continuousAt.2 (fun x => (costPrimitive_hasDerivAt ω₀ hc x).continuousAt)

/-- With `c` positive and nonincreasing, the primitive is `c(L)`-Lipschitz on `[L, ∞)`. -/
theorem costPrimitive_sub_le {c : ℝ → ℝ} (ω₀ : ℝ) (hc : Continuous c) (hanti : Antitone c)
    (hpos : ∀ x, 0 < c x) {L x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    |costPrimitive ω₀ c x - costPrimitive ω₀ c y| ≤ c L * |x - y| := by
  unfold costPrimitive
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := c L)
    (f := c) (fun z hz => by
      have hz' := Set.uIoc_subset_uIcc hz
      rw [Set.mem_uIcc] at hz'
      have hLz : L ≤ z := by rcases hz' with h | h <;> linarith [h.1]
      rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
      exact hanti hLz)
  rw [Real.norm_eq_abs] at h
  exact h

/-- The revenue part of the variation: `ε ↦ ∫₀^∞ [R(q + εh) − R(q)] e^{−rt}` has derivative
`∫₀^∞ R'(q)h e^{−rt}` at `0`. -/
theorem learning_revenue_deriv {R R' q h : ℝ → ℝ} {r Q : ℝ} (hR : ∀ x, HasDerivAt R (R' x) x)
    (hR' : Continuous R') (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => ∫ t in Ioi 0, (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
      (∫ t in Ioi 0, R' (q t) * h t * Real.exp (-(r * t))) 0 := by
  have hRc : Continuous R := continuous_iff_continuousAt.2 (fun x => (hR x).continuousAt)
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(Q + Bh)) (b := Q + Bh)).exists_bound_of_continuousOn
    hR'.continuousOn
  have hbsupp : HasCompactSupport (fun t => M * ‖h t‖ * Real.exp (-(r * t))) := by
    refine hs.mono ?_
    intro t ht
    rw [Function.mem_support] at ht ⊢
    intro h0
    apply ht
    simp [h0]
  have hbint : Integrable (fun t => M * ‖h t‖ * Real.exp (-(r * t))) :=
    (by fun_prop : Continuous (fun t => M * ‖h t‖ * Real.exp (-(r * t)))
      ).integrable_of_hasCompactSupport hbsupp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (F := fun ε t => (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
    (F' := fun ε t => R' (q t + ε * h t) * h t * Real.exp (-(r * t)))
    (bound := fun t => M * ‖h t‖ * Real.exp (-(r * t))) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall (fun ε => (by fun_prop : Continuous (fun t =>
      (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))).aestronglyMeasurable))
    (by simp only [zero_mul, add_zero, sub_self]; exact integrable_zero _ _ _)
    ((by fun_prop : Continuous (fun t =>
      R' (q t + 0 * h t) * h t * Real.exp (-(r * t)))).aestronglyMeasurable)
    (Eventually.of_forall (fun t ε hε => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have hht : |h t| ≤ Bh := by rw [← Real.norm_eq_abs]; exact hBh t
      have hεh : |ε * h t| ≤ Bh := by
        rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (h t)]
      have hmem : q t + ε * h t ∈ Icc (-(Q + Bh)) (Q + Bh) := by
        rw [abs_le] at hεh
        constructor <;> linarith [hq0 t, hqQ t]
      have hb := hM _ hmem
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr))
    hbint.integrableOn
    (Eventually.of_forall (fun t ε _ => by
      have h1 : HasDerivAt (fun ε => q t + ε * h t) (h t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (h t)).const_add (q t)
      exact (((hR (q t + ε * h t)).comp ε h1).sub_const (R (q t))).mul_const
        (Real.exp (-(r * t)))))
  have h2 := key.2
  simp only [zero_mul, add_zero] at h2
  exact h2

/-- The cost part of the variation, through the primitive `G` of `c`:
`ε ↦ ∫₀^∞ [G(ω + εH) − G(ω)] e^{−rt}` (with `H(t) = ∫₀ᵗ h`) has derivative
`∫₀^∞ c(ω)H e^{−rt}` at `0`. -/
theorem learning_cost_deriv {c q h : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
        ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
          Real.exp (-(r * t)))
      (∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) *
        Real.exp (-(r * t))) 0 := by
  set Hb := ∫ x, |h x| with hHb
  set ω := experience ω₀ q with hωdef
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωc : Continuous ω := experience_continuous ω₀ hq
  have hGc : Continuous (costPrimitive ω₀ c) := costPrimitive_continuous ω₀ hc
  have hbint : IntegrableOn (fun t => c (ω₀ - Hb) * Hb * Real.exp (-(r * t))) (Ioi 0) :=
    expw_integrable hr continuous_const (fun _ _ => le_abs_self _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (F := fun ε t => (costPrimitive ω₀ c (ω t + ε * H t) - costPrimitive ω₀ c (ω t)) *
      Real.exp (-(r * t)))
    (F' := fun ε t => c (ω t + ε * H t) * H t * Real.exp (-(r * t)))
    (bound := fun t => c (ω₀ - Hb) * Hb * Real.exp (-(r * t))) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall (fun ε => (by fun_prop : Continuous (fun t =>
      (costPrimitive ω₀ c (ω t + ε * H t) - costPrimitive ω₀ c (ω t)) *
        Real.exp (-(r * t)))).aestronglyMeasurable))
    (by simp only [zero_mul, add_zero, sub_self]; exact integrable_zero _ _ _)
    ((by fun_prop : Continuous (fun t =>
      c (ω t + 0 * H t) * H t * Real.exp (-(r * t)))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht ε hε => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have hHt : |H t| ≤ Hb := primitive_abs_le hh hs (le_of_lt ht)
      have hωt : ω₀ ≤ ω t := experience_ge ω₀ hq0 (le_of_lt ht)
      have hεH : |ε * H t| ≤ Hb := by
        rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (H t)]
      have hcle : c (ω t + ε * H t) ≤ c (ω₀ - Hb) := by
        apply hanti
        rw [abs_le] at hεH
        linarith
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hpos _)]
      gcongr
      exact (hpos _).le)))
    hbint
    (Eventually.of_forall (fun t ε _ => by
      have h1 : HasDerivAt (fun ε => ω t + ε * H t) (H t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (H t)).const_add (ω t)
      exact (((costPrimitive_hasDerivAt ω₀ hc (ω t + ε * H t)).comp ε h1).sub_const
        (costPrimitive ω₀ c (ω t))).mul_const (Real.exp (-(r * t)))))
  have h2 := key.2
  simp only [zero_mul, add_zero] at h2
  exact h2

/-- The objective's integrand is integrable along any continuous bounded path whose experience
stays above `L` on `(0, ∞)`. -/
theorem learning_integrand_integrable {R c p : ℝ → ℝ} {r ω₀ P L : ℝ} (hr : 0 < r)
    (hR : Continuous R) (hc : Continuous c) (hanti : Antitone c) (hpos : ∀ x, 0 < c x)
    (hp : Continuous p) (hP : ∀ t, |p t| ≤ P) (hL : ∀ t, 0 < t → L ≤ experience ω₀ p t) :
    IntegrableOn (fun t => (R (p t) - c (experience ω₀ p t) * p t) * Real.exp (-(r * t)))
      (Ioi 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -P) (b := P)).exists_bound_of_continuousOn
    hR.continuousOn
  have hωc := experience_continuous ω₀ hp
  refine expw_integrable hr (by fun_prop) (K := M + c L * P) (fun t ht => ?_)
  have hmem : p t ∈ Icc (-P) P := abs_le.1 (hP t)
  have h1 : |R (p t)| ≤ M := by rw [← Real.norm_eq_abs]; exact hM _ hmem
  have h2 : |c (experience ω₀ p t) * p t| ≤ c L * P := by
    rw [abs_mul, abs_of_pos (hpos _)]
    exact mul_le_mul (hanti (hL t ht)) (hP t) (abs_nonneg _) (hpos _).le
  calc |R (p t) - c (experience ω₀ p t) * p t| ≤ |R (p t)| + |c (experience ω₀ p t) * p t| :=
        abs_sub _ _
    _ ≤ M + c L * P := add_le_add h1 h2

/-- Integration by parts for the cost difference: for every `ε`,
`∫₀^∞ [c(ω_ε)q_ε − c(ω)q] e^{−rt} = r ∫₀^∞ [G(ω + εH) − G(ω)] e^{−rt}`, where `q_ε = q + εh`,
`ω_ε = ω + εH` is its experience and `G` a primitive of `c`. -/
theorem learning_cost_ibp {c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h) (hs : HasCompactSupport h) (ε : ℝ) :
    IntegrableOn (fun t => (c (experience ω₀ (fun s => q s + ε * h s) t) * (q t + ε * h t) -
        c (experience ω₀ q t) * q t) * Real.exp (-(r * t))) (Ioi 0) ∧
    ∫ t in Ioi 0, (c (experience ω₀ (fun s => q s + ε * h s) t) * (q t + ε * h t) -
        c (experience ω₀ q t) * q t) * Real.exp (-(r * t)) =
      r * ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
        ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
          Real.exp (-(r * t)) := by
  set Hb := ∫ x, |h x| with hHb
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  set ω := experience ω₀ q with hωdef
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  set G := costPrimitive ω₀ c with hGdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωd : ∀ t, HasDerivAt ω (q t) t := experience_hasDerivAt ω₀ hq
  have hωc : Continuous ω := experience_continuous ω₀ hq
  have hGd : ∀ x, HasDerivAt G (c x) x := costPrimitive_hasDerivAt ω₀ hc
  have hGc : Continuous G := costPrimitive_continuous ω₀ hc
  have hadd : ∀ t, experience ω₀ (fun s => q s + ε * h s) t = ω t + ε * H t :=
    experience_add ω₀ hq hh ε
  simp only [hadd]
  set L := ω₀ - |ε| * Hb with hLdef
  have hHt : ∀ t, 0 < t → |H t| ≤ Hb := fun t ht => primitive_abs_le hh hs ht.le
  have hεH : ∀ t, 0 < t → |ε * H t| ≤ |ε| * Hb := fun t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHt t ht) (abs_nonneg ε)
  have hωt : ∀ t, 0 < t → ω₀ ≤ ω t := fun t ht => experience_ge ω₀ hq0 ht.le
  have hHb0 : 0 ≤ Hb := integral_nonneg (fun x => abs_nonneg _)
  have hLω : ∀ t, 0 < t → L ≤ ω t := fun t ht => by
    have := mul_nonneg (abs_nonneg ε) hHb0; linarith [hωt t ht]
  have hLωε : ∀ t, 0 < t → L ≤ ω t + ε * H t := fun t ht => by
    have := abs_le.1 (hεH t ht); linarith [hωt t ht]
  set u : ℝ → ℝ := fun t => G (ω t + ε * H t) - G (ω t) with hudef
  set u' : ℝ → ℝ := fun t => c (ω t + ε * H t) * (q t + ε * h t) - c (ω t) * q t with hu'def
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t =>
    ((hGd _).comp t ((hωd t).add ((hHd t).const_mul ε))).sub ((hGd _).comp t (hωd t))
  have hub : ∀ t, 0 < t → |u t| ≤ c L * (|ε| * Hb) := fun t ht => by
    have := costPrimitive_sub_le ω₀ hc hanti hpos (hLωε t ht) (hLω t ht)
    rw [show ω t + ε * H t - ω t = ε * H t by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hεH t ht) (hpos L).le)
  have huc : Continuous u := by fun_prop
  have hu'c : Continuous u' := by fun_prop
  have hu'b : ∀ t, 0 < t → |u' t| ≤ c L * (Q + |ε| * Bh) + c L * Q := fun t ht => by
    have hqe : |q t + ε * h t| ≤ Q + |ε| * Bh := by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      have h2 : |q t| ≤ Q := by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
      exact (abs_add_le _ _).trans (add_le_add h2 h1)
    have hqb : |q t| ≤ Q := by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
    calc |u' t| ≤ |c (ω t + ε * H t) * (q t + ε * h t)| + |c (ω t) * q t| := abs_sub _ _
      _ ≤ c L * (Q + |ε| * Bh) + c L * Q := by
        rw [abs_mul, abs_mul, abs_of_pos (hpos _), abs_of_pos (hpos _)]
        exact add_le_add (mul_le_mul (hanti (hLωε t ht)) hqe (abs_nonneg _) (hpos L).le)
          (mul_le_mul (hanti (hLω t ht)) hqb (abs_nonneg _) (hpos L).le)
  have hu'int : IntegrableOn (fun t => u' t * Real.exp (-(r * t))) (Ioi 0) :=
    expw_integrable hr hu'c hu'b
  refine ⟨hu'int, ?_⟩
  have huv' : IntegrableOn (u * fun t => -r * Real.exp (-(r * t))) (Ioi 0) := by
    have := expw_integrable hr (by fun_prop : Continuous (fun t => -r * u t))
      (K := r * (c L * (|ε| * Hb))) (fun t ht => by
        rw [abs_mul, abs_neg, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (hub t ht) hr.le)
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hu'v : IntegrableOn (u' * fun t => Real.exp (-(r * t))) (Ioi 0) := hu'int
  have hzero : Tendsto (u * fun t => Real.exp (-(r * t))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (u * fun t => Real.exp (-(r * t))) := by
      exact huc.mul (by fun_prop)
    have h0 : (u * fun t => Real.exp (-(r * t))) 0 = 0 := by
      simp [hudef, hHdef]
    have := hcont.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * fun t => Real.exp (-(r * t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (exp_neg_tendsto hr (c L * (|ε| * Hb)))
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hub t ht) (Real.exp_pos _).le
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ => hu t)
    (fun t _ => exp_neg_hasDerivAt r t) huv' hu'v hzero hinf
  have hleft : ∫ t in Ioi 0, u t * (-r * Real.exp (-(r * t))) =
      -r * ∫ t in Ioi 0, u t * Real.exp (-(r * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hleft] at hibp
  have : ∫ t in Ioi 0, u' t * Real.exp (-(r * t)) =
      r * ∫ t in Ioi 0, u t * Real.exp (-(r * t)) := by
    linarith
  exact this

/-- The objective along `q + εh` splits into the objective along `q`, the revenue change and
`r` times the cost-primitive change. -/
theorem learning_objective_split {R c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : Continuous R) (hc : Continuous c) (hanti : Antitone c) (hpos : ∀ x, 0 < c x)
    (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h)
    (hs : HasCompactSupport h) (ε : ℝ) :
    learningObjective r ω₀ R c (fun t => q t + ε * h t) = learningObjective r ω₀ R c q +
      ((∫ t in Ioi 0, (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t))) -
        r * ∫ t in Ioi 0, (costPrimitive ω₀ c (experience ω₀ q t +
          ε * ∫ s in (0 : ℝ)..t, h s) - costPrimitive ω₀ c (experience ω₀ q t)) *
            Real.exp (-(r * t))) := by
  obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hs
  set Hb := ∫ x, |h x| with hHb
  have hHb0 : 0 ≤ Hb := integral_nonneg (fun x => abs_nonneg _)
  obtain ⟨hCint, hCeq⟩ := learning_cost_ibp (ω₀ := ω₀) hr hc hanti hpos hq hq0 hqQ hh hs ε
  have hqb : ∀ t, |q t| ≤ Q := fun t => by rw [abs_of_nonneg (hq0 t)]; exact hqQ t
  have hFq := learning_integrand_integrable (ω₀ := ω₀) (r := r) hr hR hc hanti hpos hq hqb
    (L := ω₀) (fun t ht => experience_ge ω₀ hq0 ht.le)
  have hFp := learning_integrand_integrable (ω₀ := ω₀) (r := r) (p := fun t => q t + ε * h t)
    (P := Q + |ε| * Bh) (L := ω₀ - |ε| * Hb) hr hR hc hanti hpos (by fun_prop)
    (fun t => by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      exact (abs_add_le _ _).trans (add_le_add (hqb t) h1))
    (fun t ht => by
      rw [experience_add ω₀ hq hh ε t]
      have h1 : |ε * ∫ s in (0 : ℝ)..t, h s| ≤ |ε| * Hb := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (primitive_abs_le hh hs ht.le)
          (abs_nonneg ε)
      have := abs_le.1 h1
      linarith [experience_ge ω₀ hq0 ht.le])
  unfold learningObjective
  rw [← hCeq]
  have hdiff := integral_sub hFp hFq
  have hsplit : ∫ t in Ioi 0, ((R (q t + ε * h t) - c (experience ω₀ (fun s => q s + ε * h s) t) *
      (q t + ε * h t)) * Real.exp (-(r * t)) - (R (q t) - c (experience ω₀ q t) * q t) *
        Real.exp (-(r * t))) = ∫ t in Ioi 0, ((R (q t + ε * h t) - R (q t)) *
          Real.exp (-(r * t)) - (c (experience ω₀ (fun s => q s + ε * h s) t) *
            (q t + ε * h t) - c (experience ω₀ q t) * q t) * Real.exp (-(r * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hRint : IntegrableOn (fun t => (R (q t + ε * h t) - R (q t)) * Real.exp (-(r * t)))
      (Ioi 0) := by
    have := (hFp.sub hFq).add hCint
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [integral_sub hRint hCint] at hsplit
  linarith

/-- The tail integrand `r c(ω(s)) e^{−rs}` is integrable on `(0, ∞)`. -/
theorem learning_tail_integrable {c q : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) :
    IntegrableOn (fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s))) (Ioi 0) := by
  have hωc := experience_continuous ω₀ hq
  refine expw_integrable hr (by fun_prop) (K := r * c ω₀) (fun t ht => ?_)
  rw [abs_mul, abs_of_pos hr, abs_of_pos (hpos _)]
  exact mul_le_mul_of_nonneg_left (hanti (experience_ge ω₀ hq0 ht.le)) hr.le

/-- `Ψ'(t) = −r c(ω(t)) e^{−rt}` for `t > 0`. -/
theorem learning_tail_hasDerivAt {c q : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (discountedTail r (fun s => c (experience ω₀ q s)))
      (-(r * c (experience ω₀ q x) * Real.exp (-(r * x)))) x := by
  set f : ℝ → ℝ := fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s)) with hf
  have hωc := experience_continuous ω₀ hq
  have hfc : Continuous f := by fun_prop
  have hfi := learning_tail_integrable (ω₀ := ω₀) hr hc hanti hpos hq hq0
  set a := x / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hax : a < x := by rw [ha]; linarith
  have hloc : ∀ y, a < y → discountedTail r (fun s => c (experience ω₀ q s)) y =
      discountedTail r (fun s => c (experience ω₀ q s)) a - ∫ s in a..y, f s := by
    intro y hy
    have := intervalIntegral.integral_Ioi_sub_Ioi (hfi.mono_set (Ioi_subset_Ioi ha0)) hy.le
    unfold discountedTail
    linarith
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a x)
    hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  refine (hFTC.const_sub (discountedTail r (fun s => c (experience ω₀ q s)) a)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with y hy
  exact hloc y hy

/-- The second integration by parts: `r ∫₀^∞ c(ω)H e^{−rt} = ∫₀^∞ h(t)Ψ(t) dt`, with
`H(t) = ∫₀ᵗ h`. -/
theorem learning_tail_ibp {c q h : ℝ → ℝ} {r ω₀ : ℝ} (hr : 0 < r) (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hh : Continuous h) (hs : HasCompactSupport h) :
    IntegrableOn (fun t => h t * discountedTail r (fun s => c (experience ω₀ q s)) t) (Ioi 0) ∧
    r * ∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) * Real.exp (-(r * t)) =
      ∫ t in Ioi 0, h t * discountedTail r (fun s => c (experience ω₀ q s)) t := by
  set Ψ := discountedTail r (fun s => c (experience ω₀ q s)) with hΨdef
  set f : ℝ → ℝ := fun s => r * c (experience ω₀ q s) * Real.exp (-(r * s)) with hf
  set Hb := ∫ x, |h x| with hHb
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hHdef
  have hHd : ∀ t, HasDerivAt H (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 (fun t => (hHd t).continuousAt)
  have hωc := experience_continuous ω₀ hq
  have hfi : IntegrableOn f (Ioi 0) := learning_tail_integrable hr hc hanti hpos hq hq0
  have hΨd : ∀ x, 0 < x → HasDerivAt Ψ (-(f x)) x := fun x hx =>
    learning_tail_hasDerivAt hr hc hanti hpos hq hq0 hx
  have hΨc : ContinuousOn Ψ (Ioi 0) := fun x hx => (hΨd x hx).continuousAt.continuousWithinAt
  set KΨ := ∫ s in Ioi 0, ‖f s‖ with hKΨ
  have hΨb : ∀ x, 0 < x → ‖Ψ x‖ ≤ KΨ := by
    intro x hx
    calc ‖Ψ x‖ ≤ ∫ s in Ioi x, ‖f s‖ := norm_integral_le_integral_norm _
      _ ≤ KΨ := setIntegral_mono_set hfi.norm (Eventually.of_forall (fun _ => norm_nonneg _))
          (Ioi_subset_Ioi hx.le).eventuallyLE
  have hhi : IntegrableOn h (Ioi 0) := (hh.integrable_of_hasCompactSupport hs).integrableOn
  have hhΨ : IntegrableOn (h * Ψ) (Ioi 0) :=
    hhi.mul_bdd (hΨc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hΨb))
  refine ⟨hhΨ, ?_⟩
  have huv' : IntegrableOn (H * fun t => -(f t)) (Ioi 0) := by
    have := expw_integrable hr (by fun_prop : Continuous (fun t =>
      -(H t * r * c (experience ω₀ q t)))) (K := Hb * r * c ω₀) (fun t ht => by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (hpos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (primitive_abs_le hh hs ht.le) hr.le)
          (hanti (experience_ge ω₀ hq0 ht.le)) (hpos _).le
          (mul_nonneg (integral_nonneg (fun x => abs_nonneg _)) hr.le))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hf]
    ring
  have hzero : Tendsto (H * Ψ) (𝓝[>] 0) (𝓝 0) := by
    have hH0 : Tendsto (fun t => KΨ * ‖H t‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((hHc.tendsto 0).norm.const_mul KΨ).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [hHdef] using this
    refine squeeze_zero_norm' ?_ hH0
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Pi.mul_apply, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΨb t ht) (norm_nonneg _)
  have hinf : Tendsto (H * Ψ) atTop (𝓝 0) := by
    have hΨ0 : Tendsto Ψ atTop (𝓝 0) := by
      have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id).const_sub
        (∫ s in Ioi 0, f s)
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := intervalIntegral.integral_Ioi_sub_Ioi hfi ht
      simp only [id, hΨdef, discountedTail]
      linarith
    have h2 : Tendsto (fun t => Hb * ‖Ψ t‖) atTop (𝓝 0) := by
      simpa using hΨ0.norm.const_mul Hb
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (H t)]
    exact mul_le_mul_of_nonneg_right (primitive_abs_le hh hs ht.le) (norm_nonneg _)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ => hHd t) hΨd huv' hhΨ hzero hinf
  have hleft : ∫ t in Ioi 0, H t * -(f t) =
      -(r * ∫ t in Ioi 0, c (experience ω₀ q t) * H t * Real.exp (-(r * t))) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hf]
    ring
  rw [hleft] at hibp
  linarith

/-- The future cost is `A(t) = e^{rt}Ψ(t)`. -/
theorem futureCost_eq_tail (r : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    futureCost r U t = Real.exp (r * t) * discountedTail r U t := by
  unfold futureCost discountedTail
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  rw [show -(r * (s - t)) = r * t + -(r * s) by ring, Real.exp_add]
  ring

/-- **Exercise 1.7 (i)**, the first variation (Tirole, p. 72; Answers, p. 89). For a continuous
output path `0 ≤ q ≤ Q`, a positive nonincreasing continuous unit cost `c` and a revenue `R`
with continuous derivative `R'`, and every continuous compactly supported variation `h`,
`ε ↦ J(q + εh)` is differentiable at `0` with derivative
`∫₀^∞ h(t)[e^{−rt}R'(q(t)) − Ψ(t)] dt`, `Ψ(t) = ∫_t^∞ r c(ω(s))e^{−rs} ds = e^{−rt}A(t)`:
raising output at `t` earns `R'` now and raises experience, hence lowers cost, at every later
date. -/
theorem learning_gateaux {R R' c q h : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R') (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q) (hh : Continuous h) (hs : HasCompactSupport h) :
    HasDerivAt (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t))
      (∫ t in Ioi 0, h t * (Real.exp (-(r * t)) * R' (q t) -
        discountedTail r (fun s => c (experience ω₀ q s)) t)) 0 := by
  have hRc : Continuous R := continuous_iff_continuousAt.2 (fun x => (hR x).continuousAt)
  have hA := learning_revenue_deriv (r := r) hR hR' hq hq0 hqQ hh hs
  have hB := learning_cost_deriv (ω₀ := ω₀) hr hc hanti hpos hq hq0 hh hs
  have hD := ((hA.sub (hB.const_mul r)).const_add (learningObjective r ω₀ R c q))
  have hJ : HasDerivAt (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t))
      ((∫ t in Ioi 0, R' (q t) * h t * Real.exp (-(r * t))) -
        r * ∫ t in Ioi 0, c (experience ω₀ q t) * (∫ s in (0 : ℝ)..t, h s) *
          Real.exp (-(r * t))) 0 :=
    hD.congr_of_eventuallyEq (Eventually.of_forall (fun ε =>
      learning_objective_split hr hRc hc hanti hpos hq hq0 hqQ hh hs ε))
  obtain ⟨hhΨ, htail⟩ := learning_tail_ibp (ω₀ := ω₀) hr hc hanti hpos hq hq0 hh hs
  rw [htail] at hJ
  have hRint : IntegrableOn (fun t => R' (q t) * h t * Real.exp (-(r * t))) (Ioi 0) := by
    have hsupp : HasCompactSupport (fun t => R' (q t) * h t * Real.exp (-(r * t))) := by
      refine hs.mono ?_
      intro t ht
      rw [Function.mem_support] at ht ⊢
      intro h0
      apply ht
      simp [h0]
    exact ((by fun_prop : Continuous (fun t => R' (q t) * h t * Real.exp (-(r * t)))
      ).integrable_of_hasCompactSupport hsupp).integrableOn
  rw [← integral_sub hRint hhΨ] at hJ
  refine hJ.congr_deriv (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_))
  ring

open scoped ContDiff in
/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89), the marginal condition derived from
optimality. Let output `0 ≤ q ≤ Q` be continuous, the unit cost `c` positive, nonincreasing and
continuous, and `R` differentiable with continuous `R'`. If no small variation `q + εh`, with
`h` smooth and compactly supported in `(0, ∞)`, raises the objective, then at each instant
`t > 0` marginal revenue equals the average discounted future unit cost:
`R'(q(t)) = A(t) = ∫_t^∞ c(ω(s)) r e^{−r(s−t)} ds`. -/
theorem exercise_1_7_i_necessity {R R' c q : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R') (hc : Continuous c)
    (hanti : Antitone c) (hpos : ∀ x, 0 < c x) (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t)
    (hqQ : ∀ t, q t ≤ Q)
    (hopt : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∀ᶠ ε in 𝓝 0, learningObjective r ω₀ R c (fun t => q t + ε * h t) ≤
        learningObjective r ω₀ R c q) :
    ∀ t, 0 < t → R' (q t) = futureCost r (fun s => c (experience ω₀ q s)) t := by
  set Ψ := discountedTail r (fun s => c (experience ω₀ q s)) with hΨdef
  set g : ℝ → ℝ := fun t => Real.exp (-(r * t)) * R' (q t) - Ψ t with hg
  have hΨc : ContinuousOn Ψ (Ioi 0) := fun x hx =>
    (learning_tail_hasDerivAt hr hc hanti hpos hq hq0 hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ioi 0) :=
    ((by fun_prop : Continuous (fun t => Real.exp (-(r * t)) * R' (q t))).continuousOn).sub hΨc
  have hint : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∫ x, h x • g x = 0 := by
    intro h hh hs hsupp
    have hd := learning_gateaux (ω₀ := ω₀) hr hR hR' hc hanti hpos hq hq0 hqQ hh.continuous hs
    have hmax : IsLocalMax (fun ε => learningObjective r ω₀ R c (fun t => q t + ε * h t)) 0 := by
      filter_upwards [hopt h hh hs hsupp] with ε hε
      simpa only [zero_mul, add_zero] using hε
    have h0 := hmax.hasDerivAt_eq_zero hd
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hsupp h')), zero_smul])]
    simpa only [smul_eq_mul] using h0
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hgc.locallyIntegrableOn measurableSet_Ioi) hint
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ) :=
    hgc.isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hnull : volume (Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro x hx
    change ¬(x ∈ Ioi 0 → g x = 0)
    exact fun h' => hx.2 (h' hx.1)
  have hempty := (hopen.measure_eq_zero_iff volume).1 hnull
  intro t ht
  have hgt : g t = 0 := by
    by_contra hne
    have : t ∈ Ioi (0 : ℝ) ∩ g ⁻¹' {0}ᶜ := ⟨ht, hne⟩
    rw [hempty] at this
    exact this
  rw [futureCost_eq_tail, ← hΨdef]
  have he : Real.exp (r * t) * Real.exp (-(r * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have : Real.exp (-(r * t)) * R' (q t) = Ψ t := by
    simp only [hg] at hgt; linarith
  rw [← this, ← mul_assoc, he, one_mul]

open scoped ContDiff in
/-- **Exercise 1.7 (i)** (Tirole, p. 72; Answers, p. 89) under the book's hypotheses: `c > 0`
and `c' < 0`. An output path `0 ≤ q ≤ Q` that no small smooth compactly supported variation
improves satisfies, at each `t > 0`, both `MR(q(t)) = A(t)` and the Answers' printed form
`MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω(s))q(s)e^{−r(s−t)} ds`: marginal revenue equals current
cost minus future cost savings. -/
theorem exercise_1_7_i_derivation {R R' c c' q : ℝ → ℝ} {r ω₀ Q : ℝ} (hr : 0 < r)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hR' : Continuous R')
    (hc : ∀ x, HasDerivAt c (c' x) x) (hc' : ∀ x, c' x < 0) (hpos : ∀ x, 0 < c x)
    (hq : Continuous q) (hq0 : ∀ t, 0 ≤ q t) (hqQ : ∀ t, q t ≤ Q)
    (hopt : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
      ∀ᶠ ε in 𝓝 0, learningObjective r ω₀ R c (fun t => q t + ε * h t) ≤
        learningObjective r ω₀ R c q) (t : ℝ) (ht : 0 < t) :
    R' (q t) = futureCost r (fun s => c (experience ω₀ q s)) t ∧
      R' (q t) = c (experience ω₀ q t) + ∫ s in Ioi t, c' (experience ω₀ q s) * q s *
        Real.exp (-(r * (s - t))) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 (fun x => (hc x).continuousAt)
  have hanti : Antitone c := antitone_of_hasDerivAt_nonpos hc (fun x => (hc' x).le)
  have h1 := exercise_1_7_i_necessity hr hR hR' hcc hanti hpos hq hq0 hqQ hopt t ht
  exact ⟨h1, (exercise_1_7_i hr t (experience_hasDerivAt ω₀ hq) hc hq0 hc' hpos).2 h1⟩

open scoped ContDiff in
/-- An instance of all the hypotheses of `exercise_1_7_i_necessity`, optimality included:
`r = 1`, `ω₀ = 0`, constant unit cost `c = 1`, revenue `R(x) = 2x − x²/2` (`R'(x) = 2 − x`) and
output `q = 1 = Q`. Since `R(x) − x ≤ 1/2 = R(1) − 1` pointwise, no path improves on `q`; and
the conclusion holds: `R'(1) = 1 = A(t)`. -/
theorem exercise_1_7_i_necessity_instance :
    (∀ x : ℝ, HasDerivAt (fun x => 2 * x - x ^ 2 / 2) (2 - x) x) ∧
      Continuous (fun x : ℝ => 2 - x) ∧ Continuous (fun _ : ℝ => (1 : ℝ)) ∧
      Antitone (fun _ : ℝ => (1 : ℝ)) ∧ (∀ x : ℝ, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      Continuous (fun _ : ℝ => (1 : ℝ)) ∧ (∀ t : ℝ, 0 ≤ (fun _ : ℝ => (1 : ℝ)) t) ∧
      (∀ t : ℝ, (fun _ : ℝ => (1 : ℝ)) t ≤ 1) ∧
      (∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Ioi 0 →
        ∀ᶠ ε in 𝓝 0, learningObjective 1 0 (fun x => 2 * x - x ^ 2 / 2) (fun _ => 1)
          (fun t => (fun _ : ℝ => (1 : ℝ)) t + ε * h t) ≤
          learningObjective 1 0 (fun x => 2 * x - x ^ 2 / 2) (fun _ => 1) (fun _ => 1)) := by
  refine ⟨fun x => ?_, by fun_prop, continuous_const, fun _ _ _ => le_rfl, fun _ => one_pos,
    continuous_const, fun _ => zero_le_one, fun _ => le_rfl, fun h hh hs _ =>
      Eventually.of_forall (fun ε => ?_)⟩
  · have := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).div_const 2)
    refine this.congr_deriv ?_
    ring
  · obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hs
    have hp : Continuous (fun t => 1 + ε * h t) := by
      have := hh.continuous; fun_prop
    have hP : ∀ t, |1 + ε * h t| ≤ 1 + |ε| * Bh := fun t => by
      have h1 : |ε * h t| ≤ |ε| * Bh := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hBh t)
          (abs_nonneg ε)
      exact (abs_add_le _ _).trans (add_le_add (by norm_num) h1)
    have hhc := hh.continuous
    have hi1 := learning_integrand_integrable (ω₀ := 0) (r := 1)
      (L := -(|ε| * ∫ x, |h x|)) one_pos
      (by fun_prop : Continuous (fun x : ℝ => 2 * x - x ^ 2 / 2)) continuous_const
      (fun _ _ _ => le_rfl) (fun _ => one_pos) hp hP (fun t ht => by
        rw [experience_add 0 continuous_const hhc ε t]
        have h1 : |ε * ∫ s in (0 : ℝ)..t, h s| ≤ |ε| * ∫ x, |h x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (primitive_abs_le hhc hs ht.le)
            (abs_nonneg ε)
        have := abs_le.1 h1
        linarith [experience_ge 0 (q := fun _ => (1 : ℝ)) (fun _ => zero_le_one) ht.le])
    have hi2 : IntegrableOn (fun t => ((fun x : ℝ => 2 * x - x ^ 2 / 2) ((fun _ : ℝ => (1 : ℝ)) t) -
        (fun _ : ℝ => (1 : ℝ)) (experience 0 (fun _ => 1) t) * (fun _ : ℝ => (1 : ℝ)) t) *
          Real.exp (-(1 * t))) (Ioi 0) :=
      learning_integrand_integrable (ω₀ := 0) (r := 1) (L := 0) (P := 1) one_pos
        (by fun_prop : Continuous (fun x : ℝ => 2 * x - x ^ 2 / 2)) continuous_const
        (fun _ _ _ => le_rfl) (fun _ => one_pos) continuous_const (fun _ => by norm_num)
        (fun _ ht => experience_ge 0 (q := fun _ => (1 : ℝ)) (fun _ => zero_le_one) ht.le)
    unfold learningObjective
    refine setIntegral_mono_on hi1 hi2 measurableSet_Ioi (fun t _ => ?_)
    have he := (Real.exp_pos (-(1 * t))).le
    have : 2 * (1 + ε * h t) - (1 + ε * h t) ^ 2 / 2 - 1 * (1 + ε * h t) ≤
        2 * 1 - 1 ^ 2 / 2 - 1 * 1 := by nlinarith [sq_nonneg (ε * h t)]
    exact mul_le_mul_of_nonneg_right this he

end TIO.Monopoly
