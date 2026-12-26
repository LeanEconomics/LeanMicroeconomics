/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.SpenceMirrlees
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Spence-Mirrlees condition with a continuum of types

Laffont and Martimort, Appendix 3.2 (pp. 142-143). Types lie in `[a, b]` and `(q, t)` is a direct
mechanism that is continuous on `[a, b]` and differentiable in the interior.

* `equation_3_132`: the local first-order condition; `equation_3_133`: the local second-order
  condition, derived from global incentive compatibility; `equation_3_134`: its form in terms of
  `∂(U_q/U_t)/∂θ`, and its equivalence to `q̇ ≥ 0` under the Spence-Mirrlees condition (3.135).
* `equation_3_138`: the integral identities (3.137) and (3.138).
* `claim_3_continuum_local_global`: under the global Spence-Mirrlees condition, global incentive
  compatibility (3.136) holds iff the first-order condition holds and `q̇ ≥ 0`.
* `claim_3_linear_spence_mirrlees`: the remark on `θ u(q) + t`.

Corrections. In the unnumbered formula between (3.133) and (3.134) the sign of the second term
should be minus. The condition cited as (3.136) at the end of the argument on p. 143 is (3.135).
-/

namespace Incentives.ParticipationConstraints

open scoped Topology

/-- **(3.133)** (Laffont-Martimort, p. 142). Let `V τ θ` be the utility of type `θ` from the report
`τ`, `W = ∂V/∂τ` and `Z = ∂W/∂θ`. If near `θ₀` truth-telling is optimal for `θ₀` and the first-order
condition `W θ θ = 0` holds, and `Z` is continuous at `(θ₀, θ₀)`, then `Z θ₀ θ₀ ≥ 0`. For
`V τ θ = U(q(τ), t(τ), θ)` this is `U_qθ q̇ + U_tθ ṫ ≥ 0`. -/
theorem equation_3_133 {V W Z : ℝ → ℝ → ℝ} {θ₀ : ℝ}
    (hmax : ∀ᶠ τ in 𝓝 θ₀, V τ θ₀ ≤ V θ₀ θ₀) (hfoc : ∀ᶠ τ in 𝓝 θ₀, W τ τ = 0)
    (hV : ∀ᶠ τ in 𝓝 θ₀, HasDerivAt (fun s => V s θ₀) (W τ θ₀) τ)
    (hW : ∀ᶠ p in 𝓝 (θ₀, θ₀), HasDerivAt (fun θ => W p.1 θ) (Z p.1 p.2) p.2)
    (hZ : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (θ₀, θ₀)) : 0 ≤ Z θ₀ θ₀ := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hW.and (hZ.eventually (gt_mem_nhds hneg)))
  obtain ⟨s, hs, hball2⟩ := Metric.eventually_nhds_iff.1 (hmax.and (hfoc.and hV))
  have hsub : ∀ x y, |x - θ₀| < r → |y - θ₀| < r → HasDerivAt (fun θ => W x θ) (Z x y) y ∧
      Z x y < 0 := fun x y hx hy => by
    refine hball (y := (x, y)) ?_
    rw [Prod.dist_eq]
    exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
  have hd : 0 < min r s / 2 := half_pos (lt_min hr hs)
  have b1 : min r s / 2 < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have b2 : min r s / 2 < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  set d := min r s / 2
  -- `W τ θ₀ > 0` for `τ` slightly above `θ₀`
  have hpos : ∀ τ, θ₀ < τ → τ ≤ θ₀ + d → 0 < W τ θ₀ := by
    intro τ h1 h2
    have hτ : |τ - θ₀| < r := by rw [abs_of_pos (sub_pos.2 h1)]; linarith
    have hin : ∀ y ∈ Set.Icc θ₀ τ, |y - θ₀| < r := fun y hy => by
      rw [abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
    have ha : StrictAntiOn (fun θ => W τ θ) (Set.Icc θ₀ τ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy =>
        (hsub τ y hτ (hin y hy)).1.continuousAt.continuousWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hsub τ y hτ (hin y hy')).1.deriv]
      exact (hsub τ y hτ (hin y hy')).2
    have h3 := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
    have h4 := (hball2 (y := τ) (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith)).2.1
    simp only at h3
    rwa [h4] at h3
  have hin : ∀ y ∈ Set.Icc θ₀ (θ₀ + d), dist y θ₀ < s := fun y hy => by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
  have hm : StrictMonoOn (fun τ => V τ θ₀) (Set.Icc θ₀ (θ₀ + d)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy =>
      (hball2 (hin y hy)).2.2.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [(hball2 (hin y (interior_subset hy))).2.2.deriv]
    rw [interior_Icc] at hy
    exact hpos y hy.1 hy.2.le
  have h5 := hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θ₀ < θ₀ + d by linarith)
  exact absurd (hball2 (hin (θ₀ + d) ⟨by linarith, le_rfl⟩)).1 (not_le.2 h5)

/-- **(3.134)** (Laffont-Martimort, p. 142). At a point where the first-order condition (3.132)
holds, the left-hand side of (3.133) equals `q̇ U_t ∂(U_q/U_t)/∂θ`; under the Spence-Mirrlees
condition (3.135) at that point, (3.133) is equivalent to `q̇ ≥ 0`. -/
theorem equation_3_134 {uq ut : ℝ → ℝ → ℝ → ℝ} {q t θ uqθ utθ dq dt : ℝ} (hpos : 0 < ut q t θ)
    (h1 : HasDerivAt (fun x => uq q t x) uqθ θ) (h2 : HasDerivAt (fun x => ut q t x) utθ θ)
    (hfoc : uq q t θ * dq + ut q t θ * dt = 0) :
    ∃ D, HasDerivAt (mrs uq ut q t) D θ ∧
      uqθ * dq + utθ * dt = dq * (uqθ - utθ * (uq q t θ / ut q t θ)) ∧
      uqθ * dq + utθ * dt = dq * (ut q t θ * D) ∧
      (0 < D → (0 ≤ uqθ * dq + utθ * dt ↔ 0 ≤ dq)) := by
  have hd := h1.div h2 hpos.ne'
  have e0 : dt = -(uq q t θ / ut q t θ) * dq := by
    field_simp; linarith
  have e1 : uqθ * dq + utθ * dt = dq * (ut q t θ *
      ((uqθ * ut q t θ - uq q t θ * utθ) / ut q t θ ^ 2)) := by
    rw [e0]; field_simp; ring
  refine ⟨_, hd, by rw [e0]; ring, e1, fun hD => ?_⟩
  rw [e1]
  exact mul_nonneg_iff_of_pos_right (mul_pos hpos hD)

namespace AgentUtility

variable {u uq ut : ℝ → ℝ → ℝ → ℝ} {a b : ℝ} {q t q' t' : ℝ → ℝ}

/-- **(3.132)** (Laffont-Martimort, p. 142): the first-order condition of an interior type. -/
theorem equation_3_132 (h : AgentUtility (Set.Icc a b) u uq ut) {θ : ℝ} (hθ : θ ∈ Set.Ioo a b)
    (hq : HasDerivAt q (q' θ) θ) (ht : HasDerivAt t (t' θ) θ)
    (hic : ∀ τ ∈ Set.Icc a b, u (q τ) (t τ) θ ≤ u (q θ) (t θ) θ) :
    uq (q θ) (t θ) θ * q' θ + ut (q θ) (t θ) θ * t' θ = 0 := by
  have hl : IsLocalMax (fun s => u (q s) (t s) θ) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with τ hτ using hic τ ⟨hτ.1.le, hτ.2.le⟩
  have hd := h.path_deriv ⟨hθ.1.le, hθ.2.le⟩ (A := Set.univ) hq.hasDerivWithinAt ht.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at hd
  exact hl.hasDerivAt_eq_zero hd

/-- The derivative of the utility of type `θ` in the report `τ`, when the first-order condition
holds at `τ`: the integrand of (3.138). -/
theorem report_deriv (h : AgentUtility (Set.Icc a b) u uq ut) {θ τ : ℝ} (hθ : θ ∈ Set.Icc a b)
    (hτ : τ ∈ Set.Icc a b) (hq : HasDerivAt q (q' τ) τ) (ht : HasDerivAt t (t' τ) τ)
    (hfoc : uq (q τ) (t τ) τ * q' τ + ut (q τ) (t τ) τ * t' τ = 0) :
    HasDerivAt (fun s => u (q s) (t s) θ) (q' τ * ut (q τ) (t τ) θ *
      (mrs uq ut (q τ) (t τ) θ - mrs uq ut (q τ) (t τ) τ)) τ := by
  have hd := h.path_deriv hθ (A := Set.univ) hq.hasDerivWithinAt ht.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at hd
  refine hd.congr_deriv ?_
  have p1 := h.ut_pos θ hθ (q τ) (t τ)
  have p2 := h.ut_pos τ hτ (q τ) (t τ)
  have e : t' τ = -(uq (q τ) (t τ) τ / ut (q τ) (t τ) τ) * q' τ := by field_simp; linarith
  rw [e]
  unfold mrs
  field_simp
  ring

/-- **(3.137) and (3.138)** (Laffont-Martimort, p. 142). The gain of type `θ` from the truth over
the report `σ` is the integral of the marginal utility of the report. Here `(q, t)` is continuously
differentiable and `U_q(·, ·, θ)`, `U_t(·, ·, θ)` are continuous. -/
theorem equation_3_138 (h : AgentUtility (Set.Icc a b) u uq ut) {θ σ : ℝ} (hθ : θ ∈ Set.Icc a b)
    (hσ : σ ∈ Set.Icc a b) (hq : ∀ τ ∈ Set.Icc a b, HasDerivAt q (q' τ) τ)
    (ht : ∀ τ ∈ Set.Icc a b, HasDerivAt t (t' τ) τ) (hq' : ContinuousOn q' (Set.Icc a b))
    (ht' : ContinuousOn t' (Set.Icc a b)) (cq : Continuous fun p : ℝ × ℝ => uq p.1 p.2 θ)
    (ct : Continuous fun p : ℝ × ℝ => ut p.1 p.2 θ)
    (hfoc : ∀ τ ∈ Set.Icc a b, uq (q τ) (t τ) τ * q' τ + ut (q τ) (t τ) τ * t' τ = 0) :
    u (q θ) (t θ) θ - u (q σ) (t σ) θ =
        ∫ τ in σ..θ, (uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ) ∧
      u (q θ) (t θ) θ - u (q σ) (t σ) θ = ∫ τ in σ..θ, q' τ * ut (q τ) (t τ) θ *
        (mrs uq ut (q τ) (t τ) θ - mrs uq ut (q τ) (t τ) τ) := by
  have hsub : Set.uIcc σ θ ⊆ Set.Icc a b := Set.uIcc_subset_Icc hσ hθ
  have hqc : ContinuousOn q (Set.uIcc σ θ) := fun τ hτ =>
    (hq τ (hsub hτ)).continuousAt.continuousWithinAt
  have htc : ContinuousOn t (Set.uIcc σ θ) := fun τ hτ =>
    (ht τ (hsub hτ)).continuousAt.continuousWithinAt
  have hint : ContinuousOn (fun τ => uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ)
      (Set.uIcc σ θ) :=
    ((cq.comp_continuousOn (hqc.prodMk htc)).mul (hq'.mono hsub)).add
      ((ct.comp_continuousOn (hqc.prodMk htc)).mul (ht'.mono hsub))
  have hd : ∀ τ ∈ Set.uIcc σ θ, HasDerivAt (fun s => u (q s) (t s) θ)
      (uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ) τ := fun τ hτ => by
    have := h.path_deriv hθ (A := Set.univ) (hq τ (hsub hτ)).hasDerivWithinAt
      (ht τ (hsub hτ)).hasDerivWithinAt
    rwa [hasDerivWithinAt_univ] at this
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.intervalIntegrable
  refine ⟨h1.symm, h1.symm.trans (intervalIntegral.integral_congr fun τ hτ => ?_)⟩
  exact (hd τ hτ).unique (h.report_deriv hθ (hsub hτ) (hq τ (hsub hτ)) (ht τ (hsub hτ))
    (hfoc τ (hsub hτ)))

/-- **Global incentive compatibility, (3.136) and (3.139)** (Laffont-Martimort, pp. 142-143). Under
the Spence-Mirrlees condition at every `(q, t, θ)`, a mechanism that is continuous on `[a, b]` and
differentiable in the interior is incentive compatible iff the first-order condition (3.132) holds
and `q̇ ≥ 0`. -/
theorem claim_3_continuum_local_global (h : AgentUtility (Set.Icc a b) u uq ut)
    (hsm : ∀ q t, StrictMonoOn (mrs uq ut q t) (Set.Icc a b)) (hqc : ContinuousOn q (Set.Icc a b))
    (htc : ContinuousOn t (Set.Icc a b)) (hq : ∀ τ ∈ Set.Ioo a b, HasDerivAt q (q' τ) τ)
    (ht : ∀ τ ∈ Set.Ioo a b, HasDerivAt t (t' τ) τ) :
    (∀ θ ∈ Set.Icc a b, ∀ τ ∈ Set.Icc a b, u (q τ) (t τ) θ ≤ u (q θ) (t θ) θ) ↔
      ∀ θ ∈ Set.Ioo a b, uq (q θ) (t θ) θ * q' θ + ut (q θ) (t θ) θ * t' θ = 0 ∧ 0 ≤ q' θ := by
  constructor
  · intro hic θ hθ
    refine ⟨h.equation_3_132 hθ (hq θ hθ) (ht θ hθ) (hic θ ⟨hθ.1.le, hθ.2.le⟩), ?_⟩
    have hm : MonotoneOn q (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases hxy.lt_or_eq with hlt | rfl
      · by_contra hcon
        rw [not_le] at hcon
        exact absurd (h.claim_3_single_crossing hsm hx hy hlt hcon (hic x hx y hy))
          (not_lt.2 (hic y hy x hx))
      · exact le_rfl
    have hw := (hasDerivAt_iff_tendsto_slope.1 (hq θ hθ)).mono_left
      (nhdsWithin_mono (s := Set.Ioi θ) _ fun y hy => ne_of_gt hy)
    refine ge_of_tendsto hw ?_
    filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le))
      (sub_nonneg.2 hy.1.le)
  · intro hloc θ hθ τ hτ
    have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s => u (q s) (t s) θ) (q' s * ut (q s) (t s) θ *
        (mrs uq ut (q s) (t s) θ - mrs uq ut (q s) (t s) s)) s := fun s hs =>
      h.report_deriv hθ ⟨hs.1.le, hs.2.le⟩ (hq s hs) (ht s hs) (hloc s hs).1
    have hcont : ContinuousOn (fun s => u (q s) (t s) θ) (Set.Icc a b) := by
      have : Continuous fun p : ℝ × ℝ => u p.1 p.2 θ := continuous_iff_continuousAt.2 fun p =>
        (h.diff θ hθ p.1 p.2).hasFDerivAt.continuousAt
      exact this.comp_continuousOn (hqc.prodMk htc)
    rcases le_total τ θ with hle | hle
    · have hsub : Set.Icc τ θ ⊆ Set.Icc a b := Set.Icc_subset_Icc hτ.1 hθ.2
      have hin : ∀ s ∈ interior (Set.Icc τ θ), s ∈ Set.Ioo a b ∧ s < θ := fun s hs => by
        rw [interior_Icc] at hs
        exact ⟨⟨hτ.1.trans_lt hs.1, hs.2.trans_le hθ.2⟩, hs.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ θ) (hcont.mono hsub) (fun s hs =>
        (hd s (hin s hs).1).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      obtain ⟨h1, h2⟩ := hin s hs
      rw [(hd s h1).deriv]
      exact mul_nonneg (mul_nonneg (hloc s h1).2 (h.ut_pos θ hθ _ _).le)
        (sub_nonneg.2 (hsm _ _ ⟨h1.1.le, h1.2.le⟩ hθ h2).le)
    · have hsub : Set.Icc θ τ ⊆ Set.Icc a b := Set.Icc_subset_Icc hθ.1 hτ.2
      have hin : ∀ s ∈ interior (Set.Icc θ τ), s ∈ Set.Ioo a b ∧ θ < s := fun s hs => by
        rw [interior_Icc] at hs
        exact ⟨⟨hθ.1.trans_lt hs.1, hs.2.trans_le hτ.2⟩, hs.1⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc θ τ) (hcont.mono hsub) (fun s hs =>
        (hd s (hin s hs).1).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      obtain ⟨h1, h2⟩ := hin s hs
      rw [(hd s h1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hloc s h1).2 (h.ut_pos θ hθ _ _).le)
        (sub_nonpos.2 (hsm _ _ hθ ⟨h1.1.le, h1.2.le⟩ h2).le)

end AgentUtility

/-- **The remark on utilities linear in `θ`** (Laffont-Martimort, p. 143). For `θ v(q) + t` the
derivative `∂(U_q/U_t)/∂θ` at `(q(τ), t(τ), θ)` is `v'(q(τ))` for every `θ`; so the condition at the
true types, `τ = θ`, is the same as the condition at all pairs `(τ, θ)`. -/
theorem claim_3_linear_spence_mirrlees (v' q t : ℝ → ℝ) (Θ : Set ℝ) :
    (∀ x y θ, HasDerivAt (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y) (v' x) θ) ∧
      ((∀ θ ∈ Θ, 0 < deriv (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) (q θ) (t θ)) θ) ↔
        ∀ τ ∈ Θ, ∀ θ ∈ Θ,
          0 < deriv (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) (q τ) (t τ)) θ) := by
  have hd : ∀ x y θ, HasDerivAt (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y) (v' x) θ := by
    intro x y θ
    have e : mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y = fun θ => θ * v' x := by
      funext θ; simp [mrs]
    rw [e]
    simpa using (hasDerivAt_id' θ).mul_const (v' x)
  refine ⟨hd, ?_, fun h θ hθ => h θ hθ θ hθ⟩
  intro h τ hτ θ _
  have := h τ hτ
  rw [(hd _ _ _).deriv] at this ⊢
  exact this

/-- Concrete instance: the utility `θ q + t` on the types `[0, 1]` satisfies all the assumptions,
and the mechanism `q(θ) = θ`, `t(θ) = -θ²/2` is incentive compatible. -/
theorem claim_3_continuum_instance :
    AgentUtility (Set.Icc 0 1) (fun q t θ => θ * q + t) (fun _ _ θ => θ) (fun _ _ _ => 1) ∧
      (∀ q t, StrictMonoOn (mrs (fun _ _ θ => θ) (fun _ _ _ => 1) q t) (Set.Icc 0 1)) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        θ * τ + -(τ ^ 2 / 2) ≤ θ * θ + -(θ ^ 2 / 2) := by
  have h : AgentUtility (Set.Icc 0 1) (fun q t θ => θ * q + t) (fun _ _ θ => θ)
      (fun _ _ _ => 1) := by
    refine ⟨fun θ _ q t => ?_, fun _ _ _ _ => one_pos, fun θ _ q t q' =>
      ⟨θ * q + t - θ * q', by ring⟩⟩
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => θ * p.1 + p.2)
        (θ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (q, t) :=
      (hasStrictFDerivAt_fst.const_mul θ).add hasStrictFDerivAt_snd
    rw [one_smul]
    exact h1
  have hs : ∀ q t, StrictMonoOn (mrs (fun _ _ θ => θ) (fun _ _ _ => 1) q t) (Set.Icc 0 1) :=
    fun q t x _ y _ hxy => by simpa [mrs] using hxy
  refine ⟨h, hs, ?_⟩
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => -(τ ^ 2 / 2)) (-τ) τ := fun τ => by
    have := ((hasDerivAt_pow 2 τ).div_const 2).neg
    exact this.congr_deriv (by push_cast; ring)
  exact (h.claim_3_continuum_local_global hs (q := fun τ => τ) (t := fun τ => -(τ ^ 2 / 2))
    (q' := fun _ => 1) (t' := fun τ => -τ) (by fun_prop) (by fun_prop)
    (fun τ _ => hasDerivAt_id' τ) fun τ _ => hd τ).2 fun θ _ => ⟨by ring, zero_le_one⟩

end Incentives.ParticipationConstraints
