/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.FirstOrderApproach
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The principal's first-order condition for effort

Laffont and Martimort, p. 195, equation (5.29). At a solution of the relaxed problem with a
positive effort, the derivative of the principal's expected profit in effort and the derivative of
the incentive constraint (5.20) satisfy

`∫ (S - t) f_e + λ (∫ u(t) f_ee - ψ'') = 0`,

where `λ` is the multiplier of the incentive constraint (5.20). The text prints the multiplier `μ`
of the participation constraint in its place. `EffortModel.equation_5_29` derives the condition by
varying effort and the contract together, and `EffortModel.equation_5_29_printed_iff` shows when the
printed equation holds.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- Two linear functionals with no nontrivial relation take all pairs of values. -/
theorem exists_dual_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] ℝ)
    (h : ∀ a b : ℝ, (∀ z, a * A z + b * B z = 0) → a = 0 ∧ b = 0) (x y : ℝ) :
    ∃ z, A z = x ∧ B z = y := by
  have hr : LinearMap.range (A.prod B) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfe : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := fun p => by
      have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    obtain ⟨h1, h2⟩ := h (f (1, 0)) (f (0, 1)) fun z => by
      have h3 : f ((A.prod B) z) = 0 := hle ⟨z, rfl⟩
      rw [hfe] at h3; exact h3
    exact hf (LinearMap.ext fun p => by rw [hfe, h1, h2]; simp)
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 hr (x, y)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- Differentiation under the integral at one point, from a Lipschitz bound at that point. -/
theorem hasDerivAt_integral_of_lip_at {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {F : ℝ → Ω → ℝ} {F' : Ω → ℝ} {x0 : ℝ} {bound : Ω → ℝ} {s : Set ℝ} (hs : s ∈ nhds x0)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (F x) m) (hi : Integrable (F x0) m)
    (hm' : AEStronglyMeasurable F' m)
    (hl : ∀ᵐ q ∂m, ∀ x ∈ s, ‖F x q - F x0 q‖ ≤ bound q * ‖x - x0‖) (hb : Integrable bound m)
    (hd : ∀ᵐ q ∂m, HasDerivAt (fun x => F x q) (F' q) x0) :
    HasDerivAt (fun x => ∫ q, F x q ∂m) (∫ q, F' q ∂m) x0 := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hd' : ∀ᵐ q ∂m, HasFDerivAt (fun x => F x q) (L (F' q)) x0 :=
    hd.mono fun x hx => hx.hasFDerivAt
  have hm2 : AEStronglyMeasurable (L ∘ F') m := L.continuous.comp_aestronglyMeasurable hm'
  obtain ⟨h1, key⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hs hm hi hm2 hl hb hd'
  have h2 : Integrable F' m := by
    rw [← integrable_norm_iff hm2] at h1
    refine (integrable_norm_iff hm').1 ?_
    simpa [L, (· ∘ ·)] using! h1
  simp only [Function.comp] at key
  rw [L.integral_comp_comm h2] at key
  exact key.hasDerivAt.congr_deriv (by simp [L])

namespace EffortModel

variable {M : EffortModel} {U : Utility} {U0 : ℝ}

/-- The second derivative in effort of an expectation, for densities that are twice differentiable
in effort with bounded second derivative. -/
theorem dev_hasDerivAt {fee : ℝ → ℝ → ℝ} {C2 : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, HasDerivAt (fun x => M.fe x q) (fee x q) x)
    (hb : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |fee x q| ≤ C2) {e : ℝ}
    (he : e ∈ Set.Ioo 0 M.top) (hm : Measurable (fee e)) {w : ℝ → ℝ} (hw : Integrable w M.m) :
    HasDerivAt (M.dev w) (∫ q, w q * fee e q ∂M.m) e := by
  have hs : Set.Ioo 0 M.top ∈ nhds e := Ioo_mem_nhds he.1 he.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.m) (x₀ := e)
    (F := fun e q => w q * M.fe e q) (F' := fun e q => w q * fee e q)
    (bound := fun q => |w q| * C2) hs
    (by filter_upwards [hs] with y hy using (int_fe hw (Set.Ioo_subset_Icc_self hy)).1)
    (int_fe hw (Set.Ioo_subset_Icc_self he)) (int_mul hw hm (hb e he)).1
    (ae_of fun q hq y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y hy q hq) (abs_nonneg _))
    (hw.abs.mul_const C2)
    (ae_of fun q hq y hy => (hd y hy q hq).const_mul (w q))).2

/-- Two variations of the profile that move the participation and the incentive constraint
separately. -/
theorem exists_two_variations {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (hv : M.IsLevelRelaxedBest U U0 S v e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) :
    ∃ z1 ∈ Densities.variations U v, ∃ z2 ∈ Densities.variations U v,
      M.ev z1 e = 1 ∧ M.dev z1 e = 0 ∧ M.ev z2 e = 0 ∧ M.dev z2 e = 1 := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨c, D, -, em, -, -, -, -⟩ := relaxed_two_effort hS hv he0
  have hf1 : Integrable (M.f e) M.m := by simpa using int_f (const_int (M := M) 1) heI
  have hf2 : Integrable (M.fe e) M.m := by simpa using int_fe (const_int (M := M) 1) heI
  have bz : ∀ {f : ℝ → ℝ}, Integrable f D.m → ∀ z ∈ Densities.variations U v,
      Integrable (fun q => z q * f q) D.m := by
    rintro f hf z ⟨hz, n, C, hC, -⟩; exact Densities.bounded_mul_int hz hC hf
  rw [← em] at hf1 hf2
  obtain ⟨A, hA⟩ := Densities.variations_linear (D := D) (U := U) (v := v) (bz hf1)
  obtain ⟨B, hB⟩ := Densities.variations_linear (D := D) (U := U) (v := v) (bz hf2)
  have hrel : ∀ a b : ℝ, (∀ z, a * A z + b * B z = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 := Densities.ae_of_variations (D := D) (U := U) (v := v) hv.1.1.1
      (by rw [em]; exact hint) (G := fun q => a * M.f e q + b * M.fe e q)
      (((M.f_meas e).const_mul a).add ((M.fe_meas e).const_mul b))
      (fun z hz => bz ((hf1.const_mul a).add (hf2.const_mul b)) z hz)
      (fun z hz => by
        have h2 := hab ⟨z, hz⟩
        rw [hA, hB, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((bz hf1 z hz).const_mul a) ((bz hf2 z hz).const_mul b)] at h2
        rw [← h2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring))
    rw [em] at h1 hf1 hf2
    have h3 : a * 1 + b * 0 = 0 := by
      have h4 := integral_congr_ae h1
      rw [integral_add (hf1.const_mul a) (hf2.const_mul b), integral_const_mul,
        integral_const_mul, fe_mass hI, integral_zero] at h4
      have h5 : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e heI
      rwa [h5] at h4
    have ha : a = 0 := by linarith
    refine ⟨ha, ?_⟩
    have h6 : b * M.dev v e = 0 := by
      unfold dev
      rw [← integral_const_mul, ← integral_zero ℝ ℝ (μ := M.m)]
      refine integral_congr_ae ?_
      filter_upwards [h1] with q hq
      rw [ha, zero_mul, zero_add] at hq
      calc b * (v q * M.fe e q) = v q * (b * M.fe e q) := by ring
        _ = 0 := by rw [hq, mul_zero]
    rw [hv.1.2.2.1] at h6
    exact (mul_eq_zero.1 h6).resolve_right (M.dpsi_pos e hI).ne'
  obtain ⟨z1, a1, a2⟩ := exists_dual_pair A B hrel 1 0
  obtain ⟨z2, b1, b2⟩ := exists_dual_pair A B hrel 0 1
  rw [hA, em] at a1 b1
  rw [hB, em] at a2 b2
  exact ⟨z1, z1.2, z2, z2.2, a1, a2, b1, b2⟩

/-- A small bounded variation of a profile is a profile, and its cost is differentiable along a
differentiable path of variations and efforts. -/
theorem cost_path {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : ℝ → ℝ} (hv : M.Profile U v)
    {z1 z2 : ℝ → ℝ} (h1 : z1 ∈ Densities.variations U v) (h2 : z2 ∈ Densities.variations U v)
    {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) {X Y : ℝ → ℝ} {X' Y' : ℝ} (hX : HasDerivAt X X' e)
    (hY : HasDerivAt Y Y' e) (hX0 : X e = 0) (hY0 : Y e = 0) :
    (∀ᶠ x in nhds e, M.Profile U fun q => v q + (X x * z1 q + Y x * z2 q)) ∧
      HasDerivAt (fun x => ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m)
        (∫ q, deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q ∂M.m) e := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨m1, n1, C1, b1, s1⟩ := h1
  obtain ⟨m2, n2, C2, b2, s2⟩ := h2
  obtain ⟨cf, Cf, -, hCf, hbf⟩ := M.density_bounds
  set n := max n1 n2
  set C := |C1| + |C2| + 1 with hC
  have hC0 : 0 < C := by positivity
  have c1 : ∀ q, |z1 q| ≤ C := fun q => by
    have := le_abs_self C1; have := abs_nonneg C2; linarith [b1 q]
  have c2 : ∀ q, |z2 q| ≤ C := fun q => by
    have := le_abs_self C2; have := abs_nonneg C1; linarith [b2 q]
  have t1 : ∀ q ∉ Densities.core U v n, z1 q = 0 := fun q hq =>
    s1 q fun h => hq (Densities.core_mono v (le_max_left _ _) h)
  have t2 : ∀ q ∉ Densities.core U v n, z2 q = 0 := fun q hq =>
    s2 q fun h => hq (Densities.core_mono v (le_max_right _ _) h)
  -- the path is Lipschitz at `e`
  have lX := hX.isBigO_sub.bound
  have lY := hY.isBigO_sub.bound
  obtain ⟨KX, lX⟩ := hX.isBigO_sub.isBigOWith
  obtain ⟨KY, lY⟩ := hY.isBigO_sub.isBigOWith
  have lX := lX.bound
  have lY := lY.bound
  set K := |KX| + |KY| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hmove : ∀ᶠ x in nhds e, ∀ q, |X x * z1 q + Y x * z2 q| ≤ 2 * K * C * |x - e| := by
    filter_upwards [lX, lY] with x hx hy q
    rw [hX0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    rw [hY0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    have p0 := abs_nonneg (x - e)
    have hx' : |X x| ≤ K * |x - e| := hx.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self KX, abs_nonneg KY]) p0)
    have hy' : |Y x| ≤ K * |x - e| := hy.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self KY, abs_nonneg KX]) p0)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 := mul_le_mul hx' (c1 q) (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul hy' (c2 q) (abs_nonneg _) (by positivity)
    linarith
  have hδ : 0 < 1 / (n + 1 : ℝ) / 2 := by positivity
  have hsmall : ∀ᶠ x in nhds e, ∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2 := by
    have hc : Filter.Tendsto (fun x => 2 * K * C * |x - e|) (nhds e)
        (nhds (2 * K * C * |e - e|)) := Continuous.tendsto (by fun_prop) _
    rw [sub_self, abs_zero, mul_zero] at hc
    filter_upwards [hmove, hc.eventually (gt_mem_nhds hδ)] with x h3 h4 q
    exact (h3 q).trans h4.le
  -- bounds on the utility levels and their costs
  have hlev : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) → ∀ q, v q ∈ U.levels →
      v q + (X x * z1 q + Y x * z2 q) ∈ U.levels := by
    intro x hx q hq
    by_cases hc : q ∈ Densities.core U v n
    · exact interior_subset (Densities.core_bounds hdu hc
        (by rw [add_sub_cancel_left]; exact hx q)).1
    · rw [t1 q hc, t2 q hc]; simpa using hq
  set L := 4 * (n : ℝ) * (n + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hlip : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) → ∀ q,
      |U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)| ≤ L * |X x * z1 q + Y x * z2 q| := by
    intro x hx q
    by_cases hc : q ∈ Densities.core U v n
    · have hball : ∀ y ∈ Metric.closedBall (v q) (1 / (n + 1 : ℝ) / 2),
          HasDerivWithinAt U.h (deriv U.h y) (Metric.closedBall (v q) (1 / (n + 1 : ℝ) / 2)) y ∧
            ‖deriv U.h y‖ ≤ L := fun y hy => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hy
        have := Densities.core_bounds hdu hc hy
        exact ⟨this.2.2.1.hasDerivWithinAt, this.2.2.2⟩
      have h3 := (convex_closedBall (v q) _).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (hball y hy).1) (fun y hy => (hball y hy).2)
        (Metric.mem_closedBall_self hδ.le)
        (show v q + (X x * z1 q + Y x * z2 q) ∈ Metric.closedBall (v q) _ by
          rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]; exact hx q)
      rwa [add_sub_cancel_left] at h3
    · rw [t1 q hc, t2 q hc]; simp
  have hwm : ∀ x, Measurable fun q => v q + (X x * z1 q + Y x * z2 q) := fun x =>
    hv.1.add ((m1.const_mul _).add (m2.const_mul _))
  have hsm : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) →
      AEStronglyMeasurable (fun q => U.h (v q + (X x * z1 q + Y x * z2 q))) M.m := by
    intro x hx
    refine (hhm.comp (hwm x)).aestronglyMeasurable.congr ?_
    filter_upwards [hv.2.1] with q hq using hhe _ (hlev x hx q hq)
  have hdiffint : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) →
      Integrable (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) M.m := by
    intro x hx
    refine Integrable.mono' (const_int (L * (1 / (n + 1 : ℝ) / 2))) ((hsm x hx).sub hv.2.2.2.1)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    exact (hlip x hx q).trans (mul_le_mul_of_nonneg_left (hx q) hL0)
  constructor
  · filter_upwards [hsmall] with x hx
    refine ⟨hwm x, ?_, ?_, ?_⟩
    · filter_upwards [hv.2.1] with q hq using hlev x hx q hq
    · refine hv.2.2.1.add (Integrable.mono' (const_int (1 / (n + 1 : ℝ) / 2))
        ((m1.const_mul _).add (m2.const_mul _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_))
      rw [Real.norm_eq_abs]; exact hx q
    · refine ((hdiffint x hx).add hv.2.2.2).congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply]; ring
  · have hs : {x | (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) ∧
        (∀ q, |X x * z1 q + Y x * z2 q| ≤ 2 * K * C * |x - e|) ∧ x ∈ Set.Ioo 0 M.top} ∈ nhds e := by
      filter_upwards [hsmall, hmove, Ioo_mem_nhds he.1 he.2] with x h3 h4 h5 using ⟨h3, h4, h5⟩
    have h0 : ∀ q, X e * z1 q + Y e * z2 q = 0 := fun q => by rw [hX0, hY0]; ring
    have hmeas : Measurable fun q => deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q :=
      (((measurable_deriv U.h).comp hv.1).mul ((m1.const_mul _).add (m2.const_mul _))).mul
        (M.f_meas e)
    refine hasDerivAt_integral_of_lip_at (m := M.m) (x0 := e)
      (F := fun x q => (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q)
      (F' := fun q => deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q)
      (bound := fun _ => L * (2 * K * C) * Cf) hs ?_ ?_ hmeas.aestronglyMeasurable ?_
      (const_int _) ?_
    · intro x hx
      exact (int_f (hdiffint x hx.1) (Set.Ioo_subset_Icc_self hx.2.2)).1
    · exact int_f (hdiffint e fun q => by rw [h0, abs_zero]; exact hδ.le)
        (Set.Ioo_subset_Icc_self he)
    · refine ae_of fun q hq x hx => ?_
      rw [h0 q, add_zero, sub_self, zero_mul, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_pos (M.f_pos x (Set.Ioo_subset_Icc_self hx.2.2) q hq), Real.norm_eq_abs]
      have r1 := (hlip x hx.1 q).trans (mul_le_mul_of_nonneg_left (hx.2.1 q) hL0)
      have r2 := (hbf x (Set.Ioo_subset_Icc_self hx.2.2) q hq).2.1
      calc _ ≤ L * (2 * K * C * |x - e|) * Cf :=
            mul_le_mul r1 r2 (M.f_pos x (Set.Ioo_subset_Icc_self hx.2.2) q hq).le (by positivity)
        _ = _ := by ring
    · refine ae_of fun q hq => ?_
      have d1 : HasDerivAt (fun x => X x * z1 q + Y x * z2 q) (X' * z1 q + Y' * z2 q) e :=
        (hX.mul_const _).add (hY.mul_const _)
      have d2 : HasDerivAt (fun x => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q))
          (deriv U.h (v q) * (X' * z1 q + Y' * z2 q)) e := by
        by_cases hc : q ∈ Densities.core U v n
        · have h3 := (Densities.core_bounds hdu hc (y := v q)
            (by rw [sub_self, abs_zero]; exact hδ.le)).2.2.1
          have h4 : HasDerivAt U.h (deriv U.h (v q)) (v q + (X e * z1 q + Y e * z2 q)) := by
            rw [h0, add_zero]; exact h3
          exact (h4.comp e (d1.const_add (v q))).sub_const _
        · simp only [t1 q hc, t2 q hc, mul_zero, add_zero]
          exact hasDerivAt_const _ _
      have d3 := d2.mul ((M.f_deriv e (Set.Ioo_subset_Icc_self he) q hq).hasDerivAt
        (Icc_mem_nhds he.1 he.2))
      refine d3.congr_deriv ?_
      rw [h0 q, add_zero, sub_self, zero_mul, add_zero]

/-- **Equation (5.29), corrected** (Laffont-Martimort, p. 195). Let `(v, e)` solve the relaxed
problem, in utility levels, with a positive effort and interior payments, and let the densities and
the disutility be twice differentiable in effort. Then there are `λ > 0` and `μ > 0` for which
(5.22) holds almost everywhere and the principal's first-order condition for effort is
`∫ (S - t) f_e + λ (∫ u(t) f_ee - ψ'') = 0`, with the multiplier `λ` of the incentive constraint. -/
theorem equation_5_29 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hv : M.IsLevelRelaxedBest U U0 S v e)
    (he0 : 0 < e) (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) {fee : ℝ → ℝ → ℝ} {C2 d2 : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, HasDerivAt (fun x => M.fe x q) (fee x q) x)
    (hb : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |fee x q| ≤ C2) (hm : Measurable (fee e))
    (hpsi : HasDerivAt M.dpsi d2 e) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (U.h (v q)) = mu + lam * (M.fe e q / M.f e q)) ∧
      M.dev (fun q => S q - U.h (v q)) e + lam * (∫ q, v q * fee e q ∂M.m - d2) = 0 := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨hpc, lam, mu, l1, l2, l3, -, -⟩ := equation_5_22_levels hU hdu hS hv he0 hint
  refine ⟨lam, mu, l1, l2, l3, ?_⟩
  obtain ⟨z1, hz1, z2, hz2, a1, a2, b1, b2⟩ := exists_two_variations hS hv he0 hint
  have iz : ∀ z ∈ Densities.variations U v, Integrable z M.m := by
    rintro z ⟨hz, n, C, hC, -⟩
    simpa using Densities.bounded_mul_int hz hC (const_int (M := M) 1)
  have i1 := iz z1 hz1
  have i2 := iz z2 hz2
  have iv := hv.1.1.2.2.1
  set B := ∫ q, v q * fee e q ∂M.m - d2 with hB
  have hds : ∀ {w : ℝ → ℝ}, Integrable w M.m →
      HasDerivAt (M.dev w) (∫ q, w q * fee e q ∂M.m) e := fun hw => dev_hasDerivAt hd hb hI hm hw
  -- the corrections that keep both constraints binding
  set p : ℝ → ℝ := fun x => U0 + M.psi x - M.ev v x with hp
  set r : ℝ → ℝ := fun x => M.dpsi x - M.dev v x with hr
  have hp0 : p e = 0 := by simp only [hp]; unfold agent at hpc; linarith
  have hr0 : r e = 0 := by simp only [hr]; rw [hv.1.2.2.1, sub_self]
  have hpd : HasDerivAt p 0 e := by
    have := ((M.psi_deriv e hI).const_add U0).sub (ev_hasDerivAt iv hI)
    rwa [hv.1.2.2.1, sub_self] at this
  have hrd : HasDerivAt r (-B) e := (hpsi.sub (hds iv)).congr_deriv (by rw [hB]; ring)
  set Δ : ℝ → ℝ := fun x => M.ev z1 x * M.dev z2 x - M.ev z2 x * M.dev z1 x with hΔ
  have hΔ1 : Δ e = 1 := by simp only [hΔ, a1, a2, b1, b2]; ring
  have hΔd : DifferentiableAt ℝ Δ e :=
    ((ev_hasDerivAt i1 hI).differentiableAt.mul (hds i2).differentiableAt).sub
      ((ev_hasDerivAt i2 hI).differentiableAt.mul (hds i1).differentiableAt)
  set X : ℝ → ℝ := fun x => (p x * M.dev z2 x - r x * M.ev z2 x) / Δ x with hX
  set Y : ℝ → ℝ := fun x => (r x * M.ev z1 x - p x * M.dev z1 x) / Δ x with hY
  have hXd : HasDerivAt X 0 e := by
    have := ((hpd.mul (hds i2)).sub (hrd.mul (ev_hasDerivAt i2 hI))).div hΔd.hasDerivAt
      (by rw [hΔ1]; exact one_ne_zero)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, hp0, hr0, b1, hΔ1]; ring
  have hYd : HasDerivAt Y (-B) e := by
    have := ((hrd.mul (ev_hasDerivAt i1 hI)).sub (hpd.mul (hds i1))).div hΔd.hasDerivAt
      (by rw [hΔ1]; exact one_ne_zero)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, hp0, hr0, a1, hΔ1]; ring
  have hX0 : X e = 0 := by simp only [hX, hp0, hr0]; ring
  have hY0 : Y e = 0 := by simp only [hY, hp0, hr0]; ring
  obtain ⟨hprof, hcost⟩ := cost_path hdu hv.1.1 hz1 hz2 hI hXd hYd hX0 hY0
  -- profit along the path
  set Φ : ℝ → ℝ := fun x => M.ev S x - M.ev (fun q => U.h (v q)) x -
    ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m with hΦ
  have hloc : IsLocalMax Φ e := by
    have hΔn : ∀ᶠ x in nhds e, Δ x ≠ 0 :=
      hΔd.continuousAt.eventually_ne (by rw [hΔ1]; exact one_ne_zero)
    filter_upwards [hprof, hΔn, Ioo_mem_nhds hI.1 hI.2] with x h1 h2 h3
    have hxI := Set.Ioo_subset_Icc_self h3
    have ih := hv.1.1.2.2.2
    have e1 : M.profit S (fun q => U.h (v q + (X x * z1 q + Y x * z2 q))) x = Φ x := by
      rw [profit_eq hS h1.2.2.2 hxI]
      have h4 : M.ev (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) x = _ :=
        ev_sub h1.2.2.2 ih hxI
      have h5 : ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m =
        M.ev (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) x := rfl
      simp only [hΦ]; rw [h5, h4]; ring
    have e2 : M.profit S (fun q => U.h (v q)) e = Φ e := by
      rw [profit_eq hS ih heI]
      simp only [hΦ, hX0, hY0, zero_mul, add_zero, sub_self, integral_zero, sub_zero]
    rw [← e1, ← e2]
    have j1 : Integrable (fun q => X x * z1 q) M.m := i1.const_mul _
    have j2 : Integrable (fun q => Y x * z2 q) M.m := i2.const_mul _
    have j3 : Integrable (fun q => X x * z1 q + Y x * z2 q) M.m := j1.add j2
    refine hv.2 _ x h1 ⟨⟨h3.1.le, h3.2⟩, ?_, ?_⟩
    · rw [dev_add iv j3 hxI, dev_add j1 j2 hxI, dev_mul, dev_mul]
      have e3 : X x * M.dev z1 x + Y x * M.dev z2 x = r x := by
        simp only [hX, hY]; field_simp; simp only [hΔ]; ring
      rw [e3]; simp only [hr]; ring
    · unfold agent
      rw [ev_add iv j3 hxI, ev_add j1 j2 hxI, ev_mul, ev_mul]
      have e3 : X x * M.ev z1 x + Y x * M.ev z2 x = p x := by
        simp only [hX, hY]; field_simp; simp only [hΔ]; ring
      rw [e3]; simp only [hp]; linarith
  have hder := ((ev_hasDerivAt hS hI).sub (ev_hasDerivAt hv.1.1.2.2.2 hI)).sub hcost
  have h0 := hloc.hasDerivAt_eq_zero hder
  -- the marginal cost of utility in the direction `z2` is `λ`
  have hlamz : ∫ q, deriv U.h (v q) * (0 * z1 q + -B * z2 q) * M.f e q ∂M.m = -B * lam := by
    have e1 : (fun q => deriv U.h (v q) * (0 * z1 q + -B * z2 q) * M.f e q) =ᵐ[M.m]
        fun q => -B * (mu * (z2 q * M.f e q) + lam * (z2 q * M.fe e q)) := by
      filter_upwards [l3, hint, ae_of (M := M) fun q hq => (M.f_pos e heI q hq).ne'] with q j1 j2 j3
      rw [(U.hasDerivAt_h hdu j2).deriv, j1]
      field_simp
      ring
    rw [integral_congr_ae e1, integral_const_mul,
      integral_add ((int_f i2 heI).const_mul _) ((int_fe i2 heI).const_mul _), integral_const_mul,
      integral_const_mul]
    change -B * (mu * M.ev z2 e + lam * M.dev z2 e) = _
    rw [b1, b2]; ring
  rw [hlamz] at h0
  have hsub : M.dev (fun q => S q - U.h (v q)) e = M.dev S e - M.dev (fun q => U.h (v q)) e := by
    unfold dev
    rw [← integral_sub (int_fe hS heI) (int_fe hv.1.1.2.2.2 heI)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)
  rw [hsub]; linarith

/-- **Equation (5.29) as printed**, with `μ` in place of `λ`, holds in the situation of
`equation_5_29` only if the two multipliers are equal or the agent's second-order condition holds
with equality. -/
theorem equation_5_29_printed_iff {A B lam mu : ℝ} (h : A + lam * B = 0) :
    A + mu * B = 0 ↔ mu = lam ∨ B = 0 := by
  constructor
  · intro h2
    have : (mu - lam) * B = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr h3
  · rintro (h2 | h2)
    · rw [h2]; exact h
    · rw [h2] at h ⊢; linarith

end EffortModel

end Incentives.MoralHazardConstraints
