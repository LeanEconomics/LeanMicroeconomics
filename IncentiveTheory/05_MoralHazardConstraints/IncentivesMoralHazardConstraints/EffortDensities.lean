/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Continuum
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A continuum of efforts and of performances: the relaxed problem

Laffont and Martimort, Section 5.2.3 (pp. 191-194). Output lies in `[a, b]`; effort `e ∈ [0, ē]`
gives it the density `f(·|e)`.

* `EffortModel`: densities that are positive and, with their derivative in effort, jointly
  continuous; a convex disutility with the Inada conditions of p. 191.
* `EffortModel.IsSecondBest`, `EffortModel.IsRelaxedBest`: the solutions of the programs `(P)`,
  with all the constraints (5.18), and `(P^R)`, with (5.20) in their place; in contracts, with
  versions in utility levels.
* `EffortModel.equation_5_22`: at a solution of `(P^R)` with a positive effort, participation
  binds and (5.22), (5.25)-(5.27) hold with `λ > 0` and `μ > 0`; the signs are derived.
* `EffortModel.proposition_5_2`: under MLRP the solution of `(P^R)` increases with output.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- The model of Section 5.2.3 (pp. 191-192). -/
structure EffortModel where
  /-- The least output. -/
  a : ℝ
  /-- The greatest output. -/
  b : ℝ
  /-- The greatest effort `ē`. -/
  top : ℝ
  /-- The density of output `q` under effort `e` is `f e q`. -/
  f : ℝ → ℝ → ℝ
  /-- The derivative of the density in effort. -/
  fe : ℝ → ℝ → ℝ
  /-- The disutility of effort. -/
  psi : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  dpsi : ℝ → ℝ
  a_lt : a < b
  top_pos : 0 < top
  f_meas : ∀ e, Measurable (f e)
  fe_meas : ∀ e, Measurable (fe e)
  f_cont : ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (Set.Icc 0 top ×ˢ Set.Icc a b)
  fe_cont : ContinuousOn (fun x : ℝ × ℝ => fe x.1 x.2) (Set.Icc 0 top ×ˢ Set.Icc a b)
  f_pos : ∀ e ∈ Set.Icc 0 top, ∀ q ∈ Set.Icc a b, 0 < f e q
  f_mass : ∀ e ∈ Set.Icc 0 top, ∫ q in Set.Icc a b, f e q = 1
  f_deriv : ∀ e ∈ Set.Icc 0 top, ∀ q ∈ Set.Icc a b,
    HasDerivWithinAt (fun x => f x q) (fe e q) (Set.Icc 0 top) e
  psi_zero : psi 0 = 0
  psi_cont : ContinuousOn psi (Set.Icc 0 top)
  psi_convex : ConvexOn ℝ (Set.Icc 0 top) psi
  psi_deriv : ∀ e ∈ Set.Ioo 0 top, HasDerivAt psi (dpsi e) e
  dpsi_zero : dpsi 0 = 0
  dpsi_pos : ∀ e ∈ Set.Ioo 0 top, 0 < dpsi e
  dpsi_top : Filter.Tendsto dpsi (nhdsWithin top (Set.Iio top)) Filter.atTop

namespace EffortModel

variable (M : EffortModel)

/-- Lebesgue measure on the outputs. -/
noncomputable def m : Measure ℝ := volume.restrict (Set.Icc M.a M.b)

/-- The expectation of `x(q)` under effort `e`. -/
noncomputable def ev (x : ℝ → ℝ) (e : ℝ) : ℝ := ∫ q, x q * M.f e q ∂M.m

/-- The derivative of the expectation of `x(q)` in effort, `∫ x f_e`. -/
noncomputable def dev (x : ℝ → ℝ) (e : ℝ) : ℝ := ∫ q, x q * M.fe e q ∂M.m

/-- The agent's utility `U(e)` for a profile `v(q) = u(t(q))` of utility levels. -/
noncomputable def agent (v : ℝ → ℝ) (e : ℝ) : ℝ := M.ev v e - M.psi e

variable {M} {U : Utility} {U0 : ℝ}

theorem ae_of {P : ℝ → Prop} (h : ∀ q ∈ Set.Icc M.a M.b, P q) : ∀ᵐ q ∂M.m, P q :=
  (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)

/-- Bounds on the densities and their derivatives. -/
theorem density_bounds (M : EffortModel) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ e ∈ Set.Icc 0 M.top, ∀ q ∈ Set.Icc M.a M.b, c ≤ M.f e q ∧ M.f e q ≤ C ∧ |M.fe e q| ≤ C := by
  have hK : IsCompact (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b).Nonempty :=
    ⟨(0, M.a), ⟨le_rfl, M.top_pos.le⟩, ⟨le_rfl, M.a_lt.le⟩⟩
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMinOn hne M.f_cont
  obtain ⟨y, -, hym⟩ := hK.exists_isMaxOn hne M.f_cont
  obtain ⟨z, -, hzm⟩ := hK.exists_isMaxOn hne M.fe_cont.abs
  refine ⟨M.f x.1 x.2, max (M.f y.1 y.2) |M.fe z.1 z.2|, M.f_pos _ hx.1 _ hx.2,
    lt_of_lt_of_le (M.f_pos _ hx.1 _ hx.2) ((hym hx).trans (le_max_left _ _)),
    fun e he q hq => ⟨hxm (Set.mk_mem_prod he hq), ?_, ?_⟩⟩
  · exact (hym (Set.mk_mem_prod he hq)).trans (le_max_left _ _)
  · exact (hzm (Set.mk_mem_prod he hq)).trans (le_max_right _ _)

/-- An integrable function times a bounded one is integrable. -/
theorem int_mul {x g : ℝ → ℝ} {C : ℝ} (hx : Integrable x M.m) (hg : Measurable g)
    (hC : ∀ q ∈ Set.Icc M.a M.b, |g q| ≤ C) : Integrable (fun q => x q * g q) M.m := by
  refine Integrable.mono' (hx.abs.mul_const C) (hx.1.mul hg.aestronglyMeasurable) ?_
  refine ae_of fun q hq => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC q hq) (abs_nonneg _)

theorem int_f {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    Integrable (fun q => x q * M.f e q) M.m := by
  obtain ⟨c, C, hc, -, h⟩ := M.density_bounds
  exact int_mul hx (M.f_meas e) (C := C) fun q hq => by
    rw [abs_of_pos (M.f_pos e he q hq)]; exact (h e he q hq).2.1

theorem int_fe {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    Integrable (fun q => x q * M.fe e q) M.m := by
  obtain ⟨c, C, -, -, h⟩ := M.density_bounds
  exact int_mul hx (M.fe_meas e) (C := C) fun q hq => (h e he q hq).2.2

/-- Integrability against one density is integrability against Lebesgue measure. -/
theorem int_of_f {x : ℝ → ℝ} {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (h : Integrable (fun q => x q * M.f e q) M.m) : Integrable x M.m := by
  obtain ⟨c, C, hc, -, hb⟩ := M.density_bounds
  have h1 := int_mul h (M.f_meas e).inv (C := c⁻¹) fun q hq => by
    rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (M.f_pos e he q hq))]
    exact inv_anti₀ hc (hb e he q hq).1
  refine h1.congr (ae_of fun q hq => ?_)
  have := (M.f_pos e he q hq).ne'
  simp only [Pi.inv_apply]; field_simp

theorem const_int (x : ℝ) : Integrable (fun _ => x) M.m := by
  have : Continuous fun _ : ℝ => x := continuous_const
  exact this.continuousOn.integrableOn_Icc

theorem ev_const (x : ℝ) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.ev (fun _ => x) e = x := by
  unfold ev
  rw [integral_const_mul]
  have : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e he
  rw [this, mul_one]

theorem ev_add {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.ev (fun q => x q + y q) e = M.ev x e + M.ev y e := by
  unfold ev
  rw [← integral_add (int_f hx he) (int_f hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_mul (c : ℝ) (x : ℝ → ℝ) (e : ℝ) : M.ev (fun q => c * x q) e = c * M.ev x e := by
  unfold ev
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_sub {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.ev (fun q => x q - y q) e = M.ev x e - M.ev y e := by
  unfold ev
  rw [← integral_sub (int_f hx he) (int_f hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem dev_add {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.dev (fun q => x q + y q) e = M.dev x e + M.dev y e := by
  unfold dev
  rw [← integral_add (int_fe hx he) (int_fe hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem dev_mul (c : ℝ) (x : ℝ → ℝ) (e : ℝ) : M.dev (fun q => c * x q) e = c * M.dev x e := by
  unfold dev
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_mono {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m)
    (h : ∀ᵐ q ∂M.m, x q ≤ y q) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.ev x e ≤ M.ev y e := by
  refine integral_mono_ae (int_f hx he) (int_f hy he) ?_
  filter_upwards [h, ae_of (M := M) fun q hq => (M.f_pos e he q hq).le] with q h1 h2
  exact mul_le_mul_of_nonneg_right h1 h2

theorem ev_congr {x y : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, x q = y q) (e : ℝ) : M.ev x e = M.ev y e :=
  integral_congr_ae (by filter_upwards [h] with q hq; rw [hq])

theorem dev_congr {x y : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, x q = y q) (e : ℝ) : M.dev x e = M.dev y e :=
  integral_congr_ae (by filter_upwards [h] with q hq; rw [hq])

/-- The densities are Lipschitz in effort, uniformly in output. -/
theorem f_lipschitz (M : EffortModel) : ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Set.Icc 0 M.top,
    ∀ e' ∈ Set.Icc 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |M.f e' q - M.f e q| ≤ C * |e' - e| := by
  obtain ⟨c, C, -, hC, h⟩ := M.density_bounds
  refine ⟨C, hC, fun e he e' he' q hq => ?_⟩
  have := (convex_Icc 0 M.top).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => M.f x q) (fun x hx => M.f_deriv x hx q hq)
    (fun x hx => (h x hx q hq).2.2) he he'
  simpa [Real.norm_eq_abs] using this

/-- The expectation of an integrable function is Lipschitz in effort. -/
theorem ev_lipschitz {x : ℝ → ℝ} (hx : Integrable x M.m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ e ∈ Set.Icc 0 M.top, ∀ e' ∈ Set.Icc 0 M.top, |M.ev x e' - M.ev x e| ≤ C * |e' - e| := by
  obtain ⟨C, hC, h⟩ := M.f_lipschitz
  refine ⟨C * ∫ q, |x q| ∂M.m, mul_nonneg hC.le (integral_nonneg fun q => abs_nonneg _),
    fun e he e' he' => ?_⟩
  unfold ev
  rw [← integral_sub (int_f hx he') (int_f hx he), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hx.abs.mul_const (C * |e' - e|))
    (ae_of fun q hq => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h e he e' he' q hq) (abs_nonneg _)
  · rw [integral_mul_const]; ring

theorem ev_continuousOn {x : ℝ → ℝ} (hx : Integrable x M.m) :
    ContinuousOn (M.ev x) (Set.Icc 0 M.top) := by
  obtain ⟨C, hC, h⟩ := ev_lipschitz hx
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun e' he' e he => by
    rw [Real.dist_eq, Real.dist_eq]; exact h e he e' he').continuousOn

/-- **Differentiation under the integral** at interior efforts. -/
theorem ev_hasDerivAt {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) :
    HasDerivAt (M.ev x) (M.dev x e) e := by
  obtain ⟨c, C, -, -, h⟩ := M.density_bounds
  have heI := Set.Ioo_subset_Icc_self he
  have hs : Set.Ioo 0 M.top ∈ nhds e := Ioo_mem_nhds he.1 he.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.m) (x₀ := e)
    (F := fun e q => x q * M.f e q) (F' := fun e q => x q * M.fe e q)
    (bound := fun q => |x q| * C) hs
    (by filter_upwards [hs] with y hy using (int_f hx (Set.Ioo_subset_Icc_self hy)).1)
    (int_f hx heI) (int_fe hx heI).1
    (ae_of fun q hq y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h y (Set.Ioo_subset_Icc_self hy) q hq).2.2 (abs_nonneg _))
    (hx.abs.mul_const C)
    (ae_of fun q hq y hy => ((M.f_deriv y (Set.Ioo_subset_Icc_self hy) q hq).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).const_mul (x q))).2

/-- The density derivatives integrate to zero. -/
theorem dev_const (x : ℝ) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) : M.dev (fun _ => x) e = 0 := by
  have h1 := ev_hasDerivAt (const_int (M := M) x) he
  have h2 : HasDerivAt (M.ev fun _ => x) 0 e := by
    refine (hasDerivAt_const e x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds he.1 he.2] with y hy using ev_const x (Set.Ioo_subset_Icc_self hy)
  exact h1.unique h2

theorem fe_mass {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) : ∫ q, M.fe e q ∂M.m = 0 := by
  have := dev_const (M := M) 1 he
  simpa [dev] using this

theorem agent_hasDerivAt {v : ℝ → ℝ} (hv : Integrable v M.m) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) :
    HasDerivAt (M.agent v) (M.dev v e - M.dpsi e) e :=
  (ev_hasDerivAt hv he).sub (M.psi_deriv e he)

/-! ### The programs -/

/-- Admissible contracts: measurable, with expected payment and utility. -/
def Contract (M : EffortModel) (U : Utility) (t : ℝ → ℝ) : Prop :=
  Measurable t ∧ (∀ᵐ q ∂M.m, t q ∈ U.transfers) ∧ Integrable (fun q => U.u (t q)) M.m ∧
    Integrable t M.m

/-- Admissible profiles of utility levels. -/
def Profile (M : EffortModel) (U : Utility) (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ q ∂M.m, v q ∈ U.levels) ∧ Integrable v M.m ∧
    Integrable (fun q => U.h (v q)) M.m

/-- The constraints (5.18), against all efforts, and (5.19), on the utilities `v(q) = u(t(q))`. -/
def Global (M : EffortModel) (U0 e : ℝ) (v : ℝ → ℝ) : Prop :=
  e ∈ Set.Icc 0 M.top ∧ (∀ e' ∈ Set.Icc 0 M.top, M.agent v e' ≤ M.agent v e) ∧ U0 ≤ M.agent v e

/-- The constraints (5.20) and (5.19) on the utilities `v(q) = u(t(q))`. As `ψ'(ē) = +∞`, the
effort `ē` cannot satisfy (5.20). -/
def Local (M : EffortModel) (U0 e : ℝ) (v : ℝ → ℝ) : Prop :=
  e ∈ Set.Ico 0 M.top ∧ M.dev v e = M.dpsi e ∧ U0 ≤ M.agent v e

/-- The principal's expected profit. -/
noncomputable def profit (M : EffortModel) (S t : ℝ → ℝ) (e : ℝ) : ℝ := M.ev (fun q => S q - t q) e

/-- **Program `(P)`** (p. 192): `(t, e)` is feasible and at least as profitable as every feasible
pair of a contract and an effort. -/
def IsSecondBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S t : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Contract U t ∧ M.Global U0 e fun q => U.u (t q)) ∧
    ∀ t' e', M.Contract U t' → (M.Global U0 e' fun q => U.u (t' q)) →
      M.profit S t' e' ≤ M.profit S t e

/-- **The relaxed program `(P^R)`** (p. 193). -/
def IsRelaxedBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S t : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Contract U t ∧ M.Local U0 e fun q => U.u (t q)) ∧
    ∀ t' e', M.Contract U t' → (M.Local U0 e' fun q => U.u (t' q)) →
      M.profit S t' e' ≤ M.profit S t e

/-- Program `(P)` in utility levels. -/
def IsLevelSecondBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S v : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Profile U v ∧ M.Global U0 e v) ∧ ∀ w e', M.Profile U w → M.Global U0 e' w →
    M.profit S (fun q => U.h (w q)) e' ≤ M.profit S (fun q => U.h (v q)) e

/-- Program `(P^R)` in utility levels. -/
def IsLevelRelaxedBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S v : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Profile U v ∧ M.Local U0 e v) ∧ ∀ w e', M.Profile U w → M.Local U0 e' w →
    M.profit S (fun q => U.h (w q)) e' ≤ M.profit S (fun q => U.h (v q)) e

theorem agent_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) (e : ℝ) :
    M.agent v e = M.agent w e := by unfold agent; rw [ev_congr h]

theorem global_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) {e : ℝ} :
    M.Global U0 e v ↔ M.Global U0 e w := by
  unfold Global; simp only [agent_congr h]

theorem local_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) {e : ℝ} :
    M.Local U0 e v ↔ M.Local U0 e w := by
  unfold Local; rw [agent_congr h, dev_congr h]

theorem profit_congr {t s : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, t q = s q) (S : ℝ → ℝ) (e : ℝ) :
    M.profit S t e = M.profit S s e :=
  ev_congr (by filter_upwards [h] with q hq; rw [hq]) e

/-- The utility profile of a contract, in a measurable version. -/
theorem Contract.profile {t : ℝ → ℝ} (ht : M.Contract U t) :
    ∃ v, M.Profile U v ∧ (∀ᵐ q ∂M.m, v q = U.u (t q)) ∧ ∀ᵐ q ∂M.m, U.h (v q) = t q := by
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  have h1 : ∀ᵐ q ∂M.m, hu (t q) = U.u (t q) := by
    filter_upwards [ht.2.1] with q hq using hue _ hq
  have h2 : ∀ᵐ q ∂M.m, U.h (hu (t q)) = t q := by
    filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1, U.h_u _ j2]
  refine ⟨fun q => hu (t q), ⟨hum.comp ht.1, ?_, ht.2.2.1.congr ?_, ht.2.2.2.congr ?_⟩, h1, h2⟩
  · filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1]; exact U.u_mem _ j2
  · filter_upwards [h1] with q j using j.symm
  · filter_upwards [h2] with q j using j.symm

/-- The contract of a utility profile, in a measurable version. -/
theorem Profile.contract {v : ℝ → ℝ} (hv : M.Profile U v) :
    ∃ t, M.Contract U t ∧ (∀ᵐ q ∂M.m, v q = U.u (t q)) ∧ ∀ᵐ q ∂M.m, U.h (v q) = t q := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have h1 : ∀ᵐ q ∂M.m, hh (v q) = U.h (v q) := by
    filter_upwards [hv.2.1] with q hq using hhe _ hq
  have h2 : ∀ᵐ q ∂M.m, v q = U.u (hh (v q)) := by
    filter_upwards [h1, hv.2.1] with q j1 j2; rw [j1, U.u_h _ j2]
  refine ⟨fun q => hh (v q), ⟨hhm.comp hv.1, ?_, hv.2.2.1.congr h2, hv.2.2.2.congr ?_⟩, h2, ?_⟩
  · filter_upwards [h1, hv.2.1] with q j1 j2; rw [j1]; exact U.h_mem _ j2
  · filter_upwards [h1] with q j using j.symm
  · filter_upwards [h1] with q j using j.symm

/-- **The change of variables** `v = u(t)` in both programs. -/
theorem levels_iff {S t v : ℝ → ℝ} {e : ℝ} (ht : M.Contract U t) (hv : M.Profile U v)
    (h1 : ∀ᵐ q ∂M.m, v q = U.u (t q)) :
    (M.IsSecondBest U U0 S t e ↔ M.IsLevelSecondBest U U0 S v e) ∧
      (M.IsRelaxedBest U U0 S t e ↔ M.IsLevelRelaxedBest U U0 S v e) := by
  have h2 : ∀ᵐ q ∂M.m, U.h (v q) = t q := by
    filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1, U.h_u _ j2]
  constructor
  · constructor
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨hv, (global_congr h1).2 g⟩, fun w e' hw hg => ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := hw.contract
      rw [profit_congr h2, profit_congr s2]
      exact hopt s e' hs ((global_congr s1).1 hg)
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨ht, (global_congr h1).1 g⟩, fun s e' hs hg => ?_⟩
      obtain ⟨w, hw, s1, s2⟩ := hs.profile
      rw [← profit_congr h2, ← profit_congr s2]
      exact hopt w e' hw ((global_congr s1).2 hg)
  · constructor
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨hv, (local_congr h1).2 g⟩, fun w e' hw hg => ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := hw.contract
      rw [profit_congr h2, profit_congr s2]
      exact hopt s e' hs ((local_congr s1).1 hg)
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨ht, (local_congr h1).1 g⟩, fun s e' hs hg => ?_⟩
      obtain ⟨w, hw, s1, s2⟩ := hs.profile
      rw [← profit_congr h2, ← profit_congr s2]
      exact hopt w e' hw ((local_congr s1).2 hg)

theorem profit_eq {S t : ℝ → ℝ} (hS : Integrable S M.m) (ht : Integrable t M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.profit S t e = M.ev S e - M.ev t e := ev_sub hS ht he

/-! ### The relaxed problem at a given effort -/

/-- A convex inverse utility has a supporting line at every interior level. -/
theorem exists_support {x : ℝ} (hx : x ∈ interior U.levels) :
    ∃ k : ℝ, ∀ y ∈ U.levels, U.h x + k * (y - x) ≤ U.h y := by
  refine ⟨derivWithin U.h (Set.Ioi x) x, fun y hy => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · have h1 := U.h_convex.rightDeriv_le_slope_of_mem_interior hx hy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 := (U.h_convex.slope_le_leftDeriv_of_mem_interior hy hx h).trans
      (U.h_convex.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- For a strictly risk-averse agent the supporting line touches only at the level itself. -/
theorem support_lt (hU : U.RiskAverse) {x k : ℝ} (hx : x ∈ U.levels)
    (h : ∀ y ∈ U.levels, U.h x + k * (y - x) ≤ U.h y) {y : ℝ} (hy : y ∈ U.levels) (hne : y ≠ x) :
    U.h x + k * (y - x) < U.h y := by
  have h1 := hU.2 hx hy hne.symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h2 := h _ (U.levels_convex hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num))
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- If the mean of a profile is not an interior level, the profile is constant. -/
theorem const_of_mean {v : ℝ → ℝ} (hv : M.Profile U v) {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (hm : M.ev v e ∉ interior U.levels) : ∀ᵐ q ∂M.m, v q = M.ev v e := by
  set x := M.ev v e with hx
  have hz : M.ev (fun q => v q - x) e = 0 := by
    rw [ev_sub hv.2.2.1 (const_int x) he, ev_const x he, ← hx, sub_self]
  have hi := int_f (hv.2.2.1.sub (const_int x)) he
  have hne : (ae M.m).NeBot := by
    rw [ae_neBot]
    intro h0
    have h1 : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e he
    rw [h0, integral_zero_measure] at h1
    exact zero_ne_one h1
  have hsplit : (∀ y ∈ U.levels, y ≤ x) ∨ ∀ y ∈ U.levels, x ≤ y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := hcon
    exact hm (interior_maximal (s := U.levels) (t := Set.Ioo z y)
      (fun w hw => U.mem_of_between hz hy hw.1.le hw.2.le) isOpen_Ioo ⟨h2, h1⟩)
  rcases hsplit with h | h
  · have h1 : ∀ᵐ q ∂M.m, 0 ≤ (x - v q) * M.f e q := by
      filter_upwards [hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 (h _ j1)) j2.le
    have e1 : (fun q => (x - v q) * M.f e q) = fun q => -((v q - x) * M.f e q) := by
      funext q; ring
    have h2 : ∫ q, (x - v q) * M.f e q ∂M.m = 0 := by
      rw [e1, integral_neg]; exact neg_eq_zero.2 hz
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 (by rw [e1]; exact hi.neg)).1 h2
    filter_upwards [h3, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
    have := (mul_eq_zero.1 j1).resolve_right j2.ne'
    linarith
  · have h1 : ∀ᵐ q ∂M.m, 0 ≤ (v q - x) * M.f e q := by
      filter_upwards [hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 (h _ j1)) j2.le
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 hi).1 hz
    filter_upwards [h3, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
    have := (mul_eq_zero.1 j1).resolve_right j2.ne'
    linarith

theorem m_neBot (M : EffortModel) : (ae M.m).NeBot := by
  rw [ae_neBot]
  intro h0
  have h1 : ∫ q, M.f 0 q ∂M.m = 1 := M.f_mass 0 ⟨le_rfl, M.top_pos.le⟩
  rw [h0, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- **Jensen's inequality**: the mean of a profile is a utility level, and giving it for sure costs
no more; with strict risk aversion it costs as much only if the profile is constant. -/
theorem jensen {v : ℝ → ℝ} (hv : M.Profile U v) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    M.ev v e ∈ U.levels ∧ U.h (M.ev v e) ≤ M.ev (fun q => U.h (v q)) e ∧
      (U.RiskAverse → M.ev (fun q => U.h (v q)) e ≤ U.h (M.ev v e) →
        ∀ᵐ q ∂M.m, v q = M.ev v e) := by
  have hne := M.m_neBot
  set x := M.ev v e with hx
  by_cases hm : x ∈ interior U.levels
  · obtain ⟨k, hk⟩ := exists_support hm
    have i1 : Integrable (fun q => v q - x) M.m := hv.2.2.1.sub (const_int (M := M) x)
    have i2 : Integrable (fun q => U.h x + k * (v q - x)) M.m :=
      (const_int (U.h x)).add (i1.const_mul k)
    have h1 : M.ev (fun q => U.h x + k * (v q - x)) e = U.h x := by
      rw [ev_add (const_int _) (i1.const_mul k) he, ev_const _ he, ev_mul,
        ev_sub hv.2.2.1 (const_int x) he, ev_const _ he, ← hx, sub_self, mul_zero, add_zero]
    have h2 : ∀ᵐ q ∂M.m, U.h x + k * (v q - x) ≤ U.h (v q) := by
      filter_upwards [hv.2.1] with q hq using hk _ hq
    refine ⟨interior_subset hm, h1 ▸ ev_mono i2 hv.2.2.2 h2 he, fun hU hle => ?_⟩
    have i3 := int_f (hv.2.2.2.sub i2) he
    have h3 : ∀ᵐ q ∂M.m, 0 ≤ (U.h (v q) - (U.h x + k * (v q - x))) * M.f e q := by
      filter_upwards [h2, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 j1) j2.le
    have h4 : ∫ q, (U.h (v q) - (U.h x + k * (v q - x))) * M.f e q ∂M.m = 0 := by
      have h5 : M.ev (fun q => U.h (v q) - (U.h x + k * (v q - x))) e = _ :=
        ev_sub hv.2.2.2 i2 he
      rw [h1] at h5
      refine le_antisymm ?_ (integral_nonneg_of_ae h3)
      change M.ev _ e ≤ 0
      rw [h5]; linarith
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h3 i3).1 h4
    filter_upwards [h6, hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2 j3
    by_contra hcon
    have := support_lt hU (interior_subset hm) hk j2 hcon
    have := (mul_eq_zero.1 j1).resolve_right j3.ne'
    linarith
  · have h := const_of_mean hv he hm
    obtain ⟨q0, h1, h2⟩ := (h.and hv.2.1).exists
    refine ⟨by rw [← hx] at h1; rw [← h1]; exact h2, ?_, fun _ _ => h⟩
    rw [ev_congr (y := fun _ => U.h x) (by filter_upwards [h] with q j; rw [j]), ev_const _ he]

/-- The mixture `s v + (1 - s) y` of a profile with a sure level. -/
theorem Profile.mix {v : ℝ → ℝ} (hv : M.Profile U v) {y s : ℝ} (hy : y ∈ U.levels) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : M.Profile U (fun q => s * v q + (1 - s) * y) ∧
      ∀ e ∈ Set.Icc 0 M.top, M.ev (fun q => U.h (s * v q + (1 - s) * y)) e ≤
        s * M.ev (fun q => U.h (v q)) e + (1 - s) * U.h y := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hmeas : Measurable fun q => s * v q + (1 - s) * y := (hv.1.const_mul s).add_const _
  have hlev : ∀ᵐ q ∂M.m, s * v q + (1 - s) * y ∈ U.levels := by
    filter_upwards [hv.2.1] with q hq
    exact U.levels_convex hq hy h0 (sub_nonneg.2 h1) (by ring)
  have hle : ∀ᵐ q ∂M.m, U.h (s * v q + (1 - s) * y) ≤ s * U.h (v q) + (1 - s) * U.h y := by
    filter_upwards [hv.2.1] with q hq
    exact U.h_convex.2 hq hy h0 (sub_nonneg.2 h1) (by ring)
  have hint : Integrable (fun q => U.h (s * v q + (1 - s) * y)) M.m := by
    refine Integrable.mono' (hv.2.2.2.abs.add (const_int |U.h y|)) ?_ ?_
    · refine (hhm.comp hmeas).aestronglyMeasurable.congr ?_
      filter_upwards [hlev] with q hq using hhe _ hq
    · filter_upwards [hv.2.1] with q hq
      have hb : |U.h (s * v q + (1 - s) * y)| ≤ max |U.h (v q)| |U.h y| := by
        rcases le_total (v q) y with h | h
        · exact (Densities.abs_h_le hq hy (by nlinarith) (by nlinarith)).2
        · rw [max_comm]
          exact (Densities.abs_h_le hy hq (by nlinarith) (by nlinarith)).2
      exact hb.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have i2 : Integrable (fun q => s * U.h (v q) + (1 - s) * U.h y) M.m :=
    (hv.2.2.2.const_mul s).add (const_int _)
  refine ⟨⟨hmeas, hlev, (hv.2.2.1.const_mul s).add (const_int _), hint⟩, fun e he => ?_⟩
  refine (ev_mono hint i2 hle he).trans (le_of_eq ?_)
  rw [ev_add (hv.2.2.2.const_mul s) (const_int _) he, ev_mul, ev_const _ he]

/-- **The relaxed problem at its effort is a problem of Chapter 4.** At a positive effort `e` the
solution of `(P^R)` solves the two-effort problem of Appendix 4.2 with densities `f(·|e)` and
`f(·|e) - c f_e(·|e)` and disutility `c ψ'(e)`, for a small `c > 0`. There the incentive constraint
is the inequality `∫ v f_e ≥ ψ'(e)`: the sign of the multiplier follows, and is not assumed. -/
theorem relaxed_two_effort {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (hv : M.IsLevelRelaxedBest U U0 S v e) (he0 : 0 < e) :
    ∃ (c : ℝ) (D : Densities ℝ), 0 < c ∧ D.m = M.m ∧ D.f1 = M.f e ∧
      (D.f0 = fun q => M.f e q - c * M.fe e q) ∧
      D.IsLevelMin U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) v ∧
      ∀ w, M.Profile U w → M.Local U0 e w →
        D.LevelFeasible U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w := by
  obtain ⟨⟨hprof, he, hic, hpc⟩, hopt⟩ := hv
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, he.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨k, C, hk, hC, hb⟩ := M.density_bounds
  have hc : 0 < k / C := div_pos hk hC
  set c := k / C with hcdef
  have hfeint : Integrable (M.fe e) M.m := by
    simpa using int_fe (const_int (M := M) 1) heI
  have hfint : Integrable (M.f e) M.m := by simpa using int_f (const_int (M := M) 1) heI
  let D : Densities ℝ :=
    { m := M.m, f0 := fun q => M.f e q - c * M.fe e q, f1 := M.f e
      f0_meas := (M.f_meas e).sub ((M.fe_meas e).const_mul c), f1_meas := M.f_meas e
      f0_nonneg := ae_of fun q hq => by
        obtain ⟨h1, -, h2⟩ := hb e heI q hq
        have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hc.le
        have h4 : c * C = k := div_mul_cancel₀ _ hC.ne'
        linarith
      f1_pos := ae_of fun q hq => M.f_pos e heI q hq
      f0_mass := by
        rw [integral_sub hfint (hfeint.const_mul c), integral_const_mul, fe_mass hI, mul_zero,
          sub_zero]
        exact M.f_mass e heI
      f1_mass := M.f_mass e heI }
  have hd := M.dpsi_pos e hI
  have hf0 : ∀ w, Integrable w M.m → Integrable (fun q => w q * (M.f e q - c * M.fe e q)) M.m ∧
      ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m = M.ev w e - c * M.dev w e := by
    intro w hw
    have e1 : (fun q => w q * (M.f e q - c * M.fe e q)) =
        fun q => w q * M.f e q - c * (w q * M.fe e q) := by funext q; ring
    rw [e1]
    refine ⟨(int_f hw heI).sub ((int_fe hw heI).const_mul c), ?_⟩
    rw [integral_sub (int_f hw heI) ((int_fe hw heI).const_mul c), integral_const_mul]; rfl
  have hfeas : ∀ w, D.LevelFeasible U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w ↔
      M.Profile U w ∧ M.dpsi e ≤ M.dev w e ∧ U0 ≤ M.agent w e := by
    intro w
    constructor
    · rintro ⟨a1, a2, -, a4, a5, a6, a7⟩
      have hw : Integrable w M.m := int_of_f heI a4
      refine ⟨⟨a1, a2, hw, int_of_f heI a5⟩, ?_, ?_⟩
      · change ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m ≤ M.ev w e - _ at a6
        rw [(hf0 w hw).2] at a6
        exact le_of_mul_le_mul_left (by linarith) hc
      · change _ ≤ M.ev w e - _ at a7
        unfold agent; linarith
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      refine ⟨a1, a2, (hf0 w a3).1, int_f a3 heI, int_f a4 heI, ?_, ?_⟩
      · change ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m ≤ M.ev w e - _
        rw [(hf0 w a3).2]
        have := mul_le_mul_of_nonneg_left a5 hc.le
        linarith
      · change _ ≤ M.ev w e - _
        unfold agent at a6; linarith
  refine ⟨c, D, hc, rfl, rfl, rfl, ⟨(hfeas v).2 ⟨hprof, hic.ge, hpc⟩, fun w hw => ?_⟩,
    fun w h1 h2 => (hfeas w).2 ⟨h1, h2.2.1.ge, h2.2.2⟩⟩
  obtain ⟨w1, w2, w3⟩ := (hfeas w).1 hw
  -- slacken the incentive constraint by mixing with the sure mean
  have hdw : 0 < M.dev w e := hd.trans_le w2
  set s := M.dpsi e / M.dev w e with hs
  have hs0 : 0 ≤ s := (div_pos hd hdw).le
  have hs1 : s ≤ 1 := (div_le_one hdw).2 w2
  obtain ⟨j1, j2, -⟩ := jensen w1 heI
  obtain ⟨x1, x2⟩ := w1.mix j1 hs0 hs1
  have k1 := hopt _ e x1 ⟨he, by
      rw [dev_add (w1.2.2.1.const_mul s) (const_int _) heI, dev_mul, dev_const _ hI, add_zero, hs,
        div_mul_cancel₀ _ hdw.ne'], by
      unfold agent
      rw [ev_add (w1.2.2.1.const_mul s) (const_int _) heI, ev_mul, ev_const _ heI]
      unfold agent at w3; linarith⟩
  rw [profit_eq hS x1.2.2.2 heI, profit_eq hS hprof.2.2.2 heI] at k1
  have k2 := x2 e heI
  have k3 := mul_le_mul_of_nonneg_left j2 (sub_nonneg.2 hs1)
  change M.ev (fun q => U.h (v q)) e ≤ M.ev (fun q => U.h (w q)) e
  linarith

/-- **Uniqueness**: two solutions of the relaxed problem with the same positive effort agree almost
everywhere, for a strictly risk-averse agent. -/
theorem relaxed_unique (hU : U.RiskAverse) {S v w : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (he0 : 0 < e) (hv : M.IsLevelRelaxedBest U U0 S v e) (hw : M.IsLevelRelaxedBest U U0 S w e) :
    ∀ᵐ q ∂M.m, v q = w q := by
  obtain ⟨c, D, -, em, e1, -, hmin, hf⟩ := relaxed_two_effort hS hv he0
  have heI := Set.Ico_subset_Icc_self hv.1.2.1
  have h1 := hw.2 v e hv.1.1 hv.1.2
  rw [profit_eq hS hv.1.1.2.2.2 heI, profit_eq hS hw.1.1.2.2.2 heI] at h1
  have h2 : D.IsLevelMin U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w := by
    refine ⟨hf w hw.1.1 hw.1.2, fun x hx => le_trans ?_ (hmin.2 x hx)⟩
    rw [em, e1]
    change M.ev (fun q => U.h (w q)) e ≤ M.ev (fun q => U.h (v q)) e
    linarith
  have := Densities.continuum_unique hU hmin h2
  rwa [em] at this

/-- **Equations (5.22) and (5.25)-(5.27)** (Laffont-Martimort, pp. 193-194), in utility levels.
Let `(v, e)` solve the relaxed problem at a positive effort, with interior payments almost
everywhere, and let the agent be strictly risk averse. Then the participation constraint binds and
there are multipliers `λ > 0` of (5.20) and `μ > 0` of (5.19) with
`1/u'(t(q)) = μ + λ f_e(q|e)/f(q|e)`, `μ = E[1/u'(t)]` and `λ ψ'(e) = cov(u(t), 1/u'(t))`. -/
theorem equation_5_22_levels (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hv : M.IsLevelRelaxedBest U U0 S v e)
    (he0 : 0 < e) (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) :
    M.agent v e = U0 ∧ ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (U.h (v q)) = mu + lam * (M.fe e q / M.f e q)) ∧
      mu = M.ev (fun q => 1 / du (U.h (v q))) e ∧
      lam * M.dpsi e = M.ev (fun q => v q * (1 / du (U.h (v q)))) e -
        M.ev v e * M.ev (fun q => 1 / du (U.h (v q))) e := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨c, D, hc, em, e1, e0, hmin, -⟩ := relaxed_two_effort hS hv he0
  obtain ⟨-, h2, lam, mu, l1, l2, l3, -, l5, l6⟩ :=
    Densities.continuum_foc hU hdu (mul_pos hc (M.dpsi_pos e hI)) hmin (by rw [em]; exact hint)
  rw [em, e1] at h2 l5 l6
  rw [em] at l3
  refine ⟨?_, lam * c, mu, mul_pos l1 hc, l2, ?_, l5, ?_⟩
  · change M.ev v e - _ = _ at h2
    unfold agent; linarith
  · filter_upwards [l3, ae_of (M := M) fun q hq => M.f_pos e heI q hq] with q j1 j2
    rw [j1, Densities.lr, e1, e0]
    ring
  · rw [mul_assoc]; exact l6

/-- **Equations (5.22) and (5.25)-(5.27)** (Laffont-Martimort, pp. 193-194), for the contract. The
relaxed problem `(P^R)` compares `(t, e)` with all contracts and all efforts that satisfy (5.19)
and (5.20). At a solution with a positive effort and interior payments the participation constraint
binds, (5.22) holds almost everywhere with `λ > 0` and `μ > 0`, `μ = E[1/u'(t)]`, and
`λ ψ'(e) = cov(u(t), 1/u'(t)) > 0`. The multipliers and their signs are derived. -/
theorem equation_5_22 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {S t : ℝ → ℝ}
    (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) :
    M.ev (fun q => U.u (t q)) e - M.psi e = U0 ∧ ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (t q) = mu + lam * (M.fe e q / M.f e q)) ∧
      mu = M.ev (fun q => 1 / du (t q)) e ∧
      (∀ᵐ q ∂M.m, lam * (M.fe e q / M.f e q) = 1 / du (t q) - M.ev (fun q => 1 / du (t q)) e) ∧
      lam * M.dpsi e = M.ev (fun q => U.u (t q) * (1 / du (t q))) e -
        M.ev (fun q => U.u (t q)) e * M.ev (fun q => 1 / du (t q)) e ∧
      0 < M.ev (fun q => U.u (t q) * (1 / du (t q))) e -
        M.ev (fun q => U.u (t q)) e * M.ev (fun q => 1 / du (t q)) e := by
  obtain ⟨v, hv, s1, s2⟩ := ht.1.1.profile
  have hmin := (levels_iff ht.1.1 hv s1).2.1 ht
  obtain ⟨h1, lam, mu, l1, l2, l3, l4, l5⟩ := equation_5_22_levels hU hdu hS hmin he0 (by
    filter_upwards [s1, hint] with q j1 j2; rw [j1]; exact j2)
  have a1 : M.ev (fun q => 1 / du (U.h (v q))) e = M.ev (fun q => 1 / du (t q)) e :=
    ev_congr (by filter_upwards [s2] with q j; rw [j]) e
  have a2 : M.ev (fun q => v q * (1 / du (U.h (v q)))) e =
      M.ev (fun q => U.u (t q) * (1 / du (t q))) e :=
    ev_congr (by filter_upwards [s1, s2] with q j j'; rw [j', j]) e
  rw [a1] at l4
  rw [a1, a2, ev_congr s1] at l5
  have l3' : ∀ᵐ q ∂M.m, 1 / du (t q) = mu + lam * (M.fe e q / M.f e q) := by
    filter_upwards [l3, s2] with q j1 j2; rw [← j1, j2]
  refine ⟨?_, lam, mu, l1, l2, l3', l4, ?_, l5, ?_⟩
  · rw [← h1, agent, ev_congr s1]
  · filter_upwards [l3'] with q j; rw [← l4, j]; ring
  · rw [← l5]; exact mul_pos l1 (M.dpsi_pos e ⟨he0, ht.1.2.1.2⟩)

/-- **The monotone likelihood ratio property (5.23)** at effort `e`, on the compact set of
outputs. -/
def MLRP (M : EffortModel) (e : ℝ) : Prop :=
  StrictMonoOn (fun q => M.fe e q / M.f e q) (Set.Icc M.a M.b)

/-- (5.23) in its differential form implies the property. -/
theorem mlrp_of_deriv {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (h : ∀ q ∈ Set.Ioo M.a M.b, 0 < deriv (fun q => M.fe e q / M.f e q) q) : M.MLRP e := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ (by rwa [interior_Icc])
  have h1 : ContinuousOn (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b) := by fun_prop
  have h2 : Set.MapsTo (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b)
      (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun q hq => ⟨he, hq⟩
  exact (M.fe_cont.comp h1 h2).div (M.f_cont.comp h1 h2) fun q hq => (M.f_pos e he q hq).ne'

/-- **Proposition 5.2** (Laffont-Martimort, p. 194). Under MLRP the solution of the relaxed problem
is strictly increasing in output, outside a null set. -/
theorem proposition_5_2 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {S t : ℝ → ℝ}
    (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) (hmlrp : M.MLRP e) :
    ∃ N : Set ℝ, M.m N = 0 ∧ (∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q') ∧
      ∀ q ∉ N, ∀ q' ∉ N, q < q' → U.u (t q) < U.u (t q') := by
  obtain ⟨-, lam, mu, l1, -, l3, -⟩ := equation_5_22 hU hdu hS ht he0 hint
  have hgood := l3.and (hint.and (ht.1.1.2.1.and (ae_of (M := M) fun q hq => hq)))
  refine ⟨{q | ¬ (1 / du (t q) = mu + lam * (M.fe e q / M.f e q) ∧
    U.u (t q) ∈ interior U.levels ∧ t q ∈ U.transfers ∧ q ∈ Set.Icc M.a M.b)}, hgood, ?_⟩
  have key : ∀ q q' : ℝ, (1 / du (t q) = mu + lam * (M.fe e q / M.f e q) ∧
      U.u (t q) ∈ interior U.levels ∧ t q ∈ U.transfers ∧ q ∈ Set.Icc M.a M.b) →
      (1 / du (t q') = mu + lam * (M.fe e q' / M.f e q') ∧
      U.u (t q') ∈ interior U.levels ∧ t q' ∈ U.transfers ∧ q' ∈ Set.Icc M.a M.b) → q < q' →
      U.u (t q) < U.u (t q') := by
    rintro q q' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hlt
    have h := Utility.inv_marginal_lt_iff hU hdu a2 b2
    rw [U.h_u _ a3, U.h_u _ b3, a1, b1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ l1] at h
    exact h.1 (hmlrp a4 b4 hlt)
  constructor <;> intro q hq q' hq' hlt <;> simp only [Set.mem_ofPred_eq, not_not] at hq hq'
  · exact (U.u_strictMono.lt_iff_lt hq.2.2.1 hq'.2.2.1).1 (key q q' hq hq' hlt)
  · exact key q q' hq hq' hlt

end EffortModel

end Incentives.MoralHazardConstraints
