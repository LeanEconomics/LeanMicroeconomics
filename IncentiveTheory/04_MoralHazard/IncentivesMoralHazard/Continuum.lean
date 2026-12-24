/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.FiniteRiskAversion
import IncentivesMoralHazard.Quadratic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A continuum of performances

Laffont and Martimort, Appendix 4.2 (pp. 181-182). Output has densities `f(·|0)`, `f(·|1)`. The
book's output lies in an interval; here the outcome space is any measure space, and
`Densities.ofInterval` gives the book's case. Contracts are measurable, with finite expected payment
and utilities.

* `Densities.IsCostMin` compares a contract with **all** incentive-feasible contracts;
  `continuum_change_of_variables` moves to utility levels.
* `continuum_sufficient`: the conditions (4.90) with complementary slackness are sufficient;
  `continuum_unique`: the optimal contract is unique almost everywhere.
* `appendix_4_2`: at an interior optimum both constraints bind and (4.90)-(4.92) hold almost
  everywhere, with `μ = E[1/u'(t)] > 0`, `λ ψ = cov(u(t), 1/u'(t))` and `λ > 0`; payments are
  ordered as the likelihood ratios. The multipliers are derived, not assumed.
* `appendix_4_2_instance`: a solved example with payments increasing in output.
-/

namespace Incentives.MoralHazard

open MeasureTheory

/-- The densities of the outcome without and with effort, with respect to a measure `m`; every
outcome is possible with effort. -/
structure Densities (Ω : Type*) [MeasurableSpace Ω] where
  /-- The reference measure. -/
  m : Measure Ω
  /-- The density without effort, `f(·|0)`. -/
  f0 : Ω → ℝ
  /-- The density with effort, `f(·|1)`. -/
  f1 : Ω → ℝ
  f0_meas : Measurable f0
  f1_meas : Measurable f1
  f0_nonneg : ∀ᵐ q ∂m, 0 ≤ f0 q
  f1_pos : ∀ᵐ q ∂m, 0 < f1 q
  f0_mass : ∫ q, f0 q ∂m = 1
  f1_mass : ∫ q, f1 q ∂m = 1

/-- The case of the book: output in the interval `[a, b]` with Lebesgue densities. -/
noncomputable def Densities.ofInterval (a b : ℝ) (f0 f1 : ℝ → ℝ) (h0 : Measurable f0)
    (h1 : Measurable f1) (n0 : ∀ q ∈ Set.Icc a b, 0 ≤ f0 q) (n1 : ∀ q ∈ Set.Icc a b, 0 < f1 q)
    (m0 : ∫ q in Set.Icc a b, f0 q = 1) (m1 : ∫ q in Set.Icc a b, f1 q = 1) : Densities ℝ where
  m := volume.restrict (Set.Icc a b)
  f0 := f0
  f1 := f1
  f0_meas := h0
  f1_meas := h1
  f0_nonneg := (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall n0)
  f1_pos := (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall n1)
  f0_mass := m0
  f1_mass := m1

theorem Utility.u_continuousOn (U : Utility) : ContinuousOn U.u U.transfers := by
  have h1 := U.levels_convex.ordConnected
  have h2 := U.transfers_convex.ordConnected
  let e : U.transfers ≃o U.levels :=
    { toFun := fun t => ⟨U.u t, U.u_mem t t.2⟩
      invFun := fun v => ⟨U.h v, U.h_mem v v.2⟩
      left_inv := fun t => Subtype.ext (U.h_u t t.2)
      right_inv := fun v => Subtype.ext (U.u_h v v.2)
      map_rel_iff' := fun {a b} => U.u_strictMono.le_iff_le a.2 b.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

/-- A function continuous on an interval has a measurable extension. -/
theorem exists_measurable_extension {L : Set ℝ} (hL : Convex ℝ L) {g : ℝ → ℝ}
    (hg : ContinuousOn g L) : ∃ g' : ℝ → ℝ, Measurable g' ∧ ∀ x ∈ L, g' x = g x := by
  classical
  exact ⟨L.piecewise g fun _ => 0, hg.measurable_piecewise continuousOn_const
    hL.ordConnected.measurableSet, fun x hx => Set.piecewise_eq_of_mem _ _ _ hx⟩

namespace Densities

variable {Ω : Type*} [MeasurableSpace Ω] {D : Densities Ω} {U : Utility} {U0 psi : ℝ}

/-- The likelihood ratio `(f(q|1) - f(q|0)) / f(q|1)`. -/
noncomputable def lr (D : Densities Ω) (q : Ω) : ℝ := (D.f1 q - D.f0 q) / D.f1 q

theorem f0_int (D : Densities Ω) : Integrable D.f0 D.m :=
  Integrable.of_integral_ne_zero (by rw [D.f0_mass]; exact one_ne_zero)

theorem f1_int (D : Densities Ω) : Integrable D.f1 D.m :=
  Integrable.of_integral_ne_zero (by rw [D.f1_mass]; exact one_ne_zero)

/-- **(4.88)-(4.89)** (p. 181): a contract that induces effort, with reservation utility `U0`. -/
def IncentiveFeasible (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (t : Ω → ℝ) : Prop :=
  Measurable t ∧ (∀ᵐ q ∂D.m, t q ∈ U.transfers) ∧
    Integrable (fun q => U.u (t q) * D.f0 q) D.m ∧ Integrable (fun q => U.u (t q) * D.f1 q) D.m ∧
    Integrable (fun q => t q * D.f1 q) D.m ∧
    ∫ q, U.u (t q) * D.f0 q ∂D.m ≤ ∫ q, U.u (t q) * D.f1 q ∂D.m - psi ∧
    U0 ≤ ∫ q, U.u (t q) * D.f1 q ∂D.m - psi

/-- An optimal contract: feasible, and with the least expected payment among **all** feasible
contracts (equivalently, with the greatest expected profit, whatever `S(q)`). -/
def IsCostMin (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (t : Ω → ℝ) : Prop :=
  D.IncentiveFeasible U U0 psi t ∧ ∀ s, D.IncentiveFeasible U U0 psi s →
    ∫ q, t q * D.f1 q ∂D.m ≤ ∫ q, s q * D.f1 q ∂D.m

/-- The constraints on a profile of utility levels. -/
def LevelFeasible (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (v : Ω → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ q ∂D.m, v q ∈ U.levels) ∧
    Integrable (fun q => v q * D.f0 q) D.m ∧ Integrable (fun q => v q * D.f1 q) D.m ∧
    Integrable (fun q => U.h (v q) * D.f1 q) D.m ∧
    ∫ q, v q * D.f0 q ∂D.m ≤ ∫ q, v q * D.f1 q ∂D.m - psi ∧ U0 ≤ ∫ q, v q * D.f1 q ∂D.m - psi

/-- An optimal profile of utility levels. -/
def IsLevelMin (D : Densities Ω) (U : Utility) (U0 psi : ℝ) (v : Ω → ℝ) : Prop :=
  D.LevelFeasible U U0 psi v ∧ ∀ w, D.LevelFeasible U U0 psi w →
    ∫ q, U.h (v q) * D.f1 q ∂D.m ≤ ∫ q, U.h (w q) * D.f1 q ∂D.m

/-- Feasibility of a contract, through a measurable version of its utility profile. -/
theorem feasible_iff {t v : Ω → ℝ} (ht : Measurable t) (hv : Measurable v)
    (htT : ∀ᵐ q ∂D.m, t q ∈ U.transfers) (h : ∀ᵐ q ∂D.m, v q = U.u (t q)) :
    (D.IncentiveFeasible U U0 psi t ↔ D.LevelFeasible U U0 psi v) ∧
      ∫ q, U.h (v q) * D.f1 q ∂D.m = ∫ q, t q * D.f1 q ∂D.m := by
  have hvL : ∀ᵐ q ∂D.m, v q ∈ U.levels := by
    filter_upwards [htT, h] with q h1 h2; rw [h2]; exact U.u_mem _ h1
  have e0 : (fun q => v q * D.f0 q) =ᵐ[D.m] fun q => U.u (t q) * D.f0 q := by
    filter_upwards [h] with q h1; rw [h1]
  have e1 : (fun q => v q * D.f1 q) =ᵐ[D.m] fun q => U.u (t q) * D.f1 q := by
    filter_upwards [h] with q h1; rw [h1]
  have e2 : (fun q => U.h (v q) * D.f1 q) =ᵐ[D.m] fun q => t q * D.f1 q := by
    filter_upwards [htT, h] with q h1 h2; rw [h2, U.h_u _ h1]
  refine ⟨?_, integral_congr_ae e2⟩
  unfold IncentiveFeasible LevelFeasible
  rw [integrable_congr e0, integrable_congr e1, integrable_congr e2, integral_congr_ae e0,
    integral_congr_ae e1]
  constructor
  · rintro ⟨-, -, h3⟩; exact ⟨hv, hvL, h3⟩
  · rintro ⟨-, -, h3⟩; exact ⟨ht, htT, h3⟩

/-- **The change of variables** `v = u(t)`, for a continuum of outcomes. -/
theorem continuum_change_of_variables {t v : Ω → ℝ} (ht : Measurable t) (hv : Measurable v)
    (htT : ∀ᵐ q ∂D.m, t q ∈ U.transfers) (h : ∀ᵐ q ∂D.m, v q = U.u (t q)) :
    D.IsCostMin U U0 psi t ↔ D.IsLevelMin U U0 psi v := by
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨k1, k2⟩ := feasible_iff (U0 := U0) (psi := psi) ht hv htT h
  unfold IsCostMin IsLevelMin
  rw [k1, k2]
  refine and_congr_right fun _ => ⟨fun hopt w hw => ?_, fun hopt s hs => ?_⟩
  · have hsT : ∀ᵐ q ∂D.m, hh (w q) ∈ U.transfers := by
      filter_upwards [hw.2.1] with q hq; rw [hhe _ hq]; exact U.h_mem _ hq
    have hsw : ∀ᵐ q ∂D.m, w q = U.u (hh (w q)) := by
      filter_upwards [hw.2.1] with q hq; rw [hhe _ hq, U.u_h _ hq]
    obtain ⟨j1, j2⟩ := feasible_iff (U0 := U0) (psi := psi) (hhm.comp hw.1) hw.1 hsT hsw
    rw [j2]; exact hopt _ (j1.2 hw)
  · have hsw : ∀ᵐ q ∂D.m, hu (s q) = U.u (s q) := by
      filter_upwards [hs.2.1] with q hq; exact hue _ hq
    obtain ⟨j1, j2⟩ := feasible_iff (U0 := U0) (psi := psi) hs.1 (hum.comp hs.1) hs.2.1 hsw
    rw [← j2]; exact hopt _ (j1.1 hs)

/-- `f(q|1) lr(q) = f(q|1) - f(q|0)`, almost everywhere. -/
theorem f1_mul_lr (D : Densities Ω) : ∀ᵐ q ∂D.m, D.lr q * D.f1 q = D.f1 q - D.f0 q := by
  filter_upwards [D.f1_pos] with q hq
  exact div_mul_cancel₀ _ hq.ne'

/-- **Sufficiency** (Appendix 4.2). A feasible profile, interior almost everywhere, that satisfies
(4.90) with nonnegative multipliers and complementary slackness is optimal among all feasible
profiles. -/
theorem continuum_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ}
    (hv : D.LevelFeasible U U0 psi v) (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hfoc : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q)
    (s1 : lam * (∫ q, v q * D.f1 q ∂D.m - ∫ q, v q * D.f0 q ∂D.m - psi) = 0)
    (s2 : mu * (∫ q, v q * D.f1 q ∂D.m - psi - U0) = 0) : D.IsLevelMin U U0 psi v := by
  refine ⟨hv, fun w hw => ?_⟩
  obtain ⟨-, -, v0, v1, vh, -, -⟩ := hv
  obtain ⟨-, wL, w0, w1, wh, wic, wpc⟩ := hw
  have hle : ∀ᵐ q ∂D.m, U.h (v q) * D.f1 q + ((mu + lam) * (w q * D.f1 q - v q * D.f1 q) -
      lam * (w q * D.f0 q - v q * D.f0 q)) ≤ U.h (w q) * D.f1 q := by
    filter_upwards [hint, wL, hfoc, D.f1_pos, D.f1_mul_lr] with q h1 h2 h3 h4 h5
    have h6 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (interior_subset h1) h2
      (U.hasDerivAt_h hdu h1).hasDerivWithinAt
    rw [h3] at h6
    have h7 := mul_le_mul_of_nonneg_right h6 h4.le
    have h8 : (U.h (v q) + (mu + lam * D.lr q) * (w q - v q)) * D.f1 q =
        U.h (v q) * D.f1 q + (mu * D.f1 q + lam * (D.lr q * D.f1 q)) * (w q - v q) := by ring
    rw [h8, h5] at h7
    linarith
  have i1 := (w1.sub v1).const_mul (mu + lam)
  have i2 := (w0.sub v0).const_mul lam
  have hI := integral_mono_ae (vh.add (i1.sub i2)) wh hle
  have e1 := integral_add vh (i1.sub i2)
  have e2 := integral_sub i1 i2
  have e3 := integral_sub w1 v1
  have e4 := integral_sub w0 v0
  simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at hI e1 e2 e3 e4
  rw [e1, e2, e3, e4] at hI
  have k1 := mul_nonneg hlam (sub_nonneg.2 wic)
  have k2 := mul_nonneg hmu (sub_nonneg.2 wpc)
  linarith

/-- A nonnegative integrable function that is not almost everywhere zero has a positive
integral. -/
theorem integral_pos_of_nonneg_ne {m : Measure Ω} {g : Ω → ℝ} (h0 : ∀ᵐ q ∂m, 0 ≤ g q)
    (hi : Integrable g m) (hne : ¬ ∀ᵐ q ∂m, g q = 0) : 0 < ∫ q, g q ∂m :=
  lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h =>
    hne ((integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h.symm)

/-- The utility `h` of a point between two levels is bounded by the values at these levels. -/
theorem abs_h_le {x y z : ℝ} (hx : x ∈ U.levels) (hz : z ∈ U.levels) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ U.levels ∧ |U.h y| ≤ max |U.h x| |U.h z| := by
  have hy := U.mem_of_between hx hz hxy hyz
  exact ⟨hy, abs_le_max_abs_abs ((U.h_le_iff hx hy).2 hxy) ((U.h_le_iff hy hz).2 hyz)⟩

/-- **Uniqueness**: with a strictly risk-averse agent two optimal profiles agree almost
everywhere. -/
theorem continuum_unique (hU : U.RiskAverse) {v w : Ω → ℝ} (hv : D.IsLevelMin U U0 psi v)
    (hw : D.IsLevelMin U U0 psi w) : ∀ᵐ q ∂D.m, v q = w q := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hcost := le_antisymm (hv.2 w hw.1) (hw.2 v hv.1)
  obtain ⟨⟨vm, vL, v0, v1, vh, vic, vpc⟩, vopt⟩ := hv
  obtain ⟨⟨wm, wL, w0, w1, wh, wic, wpc⟩, -⟩ := hw
  set x : Ω → ℝ := fun q => 1 / 2 * v q + 1 / 2 * w q with hx
  have xm : Measurable x := (vm.const_mul _).add (wm.const_mul _)
  have xL : ∀ᵐ q ∂D.m, x q ∈ U.levels := by
    filter_upwards [vL, wL] with q h1 h2
    exact U.levels_convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ f : Ω → ℝ, (fun q => x q * f q) =
      fun q => 1 / 2 * (v q * f q) + 1 / 2 * (w q * f q) := fun f => by
    funext q; simp only [hx]; ring
  have x0 : Integrable (fun q => x q * D.f0 q) D.m := by
    rw [e]; exact (v0.const_mul _).add (w0.const_mul _)
  have x1 : Integrable (fun q => x q * D.f1 q) D.m := by
    rw [e]; exact (v1.const_mul _).add (w1.const_mul _)
  have I0 : ∫ q, x q * D.f0 q ∂D.m =
      1 / 2 * ∫ q, v q * D.f0 q ∂D.m + 1 / 2 * ∫ q, w q * D.f0 q ∂D.m := by
    rw [e, integral_add (v0.const_mul _) (w0.const_mul _), integral_const_mul, integral_const_mul]
  have I1 : ∫ q, x q * D.f1 q ∂D.m =
      1 / 2 * ∫ q, v q * D.f1 q ∂D.m + 1 / 2 * ∫ q, w q * D.f1 q ∂D.m := by
    rw [e, integral_add (v1.const_mul _) (w1.const_mul _), integral_const_mul, integral_const_mul]
  have xh : Integrable (fun q => U.h (x q) * D.f1 q) D.m := by
    refine Integrable.mono' (vh.abs.add wh.abs) ?_ ?_
    · refine ((hhm.comp xm).mul D.f1_meas).aestronglyMeasurable.congr ?_
      filter_upwards [xL] with q hq
      simp only [Pi.mul_apply, Function.comp, hhe _ hq]
    · filter_upwards [vL, wL] with q h1 h2
      have hb : |U.h (x q)| ≤ max |U.h (v q)| |U.h (w q)| := by
        rcases le_total (v q) (w q) with h | h
        · exact (abs_h_le h1 h2 (by simp only [hx]; linarith) (by simp only [hx]; linarith)).2
        · rw [max_comm]
          exact (abs_h_le h2 h1 (by simp only [hx]; linarith) (by simp only [hx]; linarith)).2
      have hb' := hb.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have xf : D.LevelFeasible U U0 psi x :=
    ⟨xm, xL, x0, x1, xh, by rw [I0, I1]; linarith, by rw [I1]; linarith⟩
  have hopt := vopt x xf
  by_contra hne
  have i3 := (vh.const_mul (1 / 2)).add (wh.const_mul (1 / 2))
  have hpos := integral_pos_of_nonneg_ne (m := D.m)
    (g := fun q => (1 / 2 * (U.h (v q) * D.f1 q) + 1 / 2 * (U.h (w q) * D.f1 q)) -
      U.h (x q) * D.f1 q) ?_ (i3.sub xh) ?_
  · have e1 := integral_sub i3 xh
    have e2 := integral_add (vh.const_mul (1 / 2)) (wh.const_mul (1 / 2))
    simp only [Pi.add_apply, integral_const_mul] at e1 e2
    rw [e1, e2] at hpos
    linarith
  · filter_upwards [vL, wL, D.f1_pos] with q h1 h2 h3
    have := mul_le_mul_of_nonneg_right (U.h_convex.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) h3.le
    simp only [smul_eq_mul] at this
    simp only [hx]; linarith
  · intro hz
    apply hne
    filter_upwards [hz, vL, wL, D.f1_pos] with q h0 h1 h2 h3
    by_contra hvw
    have := mul_lt_mul_of_pos_right (hU.2 h1 h2 hvw (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) h3
    simp only [smul_eq_mul] at this
    simp only [hx] at h0; linarith

/-- The outcomes where the profile `v` can be moved by `1 / (n + 1)` in both directions, at a cost
of at most `n`. These sets increase to the set where `v` is interior. -/
def core (U : Utility) (v : Ω → ℝ) (n : ℕ) : Set Ω :=
  {q | v q + 1 / (n + 1 : ℝ) ∈ U.levels ∧ v q - 1 / (n + 1 : ℝ) ∈ U.levels ∧
    |U.h (v q + 1 / (n + 1 : ℝ))| ≤ n ∧ |U.h (v q - 1 / (n + 1 : ℝ))| ≤ n}

omit [MeasurableSpace Ω] in
theorem core_mono (v : Ω → ℝ) {n k : ℕ} (hnk : n ≤ k) : core U v n ⊆ core U v k := by
  rintro q ⟨h1, h2, h3, h4⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hc : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hd : 1 / (k + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := one_div_le_one_div_of_le hn (by linarith)
  have hk : 0 < 1 / (k + 1 : ℝ) := by positivity
  have hm := max_le h4 h3
  have a1 := abs_h_le (y := v q + 1 / (k + 1 : ℝ)) h2 h1 (by linarith) (by linarith)
  have a2 := abs_h_le (y := v q - 1 / (k + 1 : ℝ)) h2 h1 (by linarith) (by linarith)
  exact ⟨a1.1, a2.1, (a1.2.trans hm).trans hc, (a2.2.trans hm).trans hc⟩

omit [MeasurableSpace Ω] in
theorem core_exhausts {v : Ω → ℝ} {q : Ω} (hq : v q ∈ interior U.levels) :
    ∃ n, q ∈ core U v n := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior _ hq
  have hmem : ∀ y, |y - v q| < ε → y ∈ U.levels := fun y hy =>
    interior_subset (hb (by rwa [Metric.mem_ball, Real.dist_eq]))
  have e1 : v q + ε / 2 ∈ U.levels := hmem _ (by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have e2 : v q - ε / 2 ∈ U.levels := hmem _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (max (2 / ε) (max |U.h (v q - ε / 2)| |U.h (v q + ε / 2)|))
  have n1 := (le_max_left _ _).trans hn
  have n2 := (le_max_right _ _).trans hn
  have hd : 1 / (n + 1 : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 n1
    linarith
  have hk : 0 < 1 / (n + 1 : ℝ) := by positivity
  have a1 := abs_h_le (y := v q + 1 / (n + 1 : ℝ)) e2 e1 (by linarith) (by linarith)
  have a2 := abs_h_le (y := v q - 1 / (n + 1 : ℝ)) e2 e1 (by linarith) (by linarith)
  exact ⟨n, a1.1, a2.1, a1.2.trans n2, a2.2.trans n2⟩

theorem core_measurable {v : Ω → ℝ} (hv : Measurable v) (n : ℕ) : MeasurableSet (core U v n) := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hL := U.levels_convex.ordConnected.measurableSet
  have m1 : Measurable fun q => v q + 1 / (n + 1 : ℝ) := hv.add_const _
  have m2 : Measurable fun q => v q - 1 / (n + 1 : ℝ) := hv.sub_const _
  have e : core U v n = ((fun q => v q + 1 / (n + 1 : ℝ)) ⁻¹' U.levels ∩
      (fun q => v q - 1 / (n + 1 : ℝ)) ⁻¹' U.levels) ∩
      ({q | |hh (v q + 1 / (n + 1 : ℝ))| ≤ n} ∩ {q | |hh (v q - 1 / (n + 1 : ℝ))| ≤ n}) := by
    ext q
    simp only [core, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rw [hhe _ h1, hhe _ h2]; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rw [hhe _ h1] at h3
      rw [hhe _ h2] at h4
      exact ⟨h1, h2, h3, h4⟩
  rw [e]
  refine ((m1 hL).inter (m2 hL)).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (continuous_abs.measurable.comp (hhm.comp m1)) measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp (hhm.comp m2)) measurable_const

/-- The bounded variations of a profile that vanish outside one of the sets `core`. -/
def variations (U : Utility) (v : Ω → ℝ) : Submodule ℝ (Ω → ℝ) where
  carrier := {z | Measurable z ∧ ∃ (n : ℕ) (C : ℝ), (∀ q, |z q| ≤ C) ∧ ∀ q ∉ core U v n, z q = 0}
  zero_mem' := ⟨measurable_const, 0, 0, fun q => by simp, fun q _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, n, C, h1, h2⟩ ⟨hy, k, C', h3, h4⟩
    refine ⟨hx.add hy, max n k, C + C', fun q => ?_, fun q hq => ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (h1 q) (h3 q))
    · have a1 := h2 q fun h => hq (core_mono v (le_max_left n k) h)
      have a2 := h4 q fun h => hq (core_mono v (le_max_right n k) h)
      simp [a1, a2]
  smul_mem' := by
    rintro c x ⟨hx, n, C, h1, h2⟩
    refine ⟨hx.const_smul c, n, |c| * C, fun q => ?_, fun q hq => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 q) (abs_nonneg _)
    · simp [h2 q hq]

omit [MeasurableSpace Ω] in
/-- The interior points near a point of `core`: the utility `h` is bounded and has a bounded
derivative there. -/
theorem core_bounds {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ} {n : ℕ} {q : Ω}
    (hq : q ∈ core U v n) {y : ℝ} (hy : |y - v q| ≤ 1 / (n + 1 : ℝ) / 2) :
    y ∈ interior U.levels ∧ |U.h y| ≤ n ∧ HasDerivAt U.h (deriv U.h y) y ∧
      |deriv U.h y| ≤ 4 * n * (n + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hk : 0 < 1 / (n + 1 : ℝ) := by positivity
  set δ := 1 / (n + 1 : ℝ) with hδ
  obtain ⟨l1, l2⟩ := abs_le.1 hy
  have hyint : y ∈ interior U.levels := by
    refine interior_maximal (s := U.levels) (t := Set.Ioo (v q - δ) (v q + δ)) (fun x hx => ?_)
      isOpen_Ioo ⟨by linarith, by linarith⟩
    exact U.mem_of_between h2 h1 hx.1.le hx.2.le
  have hb := (abs_h_le (y := y) h2 h1 (by linarith) (by linarith)).2.trans (max_le h4 h3)
  have hd := U.hasDerivAt_h hdu hyint
  have hpos := Utility.inv_marginal_pos hdu hyint
  rw [hd.deriv]
  refine ⟨hyint, hb, hd, ?_⟩
  rw [abs_of_pos hpos]
  have t := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (interior_subset hyint) h1
    hd.hasDerivWithinAt
  have t2 : 1 / du (U.h y) * (δ / 2) ≤ 1 / du (U.h y) * (v q + δ - y) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have t3 : 1 / du (U.h y) * (δ / 2) ≤ 2 * n := by
    linarith [(abs_le.1 h3).2, (abs_le.1 hb).1]
  have t4 : δ * (n + 1 : ℝ) = 1 := by rw [hδ]; field_simp
  have t5 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ 2 * (n + 1))
  have t6 : 1 / du (U.h y) * (δ / 2) * (2 * (n + 1 : ℝ)) =
      1 / du (U.h y) * (δ * (n + 1 : ℝ)) := by ring
  rw [t6, t4, mul_one] at t5
  linarith

/-- A bounded measurable function times an integrable one is integrable. -/
theorem bounded_mul_int {m : Measure Ω} {z f : Ω → ℝ} {C : ℝ} (hz : Measurable z)
    (hC : ∀ q, |z q| ≤ C) (hf : Integrable f m) : Integrable (fun q => z q * f q) m := by
  refine Integrable.mono' (hf.abs.const_mul C) (hz.aestronglyMeasurable.mul hf.1)
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC q) (abs_nonneg _)

/-- **The first-order condition in the direction of a variation.** The expected payment has
derivative `∫ h'(v) z f(·|1)` along `z`, and this vanishes at an optimum if, for each constraint,
`z` leaves it unchanged or the constraint is slack. -/
theorem variation_foc {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : Ω → ℝ}
    (hv : D.IsLevelMin U U0 psi v) {z : Ω → ℝ} (hz : z ∈ variations U v) :
    Integrable (fun q => deriv U.h (v q) * z q * D.f1 q) D.m ∧
    ((∫ q, z q * D.f1 q ∂D.m = 0 ∨ U0 < ∫ q, v q * D.f1 q ∂D.m - psi) →
    (∫ q, z q * D.f0 q ∂D.m = ∫ q, z q * D.f1 q ∂D.m ∨
      ∫ q, v q * D.f0 q ∂D.m < ∫ q, v q * D.f1 q ∂D.m - psi) →
    ∫ q, deriv U.h (v q) * z q * D.f1 q ∂D.m = 0) := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨zm, n, C, hC, hsupp⟩ := hz
  obtain ⟨⟨vm, vL, v0, v1, vh, vic, vpc⟩, vopt⟩ := hv
  set K := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hCK : ∀ q, |z q| ≤ K := fun q => by linarith [hC q, le_abs_self C]
  have hδ : 0 < 1 / (n + 1 : ℝ) := by positivity
  set ε := 1 / (n + 1 : ℝ) / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ x : ℝ, |x| < ε → ∀ q, |v q + x * z q - v q| ≤ 1 / (n + 1 : ℝ) / 2 := by
    intro x hx q
    rw [add_sub_cancel_left, abs_mul]
    calc |x| * |z q| ≤ ε * K := mul_le_mul hx.le (hCK q) (abs_nonneg _) hε0.le
      _ = 1 / (n + 1 : ℝ) / 2 := by rw [hε]; field_simp
  have hs : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ hε0
  have hball : ∀ x ∈ Metric.ball (0 : ℝ) ε, |x| < ε := fun x hx => by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  -- the moved profile
  have mL : ∀ x : ℝ, |x| < ε → ∀ᵐ q ∂D.m, v q + x * z q ∈ U.levels := by
    intro x hx
    filter_upwards [vL] with q hq
    by_cases hc : q ∈ core U v n
    · exact interior_subset (core_bounds hdu hc (hsmall x hx q)).1
    · rw [hsupp q hc, mul_zero, add_zero]; exact hq
  have mm : ∀ x : ℝ, Measurable fun q => v q + x * z q := fun x => vm.add (zm.const_mul x)
  have mhm : ∀ x : ℝ, |x| < ε →
      AEStronglyMeasurable (fun q => U.h (v q + x * z q) * D.f1 q) D.m := by
    intro x hx
    refine ((hhm.comp (mm x)).mul D.f1_meas).aestronglyMeasurable.congr ?_
    filter_upwards [mL x hx] with q hq
    simp only [Pi.mul_apply, Function.comp, hhe _ hq]
  have mh : ∀ x : ℝ, |x| < ε → Integrable (fun q => U.h (v q + x * z q) * D.f1 q) D.m := by
    intro x hx
    refine Integrable.mono' ((D.f1_int.abs.const_mul (n : ℝ)).add vh.abs) (mhm x hx)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply, abs_mul]
    by_cases hc : q ∈ core U v n
    · have := mul_le_mul_of_nonneg_right (core_bounds hdu hc (hsmall x hx q)).2.1
        (abs_nonneg (D.f1 q))
      have h2 : 0 ≤ |U.h (v q)| * |D.f1 q| := by positivity
      linarith
    · rw [hsupp q hc, mul_zero, add_zero]
      have h2 : 0 ≤ (n : ℝ) * |D.f1 q| := by positivity
      linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.m) (x₀ := (0 : ℝ))
    (F := fun x q => U.h (v q + x * z q) * D.f1 q)
    (F' := fun x q => deriv U.h (v q + x * z q) * z q * D.f1 q)
    (bound := fun q => 4 * n * (n + 1) * K * |D.f1 q|) hs
    (by filter_upwards [hs] with x hx using mhm x (hball x hx))
    (mh 0 (by simpa using hε0))
    ((((measurable_deriv U.h).comp (mm 0)).mul zm).mul D.f1_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hc : q ∈ core U v n
      · exact mul_le_mul (core_bounds hdu hc (hsmall x (hball x hx) q)).2.2.2 (hCK q)
          (abs_nonneg _) (by positivity)
      · rw [hsupp q hc, abs_zero, mul_zero]; positivity)
    (D.f1_int.abs.const_mul _)
    (Filter.Eventually.of_forall fun q x hx => by
      by_cases hc : q ∈ core U v n
      · have h1 := (core_bounds hdu hc (hsmall x (hball x hx) q)).2.2.1
        have h2 : HasDerivAt (fun x : ℝ => v q + x * z q) (z q) x := by
          simpa using ((hasDerivAt_id' x).mul_const (z q)).const_add (v q)
        exact (h1.comp x h2).mul_const _
      · simp only [hsupp q hc, mul_zero, add_zero, zero_mul]
        exact hasDerivAt_const _ _)
  simp only [zero_mul, add_zero] at key
  refine ⟨key.1, fun c1 c2 => ?_⟩
  have z0 := bounded_mul_int zm hC D.f0_int
  have z1 := bounded_mul_int zm hC D.f1_int
  have hlin : ∀ (f : Ω → ℝ) (x : ℝ), Integrable (fun q => v q * f q) D.m →
      Integrable (fun q => z q * f q) D.m →
      Integrable (fun q => (v q + x * z q) * f q) D.m ∧ ∫ q, (v q + x * z q) * f q ∂D.m =
        ∫ q, v q * f q ∂D.m + x * ∫ q, z q * f q ∂D.m := by
    intro f x i1 i2
    have e : (fun q => (v q + x * z q) * f q) = fun q => v q * f q + x * (z q * f q) := by
      funext q; ring
    rw [e]
    exact ⟨i1.add (i2.const_mul x), by rw [integral_add i1 (i2.const_mul x), integral_const_mul]⟩
  set A := ∫ q, z q * D.f1 q ∂D.m
  set A0 := ∫ q, z q * D.f0 q ∂D.m
  have ev1 : ∀ᶠ x : ℝ in nhds 0, U0 ≤ ∫ q, v q * D.f1 q ∂D.m + x * A - psi := by
    rcases c1 with h | h
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [h, mul_zero, add_zero]; exact vpc
    · have hc : Filter.Tendsto (fun x : ℝ => ∫ q, v q * D.f1 q ∂D.m + x * A - psi) (nhds 0)
          (nhds (∫ q, v q * D.f1 q ∂D.m + 0 * A - psi)) :=
        Continuous.tendsto (by fun_prop) _
      rw [zero_mul, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds h)).mono fun x hx => hx.le
  have ev2 : ∀ᶠ x : ℝ in nhds 0, ∫ q, v q * D.f0 q ∂D.m + x * A0 ≤
      ∫ q, v q * D.f1 q ∂D.m + x * A - psi := by
    rcases c2 with h | h
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [h]; linarith
    · have hc : Filter.Tendsto (fun x : ℝ => ∫ q, v q * D.f1 q ∂D.m + x * A - psi -
          (∫ q, v q * D.f0 q ∂D.m + x * A0)) (nhds 0) (nhds (∫ q, v q * D.f1 q ∂D.m + 0 * A -
          psi - (∫ q, v q * D.f0 q ∂D.m + 0 * A0))) := Continuous.tendsto (by fun_prop) _
      rw [zero_mul, zero_mul, add_zero, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds (sub_pos.2 h))).mono fun x hx => by linarith
  have hmin : IsLocalMin (fun x : ℝ => ∫ q, U.h (v q + x * z q) * D.f1 q ∂D.m) 0 := by
    filter_upwards [ev1, ev2, hs] with x h1 h2 h3
    have hx := hball x h3
    obtain ⟨j0, k0⟩ := hlin D.f0 x v0 z0
    obtain ⟨j1, k1⟩ := hlin D.f1 x v1 z1
    have := vopt (fun q => v q + x * z q)
      ⟨mm x, mL x hx, j0, j1, mh x hx, by rw [k0, k1]; exact h2, by rw [k1]; exact h1⟩
    simpa using this
  exact hmin.hasDerivAt_eq_zero key.2

/-- **From variations to an equation at almost every outcome.** -/
theorem ae_of_variations {v : Ω → ℝ} (hvm : Measurable v)
    (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) {G : Ω → ℝ} (hG : Measurable G)
    (hi : ∀ z ∈ variations U v, Integrable (fun q => z q * G q) D.m)
    (h : ∀ z ∈ variations U v, ∫ q, z q * G q ∂D.m = 0) : ∀ᵐ q ∂D.m, G q = 0 := by
  classical
  have hn : ∀ n : ℕ, ∀ᵐ q ∂D.m, q ∈ core U v n → G q = 0 := by
    intro n
    set z : Ω → ℝ := fun q => if q ∈ core U v n then (if 0 ≤ G q then 1 else -1) else 0 with hz
    have hzm : Measurable z := Measurable.ite (core_measurable hvm n)
      (Measurable.ite (measurableSet_le measurable_const hG) measurable_const measurable_const)
      measurable_const
    have hzv : z ∈ variations U v := by
      refine ⟨hzm, n, 1, fun q => ?_, fun q hq => by simp only [hz, hq, ite_false]⟩
      simp only [hz]; split_ifs <;> simp
    have hnn : ∀ q, 0 ≤ z q * G q := fun q => by
      simp only [hz]
      split_ifs with h1 h2
      · rw [one_mul]; exact h2
      · linarith
      · rw [zero_mul]
    have := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnn) (hi z hzv)).1
      (h z hzv)
    filter_upwards [this] with q hq hc
    simp only [hz, hc, ite_true, Pi.zero_apply] at hq
    split_ifs at hq <;> linarith
  filter_upwards [ae_all_iff.2 hn, hint] with q h1 h2
  obtain ⟨n, hq⟩ := core_exhausts h2
  exact h1 n hq

/-- The expectation functionals on variations. -/
theorem variations_linear {v g : Ω → ℝ}
    (hi : ∀ z ∈ variations U v, Integrable (fun q => z q * g q) D.m) :
    ∃ L : variations U v →ₗ[ℝ] ℝ, ∀ z, L z = ∫ q, (z : Ω → ℝ) q * g q ∂D.m := by
  refine ⟨{ toFun := fun z => ∫ q, (z : Ω → ℝ) q * g q ∂D.m
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, fun z => rfl⟩
  · rw [← integral_add (hi x x.2) (hi y y.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Submodule.coe_add, Pi.add_apply]; ring
  · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem ae_m_neBot (D : Densities Ω) : (ae D.m).NeBot := by
  refine ae_neBot.2 fun h => ?_
  have := D.f1_mass
  rw [h, integral_zero_measure] at this
  exact zero_ne_one this

/-- A profile that induces effort is not almost everywhere constant. -/
theorem LevelFeasible.not_ae_const (hpsi : 0 < psi) {v : Ω → ℝ} (hv : D.LevelFeasible U U0 psi v)
    (x : ℝ) : ¬ ∀ᵐ q ∂D.m, v q = x := by
  intro h
  have e : ∀ f : Ω → ℝ, ∫ q, f q ∂D.m = 1 → ∫ q, v q * f q ∂D.m = x := by
    intro f hf
    have : (fun q => v q * f q) =ᵐ[D.m] fun q => x * f q := by
      filter_upwards [h] with q hq; rw [hq]
    rw [integral_congr_ae this, integral_const_mul, hf, mul_one]
  have := hv.2.2.2.2.2.1
  rw [e _ D.f0_mass, e _ D.f1_mass] at this
  linarith

/-- The mean of a profile with interior levels is an interior level. -/
theorem mean_mem_interior {v : Ω → ℝ} (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels)
    (hi : Integrable (fun q => v q * D.f1 q) D.m) :
    ∫ q, v q * D.f1 q ∂D.m ∈ interior U.levels := by
  have hne := D.ae_m_neBot
  set x := ∫ q, v q * D.f1 q ∂D.m with hx
  have hzero : ∫ q, (v q * D.f1 q - x * D.f1 q) ∂D.m = 0 := by
    rw [integral_sub hi (D.f1_int.const_mul x), integral_const_mul, D.f1_mass, mul_one, ← hx,
      sub_self]
  have hint' := hi.sub (D.f1_int.const_mul x)
  by_contra hcon
  have hord := U.levels_convex.interior.ordConnected
  obtain ⟨q0, hq0⟩ := hint.exists
  rcases lt_trichotomy (v q0) x with h0 | h0 | h0
  · have hall : ∀ᵐ q ∂D.m, 0 < x * D.f1 q - v q * D.f1 q := by
      filter_upwards [hint, D.f1_pos] with q h1 h2
      have : v q < x := by
        by_contra h; exact hcon (hord.out hq0 h1 ⟨h0.le, not_lt.1 h⟩)
      rw [← sub_mul]; exact mul_pos (sub_pos.2 this) h2
    have hp := integral_pos_of_nonneg_ne (hall.mono fun _ h => h.le)
      ((D.f1_int.const_mul x).sub hi) fun h => by
        obtain ⟨q, h1, h2⟩ := (h.and hall).exists
        exact h2.ne' h1
    rw [integral_sub (D.f1_int.const_mul x) hi] at hp
    rw [integral_sub hi (D.f1_int.const_mul x)] at hzero
    linarith
  · exact hcon (h0 ▸ hq0)
  · have hall : ∀ᵐ q ∂D.m, 0 < v q * D.f1 q - x * D.f1 q := by
      filter_upwards [hint, D.f1_pos] with q h1 h2
      have : x < v q := by
        by_contra h; exact hcon (hord.out h1 hq0 ⟨not_lt.1 h, h0.le⟩)
      rw [← sub_mul]; exact mul_pos (sub_pos.2 this) h2
    have hp := integral_pos_of_nonneg_ne (hall.mono fun _ h => h.le) hint' fun h => by
      obtain ⟨q, h1, h2⟩ := (h.and hall).exists
      exact h2.ne' h1
    linarith

/-- **The necessary conditions of Appendix 4.2** (pp. 181-182), in utility levels. At an optimal
profile that is interior almost everywhere, both constraints bind, and there are multipliers
`λ > 0`, `μ > 0` with (4.90) almost everywhere, `μ = E[1/u'(t)]` (4.91) and
`λ ψ = cov(u(t), 1/u'(t))`. -/
theorem continuum_foc (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hpsi : 0 < psi)
    {v : Ω → ℝ} (hv : D.IsLevelMin U U0 psi v) (hint : ∀ᵐ q ∂D.m, v q ∈ interior U.levels) :
    ∫ q, v q * D.f0 q ∂D.m = ∫ q, v q * D.f1 q ∂D.m - psi ∧
    ∫ q, v q * D.f1 q ∂D.m - psi = U0 ∧
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q) ∧
      Integrable (fun q => 1 / du (U.h (v q)) * D.f1 q) D.m ∧
      mu = ∫ q, 1 / du (U.h (v q)) * D.f1 q ∂D.m ∧
      lam * psi = ∫ q, v q * (1 / du (U.h (v q))) * D.f1 q ∂D.m -
        (∫ q, v q * D.f1 q ∂D.m) * ∫ q, 1 / du (U.h (v q)) * D.f1 q ∂D.m := by
  have hne := D.ae_m_neBot
  have hfeas := hv.1
  obtain ⟨vm, -, v0, v1, -, vic, vpc⟩ := hv.1
  set k : Ω → ℝ := fun q => deriv U.h (v q) with hk
  have hkm : Measurable k := (measurable_deriv U.h).comp vm
  have hkd : ∀ᵐ q ∂D.m, k q = 1 / du (U.h (v q)) := by
    filter_upwards [hint] with q hq; exact (U.hasDerivAt_h hdu hq).deriv
  have bz : ∀ {f : Ω → ℝ}, Integrable f D.m → ∀ z ∈ variations U v,
      Integrable (fun q => z q * f q) D.m := by
    rintro f hf z ⟨hz, n, C, hC, -⟩; exact bounded_mul_int hz hC hf
  have ek : ∀ z : Ω → ℝ, (fun q => deriv U.h (v q) * z q * D.f1 q) =
      fun q => z q * (k q * D.f1 q) := fun z => by funext q; simp only [hk]; ring
  have iK : ∀ z ∈ variations U v, Integrable (fun q => z q * (k q * D.f1 q)) D.m := by
    intro z hz; rw [← ek]; exact (variation_foc hdu hv hz).1
  have iB : ∀ z ∈ variations U v, Integrable (fun q => z q * (D.f1 q - D.f0 q)) D.m :=
    bz (D.f1_int.sub D.f0_int)
  obtain ⟨LK, hLK⟩ := variations_linear iK
  obtain ⟨LA, hLA⟩ := variations_linear (D := D) (U := U) (v := v) (bz D.f1_int)
  obtain ⟨LB, hLB⟩ := variations_linear iB
  have hBsplit : ∀ z : variations U v, LB z = 0 →
      ∫ q, (z : Ω → ℝ) q * D.f0 q ∂D.m = ∫ q, (z : Ω → ℝ) q * D.f1 q ∂D.m := by
    intro z hz
    rw [hLB] at hz
    have e : (fun q => (z : Ω → ℝ) q * (D.f1 q - D.f0 q)) =
        fun q => (z : Ω → ℝ) q * D.f1 q - (z : Ω → ℝ) q * D.f0 q := by funext q; ring
    rw [e, integral_sub (bz D.f1_int z z.2) (bz D.f0_int z z.2)] at hz
    linarith
  -- multipliers give (4.90)
  have repr : ∀ a b : ℝ, (∀ z, LK z = a * LA z + b * LB z) →
      ∀ᵐ q ∂D.m, k q * D.f1 q = a * D.f1 q + b * (D.f1 q - D.f0 q) := by
    intro a b hab
    have e : ∀ z : Ω → ℝ, (fun q => z q * (k q * D.f1 q - a * D.f1 q - b * (D.f1 q - D.f0 q))) =
        fun q => z q * (k q * D.f1 q) - a * (z q * D.f1 q) - b * (z q * (D.f1 q - D.f0 q)) :=
      fun z => by funext q; ring
    have := ae_of_variations (D := D) (U := U) vm hint
      (G := fun q => k q * D.f1 q - a * D.f1 q - b * (D.f1 q - D.f0 q))
      (((hkm.mul D.f1_meas).sub (D.f1_meas.const_mul a)).sub
        ((D.f1_meas.sub D.f0_meas).const_mul b))
      (fun z hz => by
        rw [e]; exact ((iK z hz).sub ((bz D.f1_int z hz).const_mul a)).sub ((iB z hz).const_mul b))
      (fun z hz => by
        have h1 := hab ⟨z, hz⟩
        rw [hLK, hLA, hLB] at h1
        have i1 := (iK z hz).sub ((bz D.f1_int z hz).const_mul a)
        have e1 := integral_sub i1 ((iB z hz).const_mul b)
        have e2 := integral_sub (iK z hz) ((bz D.f1_int z hz).const_mul a)
        simp only [Pi.sub_apply, integral_const_mul] at e1 e2
        rw [e, e1, e2]
        simp only at h1
        linarith)
    filter_upwards [this] with q hq
    linarith
  have hkpos : ∀ᵐ q ∂D.m, 0 < k q * D.f1 q := by
    filter_upwards [hkd, hint, D.f1_pos] with q h1 h2 h3
    rw [h1]; exact mul_pos (Utility.inv_marginal_pos hdu h2) h3
  have hBmass : ∫ q, (D.f1 q - D.f0 q) ∂D.m = 0 := by
    rw [integral_sub D.f1_int D.f0_int, D.f0_mass, D.f1_mass, sub_self]
  -- the incentive constraint binds
  have hic : ∫ q, v q * D.f0 q ∂D.m = ∫ q, v q * D.f1 q ∂D.m - psi := by
    by_contra hslack
    have hslack := lt_of_le_of_ne vic hslack
    obtain ⟨a, b, hab⟩ := exists_multipliers LK LA LA fun z h1 _ => by
      rw [hLK, ← ek]
      exact (variation_foc hdu hv z.2).2 (Or.inl (by rw [← hLA]; exact h1)) (Or.inr hslack)
    have h1 := repr (a + b) 0 fun z => by rw [hab]; ring
    have h2 : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = a + b := by
      filter_upwards [h1, hkd, D.f1_pos] with q j1 j2 j3
      rw [← j2]; exact mul_right_cancel₀ j3.ne' (by linarith)
    obtain ⟨q0, h3, h4⟩ := (h2.and hint).exists
    refine hfeas.not_ae_const hpsi (v q0) ?_
    filter_upwards [h2, hint] with q j1 j2
    exact (Utility.inv_marginal_eq_iff hU hdu j2 h4).1 (j1.trans h3.symm)
  -- the participation constraint binds
  have hpc : ∫ q, v q * D.f1 q ∂D.m - psi = U0 := by
    by_contra hslack
    have hslack := lt_of_le_of_ne vpc (Ne.symm hslack)
    obtain ⟨a, b, hab⟩ := exists_multipliers LK LB LB fun z h1 _ => by
      rw [hLK, ← ek]
      exact (variation_foc hdu hv z.2).2 (Or.inr hslack) (Or.inl (hBsplit z h1))
    have h1 := repr 0 (a + b) fun z => by rw [hab]; ring
    have h2 : (fun q => k q * D.f1 q) =ᵐ[D.m] fun q => (a + b) * (D.f1 q - D.f0 q) := by
      filter_upwards [h1] with q j; rw [j]; ring
    have h3 : 0 < ∫ q, k q * D.f1 q ∂D.m := by
      refine integral_pos_of_nonneg_ne (hkpos.mono fun _ h => h.le)
        (((D.f1_int.sub D.f0_int).const_mul (a + b)).congr h2.symm) fun h => ?_
      obtain ⟨q, j1, j2⟩ := (h.and hkpos).exists
      exact j2.ne' j1
    rw [integral_congr_ae h2, integral_const_mul, hBmass, mul_zero] at h3
    exact lt_irrefl _ h3
  refine ⟨hic, hpc, ?_⟩
  obtain ⟨mu, lam, hml⟩ := exists_multipliers LK LA LB fun z h1 h2 => by
    rw [hLK, ← ek]
    exact (variation_foc hdu hv z.2).2 (Or.inl (by rw [← hLA]; exact h1))
      (Or.inl (hBsplit z h2))
  have hrep := repr mu lam hml
  have iKf : Integrable (fun q => k q * D.f1 q) D.m :=
    ((D.f1_int.const_mul mu).add ((D.f1_int.sub D.f0_int).const_mul lam)).congr
      (by filter_upwards [hrep] with q j; rw [j]; rfl)
  have hKe : (fun q => 1 / du (U.h (v q)) * D.f1 q) =ᵐ[D.m] fun q => k q * D.f1 q := by
    filter_upwards [hkd] with q j; rw [j]
  have hKv : (fun q => v q * (1 / du (U.h (v q))) * D.f1 q) =ᵐ[D.m]
      fun q => (mu + lam) * (v q * D.f1 q) - lam * (v q * D.f0 q) := by
    filter_upwards [hkd, hrep] with q j1 j2
    rw [← j1, mul_assoc, j2]; ring
  have hmu : mu = ∫ q, k q * D.f1 q ∂D.m := by
    have iD : Integrable (fun q => D.f1 q - D.f0 q) D.m := D.f1_int.sub D.f0_int
    rw [integral_congr_ae hrep, integral_add (D.f1_int.const_mul mu) (iD.const_mul lam),
      integral_const_mul, integral_const_mul, hBmass,
      D.f1_mass]
    ring
  have hmupos : 0 < mu := by
    rw [hmu]
    refine integral_pos_of_nonneg_ne (hkpos.mono fun _ h => h.le) iKf fun h => ?_
    obtain ⟨q, j1, j2⟩ := (h.and hkpos).exists
    exact j2.ne' j1
  have hfoc : ∀ᵐ q ∂D.m, 1 / du (U.h (v q)) = mu + lam * D.lr q := by
    filter_upwards [hkd, hrep, D.f1_pos, D.f1_mul_lr] with q j1 j2 j3 j4
    rw [← j1]
    refine mul_right_cancel₀ j3.ne' ?_
    rw [j2, ← j4]; ring
  set x := ∫ q, v q * D.f1 q ∂D.m with hx
  have iv := ((v1.const_mul (mu + lam)).sub (v0.const_mul lam))
  have hcov : ∫ q, v q * (1 / du (U.h (v q))) * D.f1 q ∂D.m = mu * x + lam * psi := by
    rw [integral_congr_ae hKv, integral_sub (v1.const_mul _) (v0.const_mul _), integral_const_mul,
      integral_const_mul, hic, ← hx]
    ring
  refine ⟨lam, mu, ?_, hmupos, hfoc, iKf.congr hKe.symm, by rw [integral_congr_ae hKe, ← hmu], ?_⟩
  · -- the covariance is positive
    have hxi : x ∈ interior U.levels := mean_mem_interior hint v1
    set c := 1 / du (U.h x) with hc
    have hfun : (fun q => (1 / du (U.h (v q)) - c) * (v q - x) * D.f1 q) =ᵐ[D.m]
        fun q => ((mu + lam) * (v q * D.f1 q) - lam * (v q * D.f0 q)) - x * (k q * D.f1 q) -
          (c * (v q * D.f1 q) - c * x * D.f1 q) := by
      filter_upwards [hkd, hKv] with q j1 j2
      rw [← j2, ← j1]; ring
    have i2 := (iv.sub (iKf.const_mul x))
    have i3 := ((v1.const_mul c).sub (D.f1_int.const_mul (c * x)))
    have hpos : 0 < ∫ q, (1 / du (U.h (v q)) - c) * (v q - x) * D.f1 q ∂D.m := by
      have hp : ∀ᵐ q ∂D.m, 0 ≤ (1 / du (U.h (v q)) - c) * (v q - x) ∧
          (v q ≠ x → 0 < (1 / du (U.h (v q)) - c) * (v q - x)) := by
        filter_upwards [hint] with q j
        rcases lt_trichotomy (v q) x with h | h | h
        · have := mul_pos_of_neg_of_neg
            (sub_neg.2 (Utility.inv_marginal_lt hU hdu j hxi h)) (sub_neg.2 h)
          exact ⟨this.le, fun _ => this⟩
        · rw [h]; simp
        · have := mul_pos (sub_pos.2 (Utility.inv_marginal_lt hU hdu hxi j h)) (sub_pos.2 h)
          exact ⟨this.le, fun _ => this⟩
      refine integral_pos_of_nonneg_ne ?_ ((i2.sub i3).congr hfun.symm) fun h => ?_
      · filter_upwards [hp, D.f1_pos] with q j1 j2 using mul_nonneg j1.1 j2.le
      · refine hfeas.not_ae_const hpsi x ?_
        filter_upwards [h, hp, D.f1_pos] with q j1 j2 j3
        by_contra hvx
        exact (mul_pos (j2.2 hvx) j3).ne' j1
    have e1 := integral_sub i2 i3
    have e2 := integral_sub iv (iKf.const_mul x)
    have e3 := integral_sub (v1.const_mul (mu + lam)) (v0.const_mul lam)
    have e4 := integral_sub (v1.const_mul c) (D.f1_int.const_mul (c * x))
    simp only [Pi.sub_apply, integral_const_mul] at e1 e2 e3 e4
    rw [integral_congr_ae hfun, e1, e2, e3, e4, ← hmu, D.f1_mass, hic, ← hx] at hpos
    have : 0 < lam * psi := by linarith
    exact (mul_pos_iff_of_pos_right hpsi).1 this
  · rw [hcov, integral_congr_ae hKe, ← hmu]; ring

/-- **Appendix 4.2** (Laffont-Martimort, pp. 181-182). Let `t` be an optimal contract, among all
measurable contracts that satisfy (4.88)-(4.89), for a strictly risk-averse agent with
differentiable utility, and let `t(q)` be an interior transfer for almost every `q`. Then both
constraints bind and there are `λ > 0`, `μ > 0` such that, for almost every `q`, (4.90)
`1 / u'(t(q)) = μ + λ (f(q|1) - f(q|0)) / f(q|1)` and (4.92) hold; `μ = E[1/u'(t)]` (4.91); and
`λ ψ = cov(u(t), 1/u'(t))`. Outside a null set, payments are ordered as the likelihood ratios. -/
theorem appendix_4_2 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hpsi : 0 < psi)
    {t : Ω → ℝ} (ht : D.IsCostMin U U0 psi t)
    (hint : ∀ᵐ q ∂D.m, U.u (t q) ∈ interior U.levels) :
    let E1 : (Ω → ℝ) → ℝ := fun x => ∫ q, x q * D.f1 q ∂D.m
    ∫ q, U.u (t q) * D.f0 q ∂D.m = E1 (fun q => U.u (t q)) - psi ∧
    E1 (fun q => U.u (t q)) - psi = U0 ∧
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂D.m, 1 / du (t q) = mu + lam * D.lr q) ∧
      mu = E1 (fun q => 1 / du (t q)) ∧
      (∀ᵐ q ∂D.m, lam * (D.f1 q - D.f0 q) * U.u (t q) =
        D.f1 q * U.u (t q) * (1 / du (t q) - E1 fun q => 1 / du (t q))) ∧
      lam * psi = E1 (fun q => U.u (t q) * (1 / du (t q))) -
        E1 (fun q => U.u (t q)) * E1 (fun q => 1 / du (t q)) ∧
      ∃ N : Set Ω, D.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, (t q < t q' ↔ D.lr q < D.lr q') := by
  intro E1
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  have htT := ht.1.2.1
  have hvt : ∀ᵐ q ∂D.m, hu (t q) = U.u (t q) := by
    filter_upwards [htT] with q hq; exact hue _ hq
  have hmin := (continuum_change_of_variables ht.1.1 (hum.comp ht.1.1) htT hvt).1 ht
  obtain ⟨h1, h2, lam, mu, l1, l2, l3, -, l5, l6⟩ := continuum_foc hU hdu hpsi hmin (by
    filter_upwards [hvt, hint] with q j1 j2
    simp only [Function.comp, j1]; exact j2)
  have ed : ∀ᵐ q ∂D.m, U.h (hu (t q)) = t q := by
    filter_upwards [hvt, htT] with q j1 j2; rw [j1, U.h_u _ j2]
  have c0 : ∫ q, (hu ∘ t) q * D.f0 q ∂D.m = ∫ q, U.u (t q) * D.f0 q ∂D.m :=
    integral_congr_ae (by filter_upwards [hvt] with q j; simp only [Function.comp, j])
  have c1 : ∫ q, (hu ∘ t) q * D.f1 q ∂D.m = ∫ q, U.u (t q) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [hvt] with q j; simp only [Function.comp, j])
  have c2 : ∫ q, 1 / du (U.h ((hu ∘ t) q)) * D.f1 q ∂D.m = ∫ q, 1 / du (t q) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [ed] with q j; simp only [Function.comp, j])
  have c3 : ∫ q, (hu ∘ t) q * (1 / du (U.h ((hu ∘ t) q))) * D.f1 q ∂D.m =
      ∫ q, U.u (t q) * (1 / du (t q)) * D.f1 q ∂D.m :=
    integral_congr_ae (by filter_upwards [ed, hvt] with q j j'
                          simp only [Function.comp]; rw [j, j'])
  rw [c0, c1] at h1
  rw [c1] at h2
  rw [c2] at l5
  rw [c1, c2, c3] at l6
  have l3' : ∀ᵐ q ∂D.m, 1 / du (t q) = mu + lam * D.lr q := by
    filter_upwards [l3, ed] with q j1 j2
    simp only [Function.comp, j2] at j1; exact j1
  refine ⟨h1, h2, lam, mu, l1, l2, l3', l5, ?_, l6, ?_⟩
  · filter_upwards [l3', D.f1_mul_lr] with q j1 j2
    have e : E1 (fun q => 1 / du (t q)) = mu := l5.symm
    rw [e, j1, ← j2]; ring
  · have hgood := l3'.and (hint.and htT)
    refine ⟨{q | ¬ (1 / du (t q) = mu + lam * D.lr q ∧ U.u (t q) ∈ interior U.levels ∧
      t q ∈ U.transfers)}, hgood, fun q hq q' hq' => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hq hq'
    obtain ⟨a1, a2, a3⟩ := hq
    obtain ⟨b1, b2, b3⟩ := hq'
    have := Utility.inv_marginal_lt_iff hU hdu a2 b2
    rw [U.h_u _ a3, U.h_u _ b3, a1, b1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ l1] at this
    rw [this]
    exact (U.u_strictMono.lt_iff_lt a3 b3).symm

/-- **Monotone payments** (p. 182). If the likelihood ratio is strictly increasing in output
(MLRP), an interior optimal contract is strictly increasing outside a null set. -/
theorem claim_4_continuum_monotone [Preorder Ω] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hpsi : 0 < psi) {t : Ω → ℝ} (ht : D.IsCostMin U U0 psi t)
    (hint : ∀ᵐ q ∂D.m, U.u (t q) ∈ interior U.levels) {S : Set Ω} (hS : D.m Sᶜ = 0)
    (hmlrp : StrictMonoOn D.lr S) :
    ∃ N : Set Ω, D.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q' := by
  obtain ⟨-, -, lam, mu, -, -, -, -, -, -, N, hN, hord⟩ := appendix_4_2 hU hdu hpsi ht hint
  refine ⟨N ∪ Sᶜ, measure_union_null hN hS, fun q hq q' hq' hlt => ?_⟩
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hq hq'
  exact (hord q hq.1 q' hq'.1).2 (hmlrp hq.2 hq'.2 hlt)

/-- The example: output uniform on `[0, 1]` with effort, with density `2 (1 - q)` without. -/
noncomputable def uniformExample : Densities ℝ :=
  Densities.ofInterval 0 1 (fun q => 2 * (1 - q)) (fun _ => 1) (by fun_prop) (by fun_prop)
    (fun q hq => by linarith [hq.2]) (fun _ _ => one_pos)
    (by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id]
      norm_num)
    (by simp)

/-- **A solved example for Appendix 4.2**, which shows that its hypotheses can be met. With the
uniform example, `h(v) = v + r v² / 2` and `2 ψ < 1 / r`, the contract `t(q) = h(3 ψ (2 q - 1) + ψ)`
is optimal among all contracts, every payment is interior, and payments strictly increase with
output. -/
theorem appendix_4_2_instance {r : ℝ} (hr : 0 < r) (hpsi : 0 < psi) (hsmall : 2 * psi < 1 / r) :
    let t : ℝ → ℝ := fun q => (quadUtility r hr).h (3 * psi * (2 * q - 1) + psi)
    uniformExample.IsCostMin (quadUtility r hr) 0 psi t ∧
      (∀ᵐ q ∂uniformExample.m, (quadUtility r hr).u (t q) ∈ interior (quadUtility r hr).levels) ∧
      StrictMonoOn t (Set.Icc 0 1) ∧ StrictMonoOn uniformExample.lr (Set.Icc 0 1) := by
  intro t
  set v : ℝ → ℝ := fun q => 3 * psi * (2 * q - 1) + psi with hv
  have hlev : interior (quadUtility r hr).levels = Set.Ioi (-(1 / r)) := interior_Ici
  have hvi : ∀ q ∈ Set.Icc (0 : ℝ) 1, v q ∈ interior (quadUtility r hr).levels := by
    intro q hq
    rw [hlev, Set.mem_Ioi]
    have := mul_nonneg hpsi.le hq.1
    simp only [hv]; linarith
  have hae : ∀ {p : ℝ → Prop}, (∀ q ∈ Set.Icc (0 : ℝ) 1, p q) → ∀ᵐ q ∂uniformExample.m, p q :=
    fun h => (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hut : ∀ q ∈ Set.Icc (0 : ℝ) 1, v q = (quadUtility r hr).u (t q) := fun q hq =>
    ((quadUtility r hr).u_h _ (interior_subset (hvi q hq))).symm
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g uniformExample.m := fun hg =>
    hg.continuousOn.integrableOn_Icc
  have hI : ∀ {g : ℝ → ℝ}, ∫ q, g q ∂uniformExample.m = ∫ q in (0 : ℝ)..1, g q := fun {g} => by
    change ∫ q in Set.Icc 0 1, g q = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have m1 : ∫ q, v q * uniformExample.f1 q ∂uniformExample.m = psi := by
    rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => 3 * psi * (q ^ 2 - q) + psi * q) (fun q _ => ?_)
      (Continuous.intervalIntegrable (by
        change Continuous fun q => v q * 1; fun_prop) _ _)]
    · norm_num
    · refine ((((hasDerivAt_id' q).pow 2).sub (hasDerivAt_id' q)).const_mul (3 * psi)).add
        ((hasDerivAt_id' q).const_mul psi) |>.congr_deriv ?_
      change _ = v q * 1
      simp only [hv]; norm_num
  have m0 : ∫ q, v q * uniformExample.f0 q ∂uniformExample.m = 0 := by
    rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => psi * (-4 * q ^ 3 + 8 * q ^ 2 - 4 * q)) (fun q _ => ?_)
      (Continuous.intervalIntegrable (by
        change Continuous fun q => v q * (2 * (1 - q)); fun_prop) _ _)]
    · norm_num
    · refine ((((hasDerivAt_id' q).pow 3).const_mul (-4)).add
        (((hasDerivAt_id' q).pow 2).const_mul 8) |>.sub
        ((hasDerivAt_id' q).const_mul 4)).const_mul psi |>.congr_deriv ?_
      change _ = v q * (2 * (1 - q))
      simp only [hv]; norm_num; ring
  have hlr : ∀ q, uniformExample.lr q = 2 * q - 1 := fun q => by
    change (1 - 2 * (1 - q)) / 1 = _; ring
  have hopt : uniformExample.IsLevelMin (quadUtility r hr) 0 psi v := by
    refine continuum_sufficient (du := fun x => 1 / Real.sqrt (1 + 2 * r * x))
      (quadUtility_marginal hr) (lam := 3 * r * psi) (mu := 1 + r * psi) ?_ (hae hvi)
      (by positivity) (by positivity) (hae fun q hq => ?_) (by rw [m1, m0]; ring)
      (by rw [m1]; ring)
    · refine ⟨by fun_prop, hae fun q hq => interior_subset (hvi q hq), ?_, ?_, ?_, ?_, ?_⟩
      · exact hci (g := fun q => v q * (2 * (1 - q))) (by fun_prop)
      · exact hci (g := fun q => v q * 1) (by fun_prop)
      · exact hci (g := fun q => (v q + r * v q ^ 2 / 2) * 1) (by fun_prop)
      · rw [m0, m1, sub_self]
      · rw [m1, sub_self]
    · rw [one_div_one_div, hlr]
      have hpos : 0 ≤ 1 + r * v q := by
        have := hvi q hq
        rw [hlev, Set.mem_Ioi] at this
        have h2 := mul_lt_mul_of_pos_left this hr
        have h3 : r * -(1 / r) = -1 := by field_simp
        linarith
      have e : 1 + 2 * r * (quadUtility r hr).h (v q) = (1 + r * v q) ^ 2 := by
        change 1 + 2 * r * (v q + r * v q ^ 2 / 2) = _; ring
      rw [e, Real.sqrt_sq hpos]
      simp only [hv]; ring
  refine ⟨?_, hae fun q hq => by rw [← hut q hq]; exact hvi q hq, fun a ha b hb hab => ?_,
    fun a _ b _ hab => by rw [hlr, hlr]; linarith⟩
  · refine (continuum_change_of_variables ?_ (v := v) (by fun_prop)
      (hae fun q hq => (quadUtility r hr).h_mem _ (interior_subset (hvi q hq))) (hae hut)).2 hopt
    change Measurable fun q => v q + r * v q ^ 2 / 2
    fun_prop
  · refine (quadUtility r hr).h_strictMono (interior_subset (hvi a ha))
      (interior_subset (hvi b hb)) ?_
    have := mul_lt_mul_of_pos_left hab hpsi
    change 3 * psi * (2 * a - 1) + psi < 3 * psi * (2 * b - 1) + psi
    linarith

end Densities

end Incentives.MoralHazard
