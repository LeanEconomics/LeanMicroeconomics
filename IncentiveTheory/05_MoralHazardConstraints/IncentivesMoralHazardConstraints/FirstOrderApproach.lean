/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.EffortDensities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The first-order approach

Laffont and Martimort, Section 5.2.3 (pp. 193-195).

* `EffortModel.equation_5_24`: under MLRP more effort shifts the distribution of output in the
  sense of first-order stochastic dominance.
* `integral_mul_le_of_monotone`: `∫ v G ≤ 0` for `v` nondecreasing outside a null set, when the
  integrals of `G` over initial segments are nonnegative and the whole integral is zero. This
  replaces the integration by parts of (5.28), which needs a differentiable contract;
  `EffortModel.equation_5_28` is the book's formula.
* `EffortModel.agent_concave`: under CCDF the agent's utility is concave in effort for such `v`.
* `EffortModel.proposition_5_3`: under MLRP and CCDF an interior solution of the relaxed problem
  with a positive effort solves the original problem, against all contracts and all efforts, and
  every solution of the original problem solves the relaxed one.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- The upper level sets of a function that is nondecreasing outside a null set are, up to null
sets, final segments. -/
theorem integral_upper_le {a b : ℝ} {G v : ℝ → ℝ}
    (hG : IntegrableOn G (Set.Icc a b)) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) {N : Set ℝ}
    (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') (s : ℝ) :
    ∫ q in Set.Icc a b, (if s < v q then G q else 0) ≤ 0 := by
  have hNae : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have hI : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ∈ Set.Icc a b :=
    ae_restrict_mem measurableSet_Icc
  set B := {q | q ∈ Set.Icc a b ∧ q ∉ N ∧ s < v q} with hB
  rcases B.eq_empty_or_nonempty with h | h
  · refine le_of_eq ?_
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Icc a b))]
    refine integral_congr_ae ?_
    filter_upwards [hNae, hI] with q h1 h2
    have : ¬ s < v q := fun h3 => by
      have : q ∈ B := ⟨h2, h1, h3⟩
      rw [h] at this; exact this
    simp [this]
  · have hbdd : BddBelow B := ⟨a, fun q hq => hq.1.1⟩
    set c := sInf B with hc
    have hac : a ≤ c := le_csInf h fun q hq => hq.1.1
    have hcb : c ≤ b := by
      obtain ⟨q, hq⟩ := h
      exact (csInf_le hbdd hq).trans hq.1.2
    have hne : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ≠ c := by
      refine ae_restrict_of_ae ?_
      exact measure_eq_zero_iff_ae_notMem.1 (by simp : volume {c} = 0)
    have e1 : ∫ q in Set.Icc a b, (if s < v q then G q else 0) =
        ∫ q in Set.Icc a b, (G q - (Set.Icc a c).indicator G q) := by
      refine integral_congr_ae ?_
      filter_upwards [hNae, hI, hne] with q h1 h2 h3
      by_cases hq : s < v q
      · have : q ∈ B := ⟨h2, h1, hq⟩
        have h4 : c < q := lt_of_le_of_ne (csInf_le hbdd this) (Ne.symm h3)
        have h5 : q ∉ Set.Icc a c := fun h => absurd h.2 (not_le.2 h4)
        simp [hq, h5]
      · have h4 : q ≤ c := by
          by_contra hcon
          obtain ⟨x, hx, hxq⟩ := exists_lt_of_csInf_lt h (not_le.1 hcon)
          exact hq (hx.2.2.trans_le (hv x hx.1 hx.2.1 q h2 h1 hxq))
        have h5 : q ∈ Set.Icc a c := ⟨h2.1, h4⟩
        simp [hq, h5]
    have hsub : Set.Icc a b ∩ Set.Icc a c = Set.Icc a c :=
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hcb)
    rw [e1, integral_sub hG (hG.indicator measurableSet_Icc), h0,
      setIntegral_indicator measurableSet_Icc, hsub, zero_sub]
    exact neg_nonpos.2 (hpart c ⟨hac, hcb⟩)

/-- The bounded case of `integral_mul_le_of_monotone`, by Fubini's theorem. -/
theorem integral_mul_le_bounded {a b : ℝ} {G v : ℝ → ℝ} (hGm : Measurable G)
    (hG : IntegrableOn G (Set.Icc a b)) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) (hvm : Measurable v) {N : Set ℝ}
    (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') {n : ℝ}
    (hn : ∀ q, -n ≤ v q ∧ v q ≤ n) : ∫ q in Set.Icc a b, v q * G q ≤ 0 := by
  set μ := volume.restrict (Set.Icc a b) with hμ
  set ν := volume.restrict (Set.Ioc (-n) n) with hν
  have hinner : ∀ q, ∫ s, (if s < v q then G q else 0) ∂ν = v q * G q + n * G q := by
    intro q
    have e1 : (fun s => if s < v q then G q else 0) = (Set.Iio (v q)).indicator fun _ => G q := by
      funext s; simp [Set.indicator_apply]
    have e2 : Set.Ioc (-n) n ∩ Set.Iio (v q) = Set.Ioo (-n) (v q) := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Set.mem_Iio.1 h2).le.trans (hn q).2⟩, h2⟩
    rw [e1, hν, setIntegral_indicator measurableSet_Iio, e2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (hn q).1]
    ring
  have hint : Integrable (Function.uncurry fun q s => if s < v q then G q else 0) (μ.prod ν) := by
    refine Integrable.mono (hG.comp_fst ν) (Measurable.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · exact Measurable.ite (measurableSet_lt measurable_snd (hvm.comp measurable_fst))
        (hGm.comp measurable_fst) measurable_const
    · simp only [Function.uncurry]
      split_ifs
      · exact le_rfl
      · simp
  have hswap := integral_integral_swap hint
  simp only [hinner] at hswap
  have hvG : Integrable (fun q => v q * G q) μ :=
    Densities.bounded_mul_int hvm (C := n) (fun q => abs_le.2 (hn q)) hG
  rw [integral_add hvG (hG.const_mul n), integral_const_mul, h0, mul_zero, add_zero] at hswap
  rw [hswap]
  exact integral_nonpos fun s => integral_upper_le hG h0 hpart hN hv s

/-- **The comparison behind (5.28).** Let `v` be integrable and nondecreasing outside a null set,
and let `G` be bounded with `∫ G = 0` and with nonnegative integrals over all initial segments.
Then `∫ v G ≤ 0`. No differentiability of `v` is needed. -/
theorem integral_mul_le_of_monotone {a b : ℝ} {G v : ℝ → ℝ} (hGm : Measurable G) {C : ℝ}
    (hC : ∀ q ∈ Set.Icc a b, |G q| ≤ C) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) (hvm : Measurable v)
    (hvi : IntegrableOn v (Set.Icc a b)) {N : Set ℝ} (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') :
    ∫ q in Set.Icc a b, v q * G q ≤ 0 := by
  have hae : ∀ᵐ q ∂volume.restrict (Set.Icc a b), |G q| ≤ C :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hC)
  have hG : IntegrableOn G (Set.Icc a b) := by
    have hCi : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Icc a b)) := integrable_const C
    exact Integrable.mono' hCi hGm.aestronglyMeasurable hae
  set w : ℕ → ℝ → ℝ := fun n q => max (-(n : ℝ)) (min (v q) n) with hw
  have hwm : ∀ n, Measurable (w n) := fun n =>
    measurable_const.max (hvm.min measurable_const)
  have hle : ∀ n, ∫ q in Set.Icc a b, w n q * G q ≤ 0 := fun n => by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    refine integral_mul_le_bounded hGm hG h0 hpart (hwm n) hN (fun q h1 h2 q' h3 h4 h5 => ?_)
      (n := n) fun q => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    exact max_le_max le_rfl (min_le_min (hv q h1 h2 q' h3 h4 h5) le_rfl)
  have hlim : Filter.Tendsto (fun n => ∫ q in Set.Icc a b, w n q * G q) Filter.atTop
      (nhds (∫ q in Set.Icc a b, v q * G q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => |v q| * C)
      (fun n => ((hwm n).mul hGm).aestronglyMeasurable) (hvi.abs.mul_const C) (fun n => ?_)
      (Filter.Eventually.of_forall fun q => ?_)
    · filter_upwards [hae] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ hq (abs_nonneg _) (abs_nonneg _)
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [hw]
      rw [abs_le]
      constructor
      · exact (le_min (neg_abs_le _) (by linarith [abs_nonneg (v q)])).trans (le_max_right _ _)
      · exact max_le (by linarith [abs_nonneg (v q)]) ((min_le_left _ _).trans (le_abs_self _))
    · refine Filter.Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
      obtain ⟨n0, hn0⟩ := exists_nat_ge |v q|
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      have h1 : |v q| ≤ n := hn0.trans (by exact_mod_cast hn)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      simp only [hw]
      rw [min_eq_left h3, max_eq_right h2]
  exact le_of_tendsto' hlim hle

namespace EffortModel

variable {M : EffortModel} {U : Utility} {U0 : ℝ}

/-- The distribution function `F(q|e)`. -/
noncomputable def cdf (M : EffortModel) (e q : ℝ) : ℝ := ∫ x in Set.Icc M.a q, M.f e x

/-- **CCDF** (p. 195): the distribution function is convex in effort at every output. As
`F(q̲|e) = 0` and `F(q̄|e) = 1` for all efforts, the strict inequality `F_ee > 0` of the text cannot
hold at the two end points. -/
def CCDF (M : EffortModel) : Prop :=
  ∀ q ∈ Set.Icc M.a M.b, ConvexOn ℝ (Set.Icc 0 M.top) fun e => M.cdf e q

theorem one_ind_int (q : ℝ) : Integrable ((Set.Icc M.a q).indicator fun _ => (1 : ℝ)) M.m :=
  (const_int 1).indicator measurableSet_Icc

theorem cdf_eq_ev {q : ℝ} (hq : q ∈ Set.Icc M.a M.b) (e : ℝ) :
    M.cdf e q = M.ev ((Set.Icc M.a q).indicator fun _ => 1) e := by
  unfold cdf ev m
  have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * M.f e x) =
      (Set.Icc M.a q).indicator (M.f e) := by
    funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
  rw [e1, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2)]

theorem cdf_ends {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.cdf e M.a = 0 ∧ M.cdf e M.b = 1 := by
  refine ⟨?_, M.f_mass e he⟩
  unfold cdf; simp

theorem slice_continuousOn {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    ContinuousOn (M.f e) (Set.Icc M.a M.b) ∧ ContinuousOn (M.fe e) (Set.Icc M.a M.b) := by
  have h1 : ContinuousOn (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b) := by fun_prop
  have h2 : Set.MapsTo (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b)
      (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun q hq => ⟨he, hq⟩
  exact ⟨M.f_cont.comp h1 h2, M.fe_cont.comp h1 h2⟩

/-- **Equation (5.24)** (Laffont-Martimort, p. 193). The derivative in effort of the distribution
function is `F_e(q|e) = ∫ f_e`, and under MLRP it is negative at every output between the least and
the greatest. -/
theorem equation_5_24 {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) (hm : M.MLRP e) {q : ℝ}
    (hq : q ∈ Set.Ioo M.a M.b) :
    HasDerivAt (fun e => M.cdf e q) (∫ x in Set.Icc M.a q, M.fe e x) e ∧
      ∫ x in Set.Icc M.a q, M.fe e x < 0 := by
  have hqI := Set.Ioo_subset_Icc_self hq
  have heI := Set.Ioo_subset_Icc_self he
  have e1 : M.dev ((Set.Icc M.a q).indicator fun _ => 1) e = ∫ x in Set.Icc M.a q, M.fe e x := by
    unfold dev m
    have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * M.fe e x) =
        (Set.Icc M.a q).indicator (M.fe e) := by
      funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
    rw [e1, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2.le)]
  constructor
  · have := ev_hasDerivAt (one_ind_int (M := M) q) he
    rw [e1] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e' => cdf_eq_ev hqI e')
  · have hc := (slice_continuousOn heI).2
    have i1 : IntervalIntegrable (M.fe e) volume M.a q :=
      (hc.mono (Set.Icc_subset_Icc_right hq.2.le)).intervalIntegrable_of_Icc hq.1.le
    have i2 : IntervalIntegrable (M.fe e) volume q M.b :=
      (hc.mono (Set.Icc_subset_Icc_left hq.1.le)).intervalIntegrable_of_Icc hq.2.le
    have h0 : (∫ x in M.a..q, M.fe e x) + ∫ x in q..M.b, M.fe e x = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_of_le M.a_lt.le, ← integral_Icc_eq_integral_Ioc]
      exact fe_mass he
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.1.le]
    rcases le_or_gt (M.fe e q / M.f e q) 0 with h | h
    · have := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun x => -M.fe e x) i1.neg
        (fun x hx => by
          have hxI : x ∈ Set.Icc M.a M.b := ⟨hx.1.le, (hx.2.trans hq.2).le⟩
          have h1 := (hm hxI hqI hx.2).trans_le h
          have h2 := M.f_pos e heI x hxI
          rw [div_lt_iff₀ h2, zero_mul] at h1
          linarith) hq.1
      rw [intervalIntegral.integral_neg] at this
      linarith
    · have := intervalIntegral.intervalIntegral_pos_of_pos_on i2
        (fun x hx => by
          have hxI : x ∈ Set.Icc M.a M.b := ⟨(hq.1.trans hx.1).le, hx.2.le⟩
          have h1 := h.trans (hm hqI hxI hx.1)
          have h2 := M.f_pos e heI x hxI
          rwa [lt_div_iff₀ h2, zero_mul] at h1) hq.2
      linarith

/-- **First-order stochastic dominance** (p. 193): under MLRP a greater effort makes every output
level between the extremes strictly more likely to be exceeded. -/
theorem claim_5_fosd (hm : ∀ e ∈ Set.Ioo 0 M.top, M.MLRP e) {e e' : ℝ}
    (he : e ∈ Set.Icc 0 M.top) (he' : e' ∈ Set.Icc 0 M.top) (hlt : e < e') {q : ℝ}
    (hq : q ∈ Set.Ioo M.a M.b) : 1 - M.cdf e q < 1 - M.cdf e' q := by
  have hqI := Set.Ioo_subset_Icc_self hq
  have h : StrictAntiOn (fun e => M.cdf e q) (Set.Icc 0 M.top) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun x hx => ?_
    · exact (ev_continuousOn (one_ind_int (M := M) q)).congr fun x _ => cdf_eq_ev hqI x
    · rw [interior_Icc] at hx
      obtain ⟨h1, h2⟩ := equation_5_24 hx (hm x hx) hq
      rw [h1.deriv]; exact h2
  linarith [h he he' hlt]

/-- **Equation (5.28)** (Laffont-Martimort, p. 194): integration by parts, for a continuous contract
that is differentiable between the extreme outputs, with an integrable derivative of `u(t(q))`. -/
theorem equation_5_28 {du t dt : ℝ → ℝ} (hdu : U.HasMarginal du) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) (hc : ContinuousOn (fun q => U.u (t q)) (Set.Icc M.a M.b))
    (hint : ∀ q ∈ Set.Ioo M.a M.b, t q ∈ interior U.transfers)
    (hd : ∀ q ∈ Set.Ioo M.a M.b, HasDerivAt t (dt q) q)
    (hi : IntervalIntegrable (fun q => du (t q) * dt q) volume M.a M.b) :
    M.agent (fun q => U.u (t q)) e =
      U.u (t M.b) - (∫ q in M.a..M.b, du (t q) * dt q * M.cdf e q) - M.psi e := by
  have hf := (slice_continuousOn he).1
  have hfi : IntervalIntegrable (M.f e) volume M.a M.b := hf.intervalIntegrable_of_Icc M.a_lt.le
  have hF : ∀ q ∈ Set.Icc M.a M.b, M.cdf e q = ∫ x in M.a..q, M.f e x := fun q hq => by
    unfold cdf
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.1]
  have huI : Set.uIcc M.a M.b = Set.Icc M.a M.b := Set.uIcc_of_le M.a_lt.le
  have hFc : ContinuousOn (fun q => ∫ x in M.a..q, M.f e x) (Set.uIcc M.a M.b) :=
    intervalIntegral.continuousOn_primitive_interval' hfi (by rw [huI]; exact ⟨le_rfl, M.a_lt.le⟩)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := M.a) (b := M.b)
    (u := fun q => U.u (t q)) (v := fun q => ∫ x in M.a..q, M.f e x)
    (u' := fun q => du (t q) * dt q) (v' := M.f e) (by rw [huI]; exact hc) hFc
    (fun q hq => by
      rw [min_eq_left M.a_lt.le, max_eq_right M.a_lt.le] at hq
      exact ((hdu _ (hint q hq)).1).comp q (hd q hq))
    (fun q hq => by
      rw [min_eq_left M.a_lt.le, max_eq_right M.a_lt.le] at hq
      refine intervalIntegral.integral_hasDerivAt_right
        (hfi.mono_set (by rw [huI, Set.uIcc_of_le hq.1.le]; exact Set.Icc_subset_Icc_right hq.2.le))
        ?_ (hf.continuousAt (Icc_mem_nhds hq.1 hq.2))
      exact (M.f_meas e).stronglyMeasurable.stronglyMeasurableAtFilter) hi hfi
  have h1 : M.ev (fun q => U.u (t q)) e = ∫ q in M.a..M.b, U.u (t q) * M.f e q := by
    unfold ev m
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le M.a_lt.le]
  have h2 : ∫ q in M.a..M.b, du (t q) * dt q * M.cdf e q =
      ∫ q in M.a..M.b, du (t q) * dt q * ∫ x in M.a..q, M.f e x :=
    intervalIntegral.integral_congr fun q hq => by
      rw [huI] at hq; simp only [hF q hq]
  have hb := (cdf_ends he).2
  rw [hF M.b ⟨M.a_lt.le, le_rfl⟩] at hb
  unfold agent
  rw [h1, h, h2, hb, intervalIntegral.integral_same, mul_zero, sub_zero, mul_one]

/-- **Concavity of the agent's problem** (p. 195): under CCDF, a profile that is nondecreasing in
output outside a null set gives an expected utility that is concave in effort. -/
theorem agent_concave (hF : M.CCDF) {v : ℝ → ℝ} (hv : M.Profile U v) {N : Set ℝ}
    (hN : M.m N = 0) (hmono : ∀ q ∉ N, ∀ q' ∉ N, q < q' → v q ≤ v q') :
    ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v) := by
  obtain ⟨c, C, hc, hC, hb⟩ := M.density_bounds
  have key : ConcaveOn ℝ (Set.Icc 0 M.top) (M.ev v) := by
    refine ⟨convex_Icc _ _, fun x hx y hy s r hs hr hsr => ?_⟩
    simp only [smul_eq_mul]
    have hz : s * x + r * y ∈ Set.Icc 0 M.top := (convex_Icc 0 M.top) hx hy hs hr hsr
    set z := s * x + r * y with hzdef
    set G : ℝ → ℝ := fun q => s * M.f x q + r * M.f y q - M.f z q with hG
    have i1 : ∀ {w : ℝ → ℝ}, Integrable w M.m → ∀ e ∈ Set.Icc 0 M.top,
        Integrable (fun q => w q * M.f e q) M.m := fun hw e he => int_f hw he
    have hsplit : ∀ w : ℝ → ℝ, Integrable w M.m →
        ∫ q, w q * G q ∂M.m = s * M.ev w x + r * M.ev w y - M.ev w z := by
      intro w hw
      have e1 : (fun q => w q * G q) = fun q =>
          s * (w q * M.f x q) + r * (w q * M.f y q) - w q * M.f z q := by
        funext q; simp only [hG]; ring
      have i2 : Integrable (fun q => s * (w q * M.f x q) + r * (w q * M.f y q)) M.m :=
        ((i1 hw x hx).const_mul s).add ((i1 hw y hy).const_mul r)
      rw [e1, integral_sub i2 (i1 hw z hz), integral_add ((i1 hw x hx).const_mul s)
        ((i1 hw y hy).const_mul r), integral_const_mul, integral_const_mul]
      rfl
    have hle := integral_mul_le_of_monotone (a := M.a) (b := M.b) (G := G) (v := v)
      (((M.f_meas x).const_mul s).add ((M.f_meas y).const_mul r) |>.sub (M.f_meas z))
      (C := s * C + r * C + C)
      (fun q hq => by
        have h1 := (hb x hx q hq).2.1
        have h2 := (hb y hy q hq).2.1
        have h3 := (hb z hz q hq).2.1
        have p1 := (M.f_pos x hx q hq).le
        have p2 := (M.f_pos y hy q hq).le
        have p3 := (M.f_pos z hz q hq).le
        have m1 := mul_le_mul_of_nonneg_left h1 hs
        have m2 := mul_le_mul_of_nonneg_left h2 hr
        have n1 := mul_nonneg hs p1
        have n2 := mul_nonneg hr p2
        have n3 := mul_nonneg hs hC.le
        have n4 := mul_nonneg hr hC.le
        simp only [hG]
        rw [abs_le]; constructor <;> linarith)
      (by
        have h1 := hsplit (fun _ => 1) (const_int 1)
        simp only [one_mul] at h1
        change ∫ q, G q ∂M.m = 0
        rw [h1, ev_const 1 hx, ev_const 1 hy, ev_const 1 hz]; linarith)
      (fun q hq => by
        have h1 := hsplit _ (one_ind_int (M := M) q)
        rw [← cdf_eq_ev hq, ← cdf_eq_ev hq, ← cdf_eq_ev hq] at h1
        have h2 : ∫ x in Set.Icc M.a q, G x =
            ∫ x, (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * G x ∂M.m := by
          have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * G x) =
              (Set.Icc M.a q).indicator G := by
            funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
          unfold m
          rw [e1, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2)]
        rw [h2, h1]
        have h3 := (hF q hq).2 hx hy hs hr hsr
        simp only [smul_eq_mul] at h3
        linarith)
      hv.1 hv.2.2.1 (N := N) hN (fun q _ h1 q' _ h2 h3 => hmono q h1 q' h2 h3)
    have h1 := hsplit v hv.2.2.1
    change ∫ q, v q * G q ∂M.m ≤ 0 at hle
    linarith
  exact key.sub M.psi_convex

/-- For a concave agent problem the local constraint (5.20) implies the global ones (5.18). -/
theorem global_of_local {v : ℝ → ℝ} (hv : M.Profile U v)
    (hc : ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v)) {e : ℝ} (hloc : M.Local U0 e v)
    (he0 : 0 < e) : M.Global U0 e v := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hloc.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  refine ⟨heI, fun e' he' => ?_, hloc.2.2⟩
  have hd := agent_hasDerivAt hv.2.2.1 hI
  rw [hloc.2.1, sub_self] at hd
  have hd' := hd.neg
  have hc' := hc.neg
  rcases lt_trichotomy e e' with h | h | h
  · have h1 := hc'.le_slope_of_hasDerivAt heI he' h hd'
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    simp only [Pi.neg_apply] at h1; linarith
  · rw [h]
  · have h1 := hc'.slope_le_of_hasDerivAt he' heI h hd'
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    simp only [Pi.neg_apply] at h1; linarith

/-- The agent never chooses the greatest effort, as `ψ'(ē) = +∞`; and a positive chosen effort
satisfies (5.20). -/
theorem local_of_global {v : ℝ → ℝ} (hv : Integrable v M.m) {e : ℝ} (hg : M.Global U0 e v) :
    e < M.top ∧ (0 < e → M.Local U0 e v) := by
  have hlt : e < M.top := by
    refine lt_of_le_of_ne hg.1.2 ?_
    rintro rfl
    obtain ⟨C, hC, hb⟩ := ev_lipschitz hv
    have h1 := M.dpsi_top.eventually (Filter.eventually_gt_atTop C)
    have h2 : ∀ᶠ x in nhdsWithin M.top (Set.Iio M.top), x ∈ Set.Ioo 0 M.top :=
      Ioo_mem_nhdsLT M.top_pos
    obtain ⟨x, h3, h4⟩ := (h2.and h1).exists
    have hxI := Set.Ioo_subset_Icc_self h3
    have h5 := hg.2.1 x hxI
    have h6 := hb x hxI M.top hg.1
    have h7 := M.psi_convex.le_slope_of_hasDerivAt hxI hg.1 h3.2 (M.psi_deriv x h3)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h3.2)] at h7
    rw [abs_of_pos (sub_pos.2 h3.2)] at h6
    have h8 := mul_lt_mul_of_pos_right h4 (sub_pos.2 h3.2)
    unfold agent at h5
    linarith [(abs_le.1 h6).2]
  refine ⟨hlt, fun he0 => ⟨⟨he0.le, hlt⟩, ?_, hg.2.2⟩⟩
  have hloc : IsLocalMax (M.agent v) e := by
    filter_upwards [Icc_mem_nhds he0 hlt] with x hx using hg.2.1 x hx
  have := hloc.hasDerivAt_eq_zero (agent_hasDerivAt hv ⟨he0, hlt⟩)
  linarith

theorem psi_nonneg {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : 0 ≤ M.psi e := by
  have hmono : MonotoneOn M.psi (Set.Icc 0 M.top) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) M.psi_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (M.psi_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => by rw [(M.psi_deriv x hx).deriv]; exact (M.dpsi_pos x hx).le
  have := hmono ⟨le_rfl, M.top_pos.le⟩ he he.1
  rwa [M.psi_zero] at this

/-- At zero effort too the derivative of the density integrates to zero. -/
theorem dev_const_zero (x : ℝ) : M.dev (fun _ => x) 0 = 0 := by
  obtain ⟨c, C, -, -, hb⟩ := M.density_bounds
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M.top := ⟨le_rfl, M.top_pos.le⟩
  have hmem : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), e ∈ Set.Ioo 0 M.top :=
    Ioo_mem_nhdsGT M.top_pos
  have hlim : Filter.Tendsto (fun e => M.dev (fun _ => x) e) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.dev (fun _ => x) 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |x| * C)
      (Filter.Eventually.of_forall fun e =>
        ((M.fe_meas e).const_mul x).aestronglyMeasurable) ?_ (const_int _) ?_
    · filter_upwards [hmem] with e he
      refine ae_of fun q hq => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb e (Set.Ioo_subset_Icc_self he) q hq).2.2 (abs_nonneg _)
    · refine ae_of fun q hq => Filter.Tendsto.const_mul x ?_
      have h1 : ContinuousOn (fun e : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc 0 M.top) := by fun_prop
      have h2 : Set.MapsTo (fun e : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc 0 M.top)
          (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun e he => ⟨he, hq⟩
      have h3 := (M.fe_cont.comp h1 h2) 0 h0
      exact h3.tendsto.mono_left (nhdsWithin_le_iff.2
        (Filter.mem_of_superset hmem fun e he => Set.Ioo_subset_Icc_self he))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hmem] with e he using (dev_const x he).symm

/-- A sure utility level: it satisfies both the local and the global constraints at zero effort. -/
theorem const_feasible {y : ℝ} (hy : y ∈ U.levels) (hU0 : U0 ≤ y) :
    M.Profile U (fun _ => y) ∧ M.Global U0 0 (fun _ => y) ∧ M.Local U0 0 fun _ => y := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M.top := ⟨le_rfl, M.top_pos.le⟩
  have ha : M.agent (fun _ => y) 0 = y := by
    unfold agent; rw [ev_const y h0, M.psi_zero, sub_zero]
  refine ⟨⟨measurable_const, Filter.Eventually.of_forall fun _ => hy, const_int y,
    const_int (U.h y)⟩, ⟨h0, fun e he => ?_, by rw [ha]; exact hU0⟩,
    ⟨le_rfl, M.top_pos⟩, by rw [dev_const_zero, M.dpsi_zero], by rw [ha]; exact hU0⟩
  rw [ha]; unfold agent; rw [ev_const y he]
  linarith [psi_nonneg he]

/-- The relaxed program is a relaxation: whatever satisfies the constraints of `(P)` is matched by
something at least as profitable that satisfies those of `(P^R)`. -/
theorem relaxation {S w : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hw : M.Profile U w)
    (hg : M.Global U0 e w) : ∃ x, M.Profile U x ∧ M.Local U0 e x ∧ M.Global U0 e x ∧
      M.profit S (fun q => U.h (w q)) e ≤ M.profit S (fun q => U.h (x q)) e ∧
      (U.RiskAverse → M.profit S (fun q => U.h (x q)) e ≤ M.profit S (fun q => U.h (w q)) e →
        ∀ᵐ q ∂M.m, w q = x q) := by
  rcases hg.1.1.eq_or_lt with h | h
  · subst h
    obtain ⟨j1, j2, j3⟩ := jensen hw hg.1
    have hU0 : U0 ≤ M.ev w 0 := by
      have := hg.2.2; unfold agent at this; rwa [M.psi_zero, sub_zero] at this
    obtain ⟨k1, k2, k3⟩ := const_feasible (M := M) (U := U) j1 hU0
    refine ⟨_, k1, k3, k2, ?_, fun hU hle => ?_⟩
    · rw [profit_eq hS hw.2.2.2 hg.1, profit_eq hS k1.2.2.2 hg.1, ev_const _ hg.1]; linarith
    · rw [profit_eq hS hw.2.2.2 hg.1, profit_eq hS k1.2.2.2 hg.1, ev_const _ hg.1] at hle
      exact j3 hU (by linarith)
  · exact ⟨w, hw, (local_of_global hw.2.2.1 hg).2 h, hg, le_rfl,
      fun _ _ => Filter.Eventually.of_forall fun _ => rfl⟩

/-- **Proposition 5.3** (Laffont-Martimort, p. 195): the first-order approach. Let the agent be
strictly risk averse, let the distribution function be convex in effort (CCDF), and let `(t, e)`
solve the relaxed problem `(P^R)`, with a positive effort at which MLRP holds and with interior
payments. Then (i) the agent's expected utility under `t` is concave in effort, and `(t, e)` solves
the original problem `(P)`: it satisfies all constraints (5.18), and no contract that induces any
effort is more profitable; (ii) every solution of `(P)` solves `(P^R)`; (iii) every solution of
`(P)` with the same effort is the contract `t`, up to a null set. -/
theorem proposition_5_3 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hF : M.CCDF)
    {S t : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hm : M.MLRP e) (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) :
    (ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent fun q => U.u (t q)) ∧ M.IsSecondBest U U0 S t e) ∧
      (∀ t' e', M.IsSecondBest U U0 S t' e' → M.IsRelaxedBest U U0 S t' e') ∧
      ∀ t', M.IsSecondBest U U0 S t' e → ∀ᵐ q ∂M.m, t' q = t q := by
  obtain ⟨v, hv, s1, s2⟩ := ht.1.1.profile
  have hmin := (levels_iff (S := S) (e := e) (U0 := U0) ht.1.1 hv s1).2.1 ht
  obtain ⟨N, hN, -, hmono⟩ := proposition_5_2 hU hdu hS ht he0 hint hm
  have hN' : M.m (N ∪ {q | ¬ v q = U.u (t q)}) = 0 := measure_union_null hN s1
  have hconc : ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v) :=
    agent_concave hF hv hN' fun q hq q' hq' hlt => by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hq hq'
      rw [hq.2, hq'.2]; exact (hmono q hq.1 q' hq'.1 hlt).le
  have hglob := global_of_local hv hconc hmin.1.2 he0
  have hbest : M.IsLevelSecondBest U U0 S v e := by
    refine ⟨⟨hv, hglob⟩, fun w e' hw hg => ?_⟩
    obtain ⟨x, x1, x2, -, x3, -⟩ := relaxation hS hw hg
    exact x3.trans (hmin.2 x e' x1 x2)
  have hii : ∀ t' e', M.IsSecondBest U U0 S t' e' → M.IsRelaxedBest U U0 S t' e' := by
    intro t' e' h'
    obtain ⟨w, hw, w1, w2⟩ := h'.1.1.profile
    have hw2 := (levels_iff (S := S) (e := e') (U0 := U0) h'.1.1 hw w1).1.1 h'
    refine (levels_iff h'.1.1 hw w1).2.2 ⟨⟨hw, ?_⟩, fun y e'' hy hl => ?_⟩
    · obtain ⟨x, x1, x2, x3, -, x4⟩ := relaxation hS hw hw2.1.2
      exact (local_congr (x4 hU (hw2.2 x e' x1 x3))).2 x2
    · exact (hmin.2 y e'' hy hl).trans (hw2.2 v e hv hglob)
  refine ⟨⟨?_, (levels_iff ht.1.1 hv s1).1.2 hbest⟩, hii, fun t' h' => ?_⟩
  · exact hconc.congr fun x _ => agent_congr s1 x
  · obtain ⟨w, hw, w1, w2⟩ := h'.1.1.profile
    have h2 := (levels_iff (S := S) (e := e) (U0 := U0) h'.1.1 hw w1).2.1 (hii t' e h')
    filter_upwards [relaxed_unique hU hS he0 h2 hmin, w2, s2] with q j1 j2 j3
    rw [← j2, ← j3, j1]

end EffortModel

end Incentives.MoralHazardConstraints
