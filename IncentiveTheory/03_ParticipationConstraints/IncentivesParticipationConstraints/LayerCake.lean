/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.ContinuumOptimal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration of a monotone schedule by levels

Tools for Appendix 3.1 of Laffont and Martimort (pp. 139-141). A nonincreasing output schedule `q`
on `[lo, hi]` is described by the marginal type `levelCut lo hi q s` of the `s`-th unit: the types
below it produce more than `s`, the types above it at most `s`. `layer_cake` exchanges the order of
integration over types and units.

* `conc_deriv_continuous`: the derivative of a strictly concave differentiable function is
  continuous.
* `integral_deriv_eq`: `S(q) = ∫_0^q S'`.
* `integral_cost_eq`: `∫_{lo}^x (θ f + F) = x F(x)`, used on p. 140 to pass from (3.130) to (3.131).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

/-- The derivative of a strictly concave function is continuous on the positive outputs. -/
theorem conc_deriv_continuous {S S' : ℝ → ℝ} (h : ConcaveFn S S') : ContinuousOn S' (Set.Ioi 0) :=
  by
  intro x hx
  have hx0 : 0 < x := hx
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x hx0)).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hc : ContinuousAt (fun y => t⁻¹ • (S (y + t) - S y)) x := by
      have c1 : ContinuousAt (fun y => S (y + t)) x :=
        ((h.deriv (x + t) (by linarith)).continuousAt).comp (f := fun y => y + t) (by fun_prop)
      exact (c1.sub (h.deriv x hx0).continuousAt).const_smul t⁻¹
    filter_upwards [hc.eventually (lt_mem_nhds ht), Ioi_mem_nhds hx0] with y hy hy0
    refine hy.trans_le ?_
    have := h.le_tangent (q := y) (x := y + t) hy0 (by have : 0 < y := hy0; linarith)
    rw [smul_eq_mul, inv_mul_le_iff₀ ht0']
    linarith
  · have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x hx0)).mono_left
      (nhdsWithin_mono (s := Set.Iio 0) _ fun y hy => ne_of_lt hy)
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsLT (show -(x / 2) < 0 by linarith))).exists
    have hc : ContinuousAt (fun y => t⁻¹ • (S (y + t) - S y)) x := by
      have c1 : ContinuousAt (fun y => S (y + t)) x :=
        ((h.deriv (x + t) (by linarith [ht0.1])).continuousAt).comp (f := fun y => y + t)
          (by fun_prop)
      exact (c1.sub (h.deriv x hx0).continuousAt).const_smul t⁻¹
    filter_upwards [hc.eventually (gt_mem_nhds ht), Ioi_mem_nhds (half_lt_self hx0)] with y hy hy0
    refine lt_of_le_of_lt ?_ hy
    have hy1 : x / 2 < y := hy0
    have := h.le_tangent (q := y) (x := y + t) (by linarith) (by linarith [ht0.1])
    rw [smul_eq_mul, ← sub_nonneg]
    have e : t⁻¹ * (S (y + t) - S y) - S' y = -t⁻¹ * (S y + S' y * (y + t - y) - S (y + t)) := by
      have := ht0.2.ne
      field_simp
      ring
    rw [e]
    exact mul_nonneg (neg_nonneg.2 (inv_nonpos.2 ht0.2.le)) (sub_nonneg.2 this)

/-- `S` is the integral of its derivative, which may be infinite at 0. -/
theorem integral_deriv_eq {S S' : ℝ → ℝ} (hS : SurplusFn S S') {Q : ℝ} (hQ : 0 ≤ Q) :
    IntervalIntegrable S' volume 0 Q ∧ ∫ s in (0 : ℝ)..Q, S' s = S Q := by
  have hc : ContinuousOn S (Set.Icc 0 Q) := hS.cont.mono fun x hx => hx.1
  have hi : IntervalIntegrable S' volume 0 Q := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := S)
      (by rwa [Set.uIcc_of_le hQ]) (fun x hx => ?_) fun x hx => ?_
    · rw [min_eq_left hQ] at hx; exact hS.deriv x hx.1
    · rw [min_eq_left hQ] at hx; exact (hS.pos x hx.1).le
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hQ hc (fun x hx => hS.deriv x hx.1) hi,
    hS.zero, sub_zero]

/-- The marginal type of the `s`-th unit under the schedule `q`: `sup {θ : q(θ) > s}`, and `lo` if
no type produces more than `s`. -/
noncomputable def levelCut (lo hi : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (insert lo {θ | θ ∈ Set.Icc lo hi ∧ s < q θ})

theorem levelCut_facts {lo hi : ℝ} (hle : lo ≤ hi) (q : ℝ → ℝ) (s : ℝ) :
    levelCut lo hi q s ∈ Set.Icc lo hi ∧
      (∀ θ ∈ Set.Icc lo hi, s < q θ → θ ≤ levelCut lo hi q s) ∧
      ∀ θ, lo ≤ θ → θ < levelCut lo hi q s → ∃ x ∈ Set.Icc lo hi, θ < x ∧ s < q x := by
  have hb : BddAbove (insert lo {θ | θ ∈ Set.Icc lo hi ∧ s < q θ}) :=
    ⟨hi, by rintro x (rfl | hx); exacts [hle, hx.1.2]⟩
  refine ⟨⟨le_csSup hb (Set.mem_insert _ _), csSup_le ⟨lo, Set.mem_insert _ _⟩ ?_⟩,
    fun θ hθ h => le_csSup hb (Set.mem_insert_of_mem _ ⟨hθ, h⟩), fun θ h0 h => ?_⟩
  · rintro x (rfl | hx)
    exacts [hle, hx.1.2]
  · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup ⟨lo, Set.mem_insert _ _⟩ h
    rcases hx with rfl | hx
    · exact absurd hlt (not_lt.2 h0)
    · exact ⟨x, hx.1, hlt, hx.2⟩

/-- For a nonincreasing schedule all types below the marginal type produce more than `s`. -/
theorem levelCut_below {lo hi : ℝ} (hle : lo ≤ hi) {q : ℝ → ℝ} (hq : AntitoneOn q (Set.Icc lo hi))
    {s θ : ℝ} (h0 : lo ≤ θ) (h : θ < levelCut lo hi q s) : s < q θ := by
  obtain ⟨x, hx, h1, h2⟩ := (levelCut_facts hle q s).2.2 θ h0 h
  exact h2.trans_le (hq ⟨h0, h1.le.trans hx.2⟩ hx h1.le)

/-- **Exchange of the order of integration.** For a nonincreasing schedule `0 ≤ q ≤ Q` on `[lo,
hi]`, `∫ (∫_0^{q(θ)} w) g(θ) dθ = ∫_0^Q w(s) (∫_{lo}^{levelCut s} g) ds`. -/
theorem layer_cake {lo hi Q : ℝ} (hle : lo ≤ hi) (hQ : 0 ≤ Q) {q w g : ℝ → ℝ}
    (hq : AntitoneOn q (Set.Icc lo hi)) (h0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ q θ ∧ q θ ≤ Q)
    (hw : IntervalIntegrable w volume 0 Q) (hg : IntervalIntegrable g volume lo hi) :
    IntervalIntegrable (fun s => w s * ∫ θ in lo..levelCut lo hi q s, g θ) volume 0 Q ∧
      ∫ θ in lo..hi, (∫ s in (0 : ℝ)..q θ, w s) * g θ =
        ∫ s in (0 : ℝ)..Q, w s * ∫ θ in lo..levelCut lo hi q s, g θ := by
  let p : ℝ → ℝ := fun θ => q (max lo (min hi θ))
  have hin : ∀ θ, max lo (min hi θ) ∈ Set.Icc lo hi := fun θ =>
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  have hp : Antitone p := fun x y hxy =>
    hq (hin x) (hin y) (max_le_max_left _ (min_le_min_left _ hxy))
  have hpq : ∀ θ ∈ Set.Icc lo hi, p θ = q θ := fun θ hθ => by
    simp only [p]; rw [min_eq_right hθ.2, max_eq_right hθ.1]
  have hw' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hQ).1 hw
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hg
  let A : Set (ℝ × ℝ) := {x | x.2 < p x.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd (hp.measurable.comp measurable_fst)
  let F : ℝ × ℝ → ℝ := A.indicator fun x => g x.1 * w x.2
  have hF : Integrable F ((volume.restrict (Set.Ioc lo hi)).prod
      (volume.restrict (Set.Ioc 0 Q))) := (hg'.mul_prod hw').indicator hA
  have in1 : ∀ θ ∈ Set.Ioc lo hi, ∫ s in Set.Ioc 0 Q, F (θ, s) =
      (∫ s in (0 : ℝ)..q θ, w s) * g θ := by
    intro θ hθ
    have hθ' := Set.Ioc_subset_Icc_self hθ
    have e : (fun s => F (θ, s)) = (Set.Iio (q θ)).indicator fun s => g θ * w s := by
      funext s
      simp only [F, A, Set.indicator_apply, Set.mem_Iio]
      change (if s < p θ then _ else _) = _
      rw [hpq θ hθ']
    rw [e, setIntegral_indicator measurableSet_Iio]
    have e2 : Set.Ioc 0 Q ∩ Set.Iio (q θ) = Set.Ioo 0 (q θ) := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans (h0 θ hθ').2⟩, h2⟩
    rw [e2, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (h0 θ hθ').1, mul_comm]
  have in2 : ∀ s, ∫ θ in Set.Ioc lo hi, F (θ, s) = w s * ∫ θ in lo..levelCut lo hi q s, g θ := by
    intro s
    obtain ⟨hc, h1, -⟩ := levelCut_facts hle q s
    have hms : MeasurableSet {θ | s < p θ} := measurableSet_lt measurable_const hp.measurable
    have e : (fun θ => F (θ, s)) = {θ | s < p θ}.indicator fun θ => g θ * w s := by
      funext θ
      simp only [F, A, Set.indicator_apply]
      rfl
    rw [e, setIntegral_indicator hms, integral_mul_const, mul_comm,
      intervalIntegral.integral_of_le hc.1]
    congr 1
    refine setIntegral_congr_set ?_
    have hne : ∀ᵐ θ : ℝ, θ ≠ levelCut lo hi q s := by rw [ae_iff]; simp
    filter_upwards [hne] with θ hθ
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h2, h3⟩
      have h3' : s < p θ := h3
      rw [hpq θ (Set.Ioc_subset_Icc_self h2)] at h3'
      exact ⟨h2.1, h1 θ (Set.Ioc_subset_Icc_self h2) h3'⟩
    · rintro ⟨h2, h3⟩
      refine ⟨⟨h2, h3.trans hc.2⟩, ?_⟩
      change s < p θ
      rw [hpq θ ⟨h2.le, h3.trans hc.2⟩]
      exact levelCut_below hle hq h2.le (lt_of_le_of_ne h3 hθ)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hQ]
    exact hF.integral_prod_right.congr (Filter.Eventually.of_forall in2)
  · rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hQ,
      ← setIntegral_congr_fun measurableSet_Ioc in1,
      integral_integral_swap (f := fun θ s => F (θ, s)) hF]
    exact integral_congr_ae (Filter.Eventually.of_forall in2)

/-- A function whose increments are bounded by the products of the increments of a monotone function
and a continuous monotone function is constant. -/
theorem const_of_cross {a b : ℝ} (hab : a ≤ b) {G k F : ℝ → ℝ} (hk : MonotoneOn k (Set.Icc a b))
    (hF : ContinuousOn F (Set.Icc a b)) (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      |G y - G x| ≤ (k y - k x) * (F y - F x)) : ∀ x ∈ Set.Icc a b, G x = G a := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have key : ∀ ε, 0 < ε → ∀ x ∈ Set.Icc a b, |G x - G a| ≤ (k x - k a) * ε := by
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε hε
    have step : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → y - x < δ →
        |G y - G x| ≤ (k y - k x) * ε := fun x hx y hy hxy hd => by
      have h1 := hu y hy x hx (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)])
      rw [Real.dist_eq] at h1
      exact (h x hx y hy hxy).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1.le)
        (sub_nonneg.2 (hk hx hy hxy)))
    have ind : ∀ n : ℕ, ∀ x ∈ Set.Icc a b, x - a ≤ n * (δ / 2) → |G x - G a| ≤ (k x - k a) * ε := by
      intro n
      induction n with
      | zero =>
        intro x hx hn
        have : x = a := le_antisymm (by simpa using hn) hx.1
        rw [this]; simp
      | succ n ih =>
        intro x hx hn
        push_cast at hn
        have hz : max a (x - δ / 2) ∈ Set.Icc a b :=
          ⟨le_max_left _ _, max_le hab (by linarith [hx.2])⟩
        have hzx : max a (x - δ / 2) ≤ x := max_le hx.1 (by linarith)
        have h1 := ih _ hz (by
          rw [← max_sub_sub_right, sub_self]
          exact max_le (by positivity) (by linarith))
        have h2 := step _ hz x hx hzx (by linarith [le_max_right a (x - δ / 2)])
        have h3 := abs_add_le (G x - G (max a (x - δ / 2))) (G (max a (x - δ / 2)) - G a)
        rw [sub_add_sub_cancel] at h3
        linarith
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ((x - a) / (δ / 2))
    exact ind n x hx ((div_le_iff₀ (half_pos hδ)).1 hn)
  intro x hx
  have hk0 := sub_nonneg.2 (hk ha hx hx.1)
  have h0 : |G x - G a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 : (0 : ℝ) < k x - k a + 1 := by linarith
    have h2 := key (η / (k x - k a + 1)) (div_pos hη h1) x hx
    have h3 : (k x - k a) * (η / (k x - k a + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ h1]
      nlinarith
    linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- The distribution function is strictly increasing on the type set. -/
theorem cdf_strictMonoOn (D : MWG.MechanismDesign.TypeDensity) :
    StrictMonoOn D.cdf (Set.Icc D.lo D.hi) ∧ ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi,
      ∫ u in x..y, D.dens u = D.cdf y - D.cdf x := by
  have hd : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi,
      ∫ u in x..y, D.dens u = D.cdf y - D.cdf x := fun x _ y _ =>
    (intervalIntegral.integral_interval_sub_left D.integrable_dens.intervalIntegrable
      D.integrable_dens.intervalIntegrable).symm
  refine ⟨fun x hx y hy hxy => ?_, hd⟩
  rw [← sub_pos, ← hd x hx y hy]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on D.integrable_dens.intervalIntegrable
    (fun u hu => D.dens_pos u ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩) hxy

/-- **Integration by parts on p. 140** (Laffont-Martimort): `∫_{lo}^x (u f(u) + F(u)) du = x F(x)`.
-/
theorem integral_cost_eq (D : MWG.MechanismDesign.TypeDensity) :
    IntervalIntegrable (fun u => u * D.dens u + D.cdf u) volume D.lo D.hi ∧
      ∀ x ∈ Set.Icc D.lo D.hi, ∫ u in D.lo..x, (u * D.dens u + D.cdf u) = x * D.cdf x := by
  have hle := D.lo_lt_hi.le
  have hF := cdf_continuousOn D
  obtain ⟨hmono, hdif⟩ := cdf_strictMonoOn D
  have i1 : IntervalIntegrable (fun u => u * D.dens u) volume D.lo D.hi :=
    D.intervalIntegrable_dens.continuousOn_mul (g := fun u => u) continuousOn_id
  have i2 : IntervalIntegrable D.cdf volume D.lo D.hi := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hle]
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, Set.uIcc x y ⊆
      Set.uIcc D.lo D.hi := fun x hx y hy => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx hy
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  refine ⟨i1.add i2, fun x hx => ?_⟩
  have h := const_of_cross hle (G := fun x => x * D.cdf x - ∫ u in D.lo..x,
    (u * D.dens u + D.cdf u)) (k := fun x => x) (F := D.cdf) (fun _ _ _ _ h => h) hF ?_ x hx
  · simp only [intervalIntegral.integral_same, (cdf_ends D).1, mul_zero, sub_zero] at h
    linarith
  · intro x hx y hy hxy
    have e1 : (∫ u in D.lo..y, (u * D.dens u + D.cdf u)) - ∫ u in D.lo..x, (u * D.dens u +
      D.cdf u) =
        (∫ u in x..y, u * D.dens u) + ∫ u in x..y, D.cdf u := by
      rw [intervalIntegral.integral_interval_sub_left ((i1.add i2).mono_set (sub _ hlo y hy))
        ((i1.add i2).mono_set (sub _ hlo x hx)),
        intervalIntegral.integral_add (i1.mono_set (sub x hx y hy)) (i2.mono_set (sub x hx y hy))]
    have j3 : IntervalIntegrable D.dens volume x y := D.integrable_dens.intervalIntegrable
    have b1 : x * (D.cdf y - D.cdf x) ≤ ∫ u in x..y, u * D.dens u := by
      rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hxy (j3.const_mul x) (i1.mono_set (sub x hx y hy))
        fun u hu => mul_le_mul_of_nonneg_right hu.1 (D.dens_nonneg u)
    have b2 : ∫ u in x..y, u * D.dens u ≤ y * (D.cdf y - D.cdf x) := by
      rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hxy (i1.mono_set (sub x hx y hy)) (j3.const_mul y)
        fun u hu => mul_le_mul_of_nonneg_right hu.2 (D.dens_nonneg u)
    have b3 : (y - x) * D.cdf x ≤ ∫ u in x..y, D.cdf u := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        (i2.mono_set (sub x hx y hy)) fun u hu =>
          hmono.monotoneOn hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1
    have b4 : ∫ u in x..y, D.cdf u ≤ (y - x) * D.cdf y := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hxy (i2.mono_set (sub x hx y hy))
        intervalIntegrable_const fun u hu =>
          hmono.monotoneOn ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2
    rw [abs_le]
    constructor <;> linarith

/-- The integral of `(k - c(u)) f(u)`, with `c` the virtual cost, up to the type `x`. -/
theorem integral_virtual_eq (D : MWG.MechanismDesign.TypeDensity) (k : ℝ) :
    IntervalIntegrable (fun u => (k - virtualCost D u) * D.dens u) volume D.lo D.hi ∧
      ∀ x ∈ Set.Icc D.lo D.hi, ∫ u in D.lo..x, (k - virtualCost D u) * D.dens u =
        (k - x) * D.cdf x := by
  have hle := D.lo_lt_hi.le
  obtain ⟨i1, h1⟩ := integral_cost_eq D
  have e : ∀ u ∈ Set.Icc D.lo D.hi, k * D.dens u - (u * D.dens u + D.cdf u) =
      (k - virtualCost D u) * D.dens u := fun u hu => by
    have := (D.dens_pos u hu).ne'
    unfold virtualCost; field_simp
  have i2 := (D.intervalIntegrable_dens.const_mul k).sub i1
  refine ⟨i2.congr fun u hu => e u ?_, fun x hx => ?_⟩
  · rw [Set.uIoc_of_le hle] at hu; exact Set.Ioc_subset_Icc_self hu
  · have sub : Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := by
      rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ hx
    rw [intervalIntegral.integral_congr (g := fun u => k * D.dens u - (u * D.dens u + D.cdf u))
      fun u hu => (e u (by rw [Set.uIcc_of_le hx.1] at hu; exact ⟨hu.1, hu.2.trans hx.2⟩)).symm,
      intervalIntegral.integral_sub ((D.intervalIntegrable_dens.const_mul k).mono_set sub)
        (i1.mono_set sub), h1 x hx, intervalIntegral.integral_const_mul]
    unfold MWG.MechanismDesign.TypeDensity.cdf
    ring

end Incentives.ParticipationConstraints
