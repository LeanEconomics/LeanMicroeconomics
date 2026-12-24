/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.DirectMechanisms

/-!
# Payments that make a monotone allocation rule incentive compatible

Krishna, *Auction Theory*, (5.15) and the two claims below it (p. 69).

For an allocation rule `Q` with values in `[0, 1]` such that `Q_i(·, x_{-i})` is nondecreasing for
almost all `x_{-i}`, the payments (5.15), `M_i(x) = Q_i(x) x_i - ∫ Q_i(z, x_{-i}) dz` with the
integral over `[α_i, x_i]`, define an incentive compatible and individually rational mechanism, in
which the lowest type has the payoff `0`. This is proved in the general environment `Env`, so that
the values may be negative and unbounded above.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [DecidableEq ι]

/-- **(5.15)** (Krishna, p. 69): the allocation rule `Q` with the payments
`M_i(x) = Q_i(x) x_i - ∫ Q_i(z, x_{-i}) dz`, the integral being over `[α_i, x_i]`. -/
noncomputable def envelopeMechanism (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := Q x i * x i - ∫ t in (E.lo i)..(x i), Q (Function.update x i t) i

/-- An allocation rule with values in `[0, 1]` that is nondecreasing in the own value of each agent,
for almost all values of the others. -/
structure IsMonotoneRule [Fintype ι] (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  mem_Icc : ∀ x, E.IsProfile x → ∀ i, Q x i ∈ Set.Icc 0 1
  mono : ∀ i, ∀ᵐ y ∂E.prior, MonotoneOn (fun t => Q (Function.update y i t) i) (E.X i)

variable {E : Env ι} {Q : (ι → ℝ) → ι → ℝ}

theorem envelopeMechanism_M_update (i : ι) (y : ι → ℝ) (z : ℝ) :
    (envelopeMechanism E Q).M (Function.update y i z) i = Q (Function.update y i z) i * z -
      ∫ t in (E.lo i)..z, Q (Function.update y i t) i := by
  simp only [envelopeMechanism, Function.update_self, Function.update_idem]

variable [Fintype ι]

/-- The integral in (5.15) is a bounded measurable function of the others' values. -/
theorem IsMonotoneRule.integrable_primitive (h : IsMonotoneRule E Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) :
    Integrable (fun y => ∫ t in (E.lo i)..z, Q (Function.update y i t) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  have hlo := E.lo_le hz
  have hm : Measurable fun p : (ι → ℝ) × ℝ => Q (Function.update p.1 i p.2) i :=
    (h.meas i).comp measurable_update'
  refine Integrable.of_bound (C := z - E.lo i) ?_ ?_
  · simp only [intervalIntegral.integral_of_le hlo]
    exact (hm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioc (E.lo i) z))).aestronglyMeasurable
  · filter_upwards [E.ae_isProfile] with y hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht => ?_).trans
      (by rw [one_mul, abs_of_nonneg (sub_nonneg.2 hlo)])
    rw [Set.uIoc_of_le hlo] at ht
    have := h.mem_Icc _ (Env.isProfile_update hy
      (E.Icc_subset (E.lo_mem i) hz (Set.Ioc_subset_Icc_self ht))) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2

theorem IsMonotoneRule.integrable_section (h : IsMonotoneRule E Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : Integrable (fun y => Q (Function.update y i z) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  refine Integrable.of_bound (C := 1)
    ((h.meas i).comp (measurable_update_left)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy
  have := h.mem_Icc _ hy i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

theorem envelopeMechanism_isRegular (h : IsMonotoneRule E Q) :
    (envelopeMechanism E Q).IsRegular E := by
  refine ⟨fun i z hz => h.integrable_section hz, fun i z hz => ?_⟩
  simp only [envelopeMechanism_M_update]
  exact ((h.integrable_section hz).mul_const z).sub (h.integrable_primitive hz)

omit [Fintype ι] in
/-- With the payments (5.15), the truth is optimal against almost all values of the others: the
mechanism is incentive compatible even if the agent knows the others' values. -/
theorem envelopeMechanism_exPost {i : ι} {y : ι → ℝ}
    (hy : MonotoneOn (fun t => Q (Function.update y i t) i) (E.X i)) {x z : ℝ} (hx : x ∈ E.X i)
    (hz : z ∈ E.X i) :
    Q (Function.update y i z) i * x - (envelopeMechanism E Q).M (Function.update y i z) i ≤
      Q (Function.update y i x) i * x - (envelopeMechanism E Q).M (Function.update y i x) i := by
  rw [envelopeMechanism_M_update, envelopeMechanism_M_update]
  have hint : ∀ {a b : ℝ}, a ∈ E.X i → b ∈ E.X i →
      IntervalIntegrable (fun t => Q (Function.update y i t) i) volume a b := fun ha hb =>
    (hy.mono (E.uIcc_subset ha hb)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint (E.lo_mem i) hz) (hint hz hx)
  have key : Q (Function.update y i z) i * (x - z) ≤
      ∫ t in z..x, Q (Function.update y i t) i := by
    rcases le_total z x with hzx | hxz
    · have := intervalIntegral.integral_mono_on hzx (intervalIntegrable_const (μ := volume)
        (c := Q (Function.update y i z) i)) (hint hz hx)
        fun t ht => hy hz (E.Icc_subset hz hx ht) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on hxz (hint hx hz)
        (intervalIntegrable_const (μ := volume) (c := Q (Function.update y i z) i))
        fun t ht => hy (E.Icc_subset hx hz ht) hz ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      linarith
  linarith

/-- **p. 69** (Krishna): the mechanism with the payments (5.15) is incentive compatible. -/
theorem envelopeMechanism_isIC (h : IsMonotoneRule E Q) : (envelopeMechanism E Q).IsIC E := by
  intro i x hx z hz
  have hreg := envelopeMechanism_isRegular h
  refine integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
    (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx)) ?_
  filter_upwards [h.mono i] with y hy using envelopeMechanism_exPost hy hx hz

/-- With the payments (5.15) the payoff is `E[∫ Q_i(t, X_{-i}) dt]`, the inner integral being over
`[α_i, x]`. -/
theorem envelopeMechanism_payoff (i : ι) (x : ℝ) :
    (envelopeMechanism E Q).payoff E i x =
      ∫ y, (∫ t in (E.lo i)..x, Q (Function.update y i t) i) ∂E.prior := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [envelopeMechanism_M_update]
  simp only [envelopeMechanism]
  ring

/-- With the payments (5.15) the lowest type has the payoff `0`. -/
theorem envelopeMechanism_payoff_lo (i : ι) : (envelopeMechanism E Q).payoff E i (E.lo i) = 0 := by
  rw [envelopeMechanism_payoff]
  simp

/-- **p. 69** (Krishna): `M_i(0, x_{-i}) = 0` and so `m_i(0) = 0`, if the values start at `0`. -/
theorem envelopeMechanism_m_zero {i : ι} (h0 : E.lo i = 0) :
    (∀ y, (envelopeMechanism E Q).M (Function.update y i 0) i = 0) ∧
      (envelopeMechanism E Q).m E i 0 = 0 := by
  have h : ∀ y, (envelopeMechanism E Q).M (Function.update y i 0) i = 0 := fun y => by
    rw [envelopeMechanism_M_update, h0]; simp
  exact ⟨h, by simp only [DirectMechanism.m, h, integral_zero]⟩

/-- **p. 69** (Krishna): the mechanism with the payments (5.15) is individually rational. -/
theorem envelopeMechanism_isIR (h : IsMonotoneRule E Q) : (envelopeMechanism E Q).IsIR E := by
  rw [DirectMechanism.claim_5_ir_iff (envelopeMechanism_isRegular h) (envelopeMechanism_isIC h)
    fun x hx i => (h.mem_Icc x hx i).1]
  exact fun i => (envelopeMechanism_payoff_lo i).ge

end Krishna.MechanismDesign
