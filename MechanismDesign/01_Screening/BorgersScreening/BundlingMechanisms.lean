/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.NonlinearReduction

/-!
# Bundling: mechanisms and the seller's revenue

Börgers, Section 2.4, pp. 27-29. A seller has two indivisible goods, `A` and `B`, of value zero to
her. The buyer's utility is `I_A v_A + I_B v_B - t`, (2.41), and `(v_A, v_B)` is uniform on
`[0, 1]²`. This module defines the direct mechanisms, possibly random, and expresses expected
revenue through the buyer's utility `u`: it is the integral of `u` over the edges `v_A = 1` and
`v_B = 1` minus three times the integral of `u` over the square.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The unit square of valuations `(v_A, v_B)`. -/
def bundlingSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- A direct mechanism for two goods: the probabilities `qA`, `qB` of obtaining each good and the
expected transfer `t`, as functions of the reported valuations. Because utility is additive only
these two marginal probabilities matter. -/
structure BundlingMechanism where
  qA : ℝ × ℝ → ℝ
  qB : ℝ × ℝ → ℝ
  t : ℝ × ℝ → ℝ
  qA_mem : ∀ v ∈ bundlingSquare, qA v ∈ Set.Icc (0 : ℝ) 1
  qB_mem : ∀ v ∈ bundlingSquare, qB v ∈ Set.Icc (0 : ℝ) 1
  qA_meas : AEStronglyMeasurable qA (volume.restrict bundlingSquare)
  qB_meas : AEStronglyMeasurable qB (volume.restrict bundlingSquare)

/-- The buyer's utility under truthful reporting, (2.41) in expectation. -/
def BundlingMechanism.u (m : BundlingMechanism) (v : ℝ × ℝ) : ℝ :=
  v.1 * m.qA v + v.2 * m.qB v - m.t v

/-- Incentive compatibility. -/
def BundlingMechanism.IC (m : BundlingMechanism) : Prop :=
  ∀ v ∈ bundlingSquare, ∀ v' ∈ bundlingSquare,
    v.1 * m.qA v' + v.2 * m.qB v' - m.t v' ≤ m.u v

/-- Individual rationality. -/
def BundlingMechanism.IR (m : BundlingMechanism) : Prop := ∀ v ∈ bundlingSquare, 0 ≤ m.u v

/-- Expected revenue under the uniform distribution on the unit square. -/
noncomputable def BundlingMechanism.revenue (m : BundlingMechanism) : ℝ :=
  ∫ v in bundlingSquare, m.t v

/-- The uniform distribution on the square is the product of those on the sides. -/
theorem bundling_measure : (volume : Measure (ℝ × ℝ)).restrict bundlingSquare =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, bundlingSquare, Measure.volume_eq_prod]

/-- Slope bounds of the utility in the first valuation. -/
theorem BundlingMechanism.IC.slopeA {m : BundlingMechanism} (h : m.IC) {x x' y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x' - x) * m.qA (x, y) ≤ m.u (x', y) - m.u (x, y) ∧
      m.u (x', y) - m.u (x, y) ≤ (x' - x) * m.qA (x', y) := by
  have h1 := h (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩
  have h2 := h (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩
  simp only [BundlingMechanism.u] at h1 h2 ⊢
  constructor <;> linarith

/-- Slope bounds of the utility in the second valuation. -/
theorem BundlingMechanism.IC.slopeB {m : BundlingMechanism} (h : m.IC) {x y y' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    (y' - y) * m.qB (x, y) ≤ m.u (x, y') - m.u (x, y) ∧
      m.u (x, y') - m.u (x, y) ≤ (y' - y) * m.qB (x, y') := by
  have h1 := h (x, y') ⟨hx, hy'⟩ (x, y) ⟨hx, hy⟩
  have h2 := h (x, y) ⟨hx, hy⟩ (x, y') ⟨hx, hy'⟩
  simp only [BundlingMechanism.u] at h1 h2 ⊢
  constructor <;> linarith

/-- The utility increases in the first valuation with slope between zero and one. -/
theorem BundlingMechanism.IC.lipA {m : BundlingMechanism} (h : m.IC) {x x' y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxx : x ≤ x') : 0 ≤ m.u (x', y) - m.u (x, y) ∧ m.u (x', y) - m.u (x, y) ≤ x' - x := by
  obtain ⟨h1, h2⟩ := h.slopeA hx hx' hy
  have h3 := mul_nonneg (sub_nonneg.2 hxx) (m.qA_mem (x, y) ⟨hx, hy⟩).1
  have h4 := mul_le_mul_of_nonneg_left (m.qA_mem (x', y) ⟨hx', hy⟩).2 (sub_nonneg.2 hxx)
  constructor <;> linarith

/-- The utility increases in the second valuation with slope between zero and one. -/
theorem BundlingMechanism.IC.lipB {m : BundlingMechanism} (h : m.IC) {x y y' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1)
    (hyy : y ≤ y') : 0 ≤ m.u (x, y') - m.u (x, y) ∧ m.u (x, y') - m.u (x, y) ≤ y' - y := by
  obtain ⟨h1, h2⟩ := h.slopeB hx hy hy'
  have h3 := mul_nonneg (sub_nonneg.2 hyy) (m.qB_mem (x, y) ⟨hx, hy⟩).1
  have h4 := mul_le_mul_of_nonneg_left (m.qB_mem (x, y') ⟨hx, hy'⟩).2 (sub_nonneg.2 hyy)
  constructor <;> linarith

/-- The utility of an incentive-compatible mechanism is continuous on the square. -/
theorem BundlingMechanism.IC.continuousOn {m : BundlingMechanism} (h : m.IC) :
    ContinuousOn m.u bundlingSquare := by
  have hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |m.u (x, y) - m.u (x', y)| ≤ |x - x'| := by
    intro x hx x' hx' y hy
    rcases le_total x x' with hl | hl
    · have := h.lipA hx hx' hy hl
      rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
    · have := h.lipA hx' hx hy hl
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
      |m.u (x, y) - m.u (x, y')| ≤ |y - y'| := by
    intro x hx y hy y' hy'
    rcases le_total y y' with hl | hl
    · have := h.lipB hx hy hy' hl
      rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
    · have := h.lipB hx hy' hy hl
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  have hL : LipschitzOnWith 2 m.u bundlingSquare := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    have h1 := hA x hx x' hx' y hy
    have h2 := hB x' hx' y hy y' hy'
    have h3 := abs_sub_le (m.u (x, y)) (m.u (x', y)) (m.u (x', y'))
    have h4 : |x - x'| ≤ dist (x, y) (x', y') := le_max_left _ _
    have h5 : |y - y'| ≤ dist (x, y) (x', y') := le_max_right _ _
    rw [Real.dist_eq, NNReal.coe_ofNat]
    linarith
  exact hL.continuousOn

/-- Integration by parts on `[0, 1]`: if `p` is increasing and nonnegative and `U` has slopes
between the values of `p`, then `∫ x p(x) dx = U(1) - ∫ U`. -/
theorem bundling_parts {p U : ℝ → ℝ} (hp : MonotoneOn p (Set.Icc 0 1))
    (hp0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p x)
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      (y - x) * p x ≤ U y - U x ∧ U y - U x ≤ (y - x) * p y) :
    ∫ x in Set.Icc 0 1, x * p x = U 1 - ∫ x in Set.Icc 0 1, U x := by
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF := MWG.MechanismDesign.integral_eq_of_slope_bounds hp hU
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hpi : IntegrableOn p (Set.Icc 0 1) := hp.integrableOn_isCompact isCompact_Icc
  have hii : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable p volume a b :=
    fun a ha b hb => (hpi.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hUm : MonotoneOn U (Set.Icc 0 1) := fun x hx y hy hxy => by
    have := (hU x hx y hy hxy).1
    have := mul_nonneg (sub_nonneg.2 hxy) (hp0 x hx)
    linarith
  have hUi : IntegrableOn U (Set.Icc 0 1) := hUm.integrableOn_isCompact isCompact_Icc
  have hs := nonlinear_swap (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (g := fun _ => 1) (f := p)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => zero_le_one) (hae hp0)
    (Filter.Eventually.of_forall fun _ => (integrable_const (1 : ℝ)).integrableOn) hpi
  have e1 : (fun θ => (∫ _ in Set.Iic θ, (1 : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) * p θ)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun θ => θ * p θ := hae fun θ hθ => by
    beta_reduce
    rw [nonlinear_integral_Iic (nonlinearTypeSet_Icc zero_le_one) (fun _ => (1 : ℝ)) hθ]
    simp
  have e2 : (fun x => (1 : ℝ) * ∫ θ in Set.Ici x, p θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x => U 1 - U x := hae fun x hx => by
    have h2 : Set.Ici x ∩ Set.Icc 0 1 = Set.Icc x 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hx.1.trans hz.1, hz.2⟩⟩
    beta_reduce
    rw [Measure.restrict_restrict measurableSet_Ici, h2, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.2, one_mul, hF 1 h1m, hF x hx,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 ⟨le_rfl, zero_le_one⟩ x hx)
        (hii x hx 1 h1m)]
    ring
  have hi : Integrable (fun x => U 1 - U x) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const _).sub hUi
  have hs2 := hs.2 (hs.1.2 (hi.congr e2.symm))
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_sub (integrable_const _) hUi] at hs2
  rw [hs2]
  simp

/-- **Revenue in terms of the buyer's utility.** For an incentive-compatible mechanism, expected
revenue is `∫ u(1, y) dy + ∫ u(x, 1) dx - 3 ∫∫ u`. In particular it depends only on the
buyer's utility. -/
theorem bundling_revenue_eq {m : BundlingMechanism} (h : m.IC) :
    m.revenue = (∫ y in Set.Icc 0 1, m.u (1, y)) + (∫ x in Set.Icc 0 1, m.u (x, 1)) -
      3 * ∫ v in bundlingSquare, m.u v := by
  have hsm : MeasurableSet bundlingSquare := measurableSet_Icc.prod measurableSet_Icc
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict bundlingSquare) := by
    rw [bundling_measure]
    infer_instance
  have hui : IntegrableOn m.u bundlingSquare :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hb : ∀ (q z : ℝ × ℝ → ℝ), (∀ v ∈ bundlingSquare, q v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v ∈ bundlingSquare, z v ∈ Set.Icc (0 : ℝ) 1) → Measurable z →
      AEStronglyMeasurable q (volume.restrict bundlingSquare) →
      IntegrableOn (fun v => z v * q v) bundlingSquare := by
    intro q z hq hz hzm hqm
    refine Integrable.of_bound (hzm.aestronglyMeasurable.mul hqm) 1 ?_
    refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hz v hv).1 (hq v hv).1)]
    exact (mul_le_of_le_one_left (hq v hv).1 (hz v hv).2).trans (hq v hv).2
  have hAi := hb m.qA Prod.fst m.qA_mem (fun v hv => hv.1) measurable_fst m.qA_meas
  have hBi := hb m.qB Prod.snd m.qB_mem (fun v hv => hv.2) measurable_snd m.qB_meas
  have h0 : m.revenue = (∫ v in bundlingSquare, v.1 * m.qA v) +
      (∫ v in bundlingSquare, v.2 * m.qB v) - ∫ v in bundlingSquare, m.u v := by
    have hAB : IntegrableOn (fun v => v.1 * m.qA v + v.2 * m.qB v) bundlingSquare := hAi.add hBi
    rw [← integral_add hAi hBi, ← integral_sub hAB hui]
    refine setIntegral_congr_fun hsm fun v _ => ?_
    simp only [BundlingMechanism.u]
    ring
  have hrow : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc 0 1, x * m.qA (x, y) =
      m.u (1, y) - ∫ x in Set.Icc 0 1, m.u (x, y) := by
    intro y hy
    refine bundling_parts (p := fun x => m.qA (x, y)) (U := fun x => m.u (x, y)) ?_
      (fun x hx => (m.qA_mem _ ⟨hx, hy⟩).1) fun x hx x' hx' _ => h.slopeA hx hx' hy
    intro x hx x' hx' hxx
    rcases hxx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := h.slopeA hx hx' hy
      exact le_of_mul_le_mul_left (this.1.trans this.2) (sub_pos.2 hlt)
  have hcol : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc 0 1, y * m.qB (x, y) =
      m.u (x, 1) - ∫ y in Set.Icc 0 1, m.u (x, y) := by
    intro x hx
    refine bundling_parts (p := fun y => m.qB (x, y)) (U := fun y => m.u (x, y)) ?_
      (fun y hy => (m.qB_mem _ ⟨hx, hy⟩).1) fun y hy y' hy' _ => h.slopeB hx hy hy'
    intro y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := h.slopeB hx hy hy'
      exact le_of_mul_le_mul_left (this.1.trans this.2) (sub_pos.2 hlt)
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgA : IntegrableOn (fun y => m.u (1, y)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun y hy => ⟨h1m, hy⟩).integrableOn_compact isCompact_Icc
  have hgB : IntegrableOn (fun x => m.u (x, 1)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, h1m⟩).integrableOn_compact isCompact_Icc
  unfold IntegrableOn at hAi hBi hui
  rw [h0]
  rw [bundling_measure] at hAi hBi hui ⊢
  rw [integral_prod_symm _ hAi, integral_prod _ hBi]
  have h1 : ∫ y in Set.Icc 0 1, ∫ x in Set.Icc 0 1, x * m.qA (x, y) =
      (∫ y in Set.Icc 0 1, m.u (1, y)) - ∫ v, m.u v ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [integral_prod_symm _ hui, ← integral_sub hgA hui.integral_prod_right]
    exact setIntegral_congr_fun measurableSet_Icc hrow
  have h2 : ∫ x in Set.Icc 0 1, ∫ y in Set.Icc 0 1, y * m.qB (x, y) =
      (∫ x in Set.Icc 0 1, m.u (x, 1)) - ∫ v, m.u v ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [integral_prod _ hui, ← integral_sub hgB hui.integral_prod_left]
    exact setIntegral_congr_fun measurableSet_Icc hcol
  simp only at h1 h2 ⊢
  rw [h1, h2]
  ring

end Borgers.Screening
