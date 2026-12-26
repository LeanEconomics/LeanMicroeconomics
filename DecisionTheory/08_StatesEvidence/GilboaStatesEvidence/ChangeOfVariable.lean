/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Indifference and changes of variable

Gilboa, p. 25. Knowing nothing about `X` in `[0, 1]` is knowing nothing about `X ^ α`, but at most
one of these variables can be uniform. This module proves that claim for all exponents, the general
fact behind it (the only increasing change of variable that keeps the uniform law is the identity),
and the three answers of Bertrand's paradox (footnote 8). The book names the paradox without stating
the question; the usual one is used: how likely is a random chord of the unit circle to be longer
than the side `√3` of the inscribed equilateral triangle?
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev uniformUnit : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem uniformUnit_Iic {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit (Set.Iic t) = ENNReal.ofReal t := by
  rw [uniformUnit, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) t from ?_]
  · simp
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ht.2⟩

/-- **Only the identity keeps the uniform law** (behind Gilboa, p. 25). If `X` is uniform on
`[0, 1]` and `g` is a strictly increasing map of `[0, 1]` into itself such that `g X` is uniform
too, then `g x = x` on `[0, 1]`. -/
theorem claim_4_1_2_increasing_change {g : ℝ → ℝ} (hg : Measurable g)
    (hmono : StrictMonoOn g (Set.Icc 0 1)) (hmaps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1))
    (hunif : uniformUnit.map g = uniformUnit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : g x = x := by
  have h1 : uniformUnit.map g (Set.Iic (g x)) = ENNReal.ofReal x := by
    rw [Measure.map_apply hg measurableSet_Iic, ← uniformUnit_Iic hx, uniformUnit,
      Measure.restrict_apply (hg measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact and_congr_left fun hy ↦ hmono.le_iff_le hy hx
  rw [hunif, uniformUnit_Iic (hmaps hx)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (hmaps hx).1 hx.1).1 h1

/-- **The variables `X ^ α` are functions of one another** (Gilboa, p. 25): on `[0, 1]`, the
variable `X ^ β` is recovered from `X ^ α` by a power, and conversely. -/
theorem claim_4_1_2_one_to_one {α β x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x ^ β = (x ^ α) ^ (β / α) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

/-- **At most one of the variables `X ^ α` is uniform** (Gilboa, p. 25). For a random variable `X`
with values in `[0, 1]` and exponents `α, β > 0`, if `X ^ α` and `X ^ β` are both uniform on
`[0, 1]` then `α = β`. -/
theorem claim_4_1_2_at_most_one_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hX01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h1 : μ.map (fun ω ↦ X ω ^ α) = uniformUnit)
    (h2 : μ.map (fun ω ↦ X ω ^ β) = uniformUnit) : α = β := by
  have hpos : 0 < β / α := div_pos hβ hα
  have hg : Measurable fun x : ℝ ↦ x ^ (β / α) := measurable_id.pow_const _
  have h3 : uniformUnit.map (fun x : ℝ ↦ x ^ (β / α)) = uniformUnit := by
    rw [← h1, Measure.map_map hg (hX.pow_const _)]
    conv_rhs => rw [h1, ← h2]
    congr 1
    funext ω
    exact (claim_4_1_2_one_to_one hα (hX01 ω).1).symm
  have hhalf : ((1 : ℝ) / 2) ^ (β / α) = 1 / 2 := by
    refine claim_4_1_2_increasing_change hg ?_ ?_ h3 (by norm_num)
    · exact fun x hx y _ hxy ↦ Real.rpow_lt_rpow hx.1 hxy hpos
    · exact fun x hx ↦ ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hpos.le⟩
  have h4 : β / α = 1 := by
    refine (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 ?_
    rw [hhalf, Real.rpow_one]
  rw [div_eq_one_iff_eq hα.ne'] at h4
  exact h4.symm

/-- **`X` and `X²`** (Gilboa, p. 25): they are not both uniform on `[0, 1]`. -/
theorem claim_4_1_2_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (hX01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ¬ (μ.map X = uniformUnit ∧ μ.map (fun ω ↦ X ω ^ 2) = uniformUnit) := by
  rintro ⟨h1, h2⟩
  have := claim_4_1_2_at_most_one_uniform hX hX01 (α := 1) (β := 2) (by norm_num) (by norm_num)
    (by simpa using h1) (by simpa using h2)
  norm_num at this

/-- **The law of `X²`** when `X` is uniform (Gilboa, p. 25): it puts probability `√t` on
`[0, t]`. -/
theorem claim_4_1_2_square_law {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit.map (fun x ↦ x ^ 2) (Set.Iic t) = ENNReal.ofReal √t := by
  have hs : √t ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.2 ht.2⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, ← uniformUnit_Iic hs, uniformUnit,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply measurableSet_Iic]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
  exact and_congr_left fun hy ↦ (Real.le_sqrt hy.1 ht.1).symm

/-- **Each of them can be the uniform one** (Gilboa, p. 25). For every `α > 0` there is a random
variable in `[0, 1]` whose power `X ^ α` is uniform, so the choice of `α` is arbitrary. -/
theorem claim_4_1_2_each_can_be_uniform {α : ℝ} (hα : 0 < α) :
    ∃ X : Set.Icc (0 : ℝ) 1 → ℝ, Measurable X ∧ (∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (Measure.comap Subtype.val (volume : Measure ℝ)).map (fun ω ↦ X ω ^ α) = uniformUnit := by
  refine ⟨fun ω ↦ (ω : ℝ) ^ α⁻¹, measurable_subtype_coe.pow_const _, fun ω ↦
    ⟨Real.rpow_nonneg ω.2.1 _, Real.rpow_le_one ω.2.1 ω.2.2 (by positivity)⟩, ?_⟩
  have h : (fun ω : Set.Icc (0 : ℝ) 1 ↦ ((ω : ℝ) ^ α⁻¹) ^ α) = Subtype.val := by
    funext ω
    exact Real.rpow_inv_rpow ω.2.1 hα.ne'
  rw [h]
  exact map_comap_subtype_coe measurableSet_Icc _

/-- **Bertrand's paradox, random end points** (Gilboa, footnote 8, p. 25). With one end point fixed
and the angle to the other uniform on `[0, 2π]`, the chord is longer than `√3` with probability
`1 / 3`. -/
theorem claim_4_bertrand_endpoints :
    volume.real {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        √3 < ‖Complex.exp (Complex.I * θ) - 1‖} /
      volume.real (Set.Icc 0 (2 * Real.pi)) = 1 / 3 := by
  have hpi := Real.pi_pos
  have hset : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
      √3 < ‖Complex.exp (Complex.I * θ) - 1‖} =
        Set.Ioo (2 * Real.pi / 3) (4 * Real.pi / 3) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    have key : ∀ x ∈ Set.Icc 0 (Real.pi / 2), (√3 / 2 < Real.sin x ↔ Real.pi / 3 < x) := by
      intro x hx
      rw [← Real.sin_pi_div_three]
      exact Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩
        ⟨by linarith [hx.1], hx.2⟩
    have hnorm : 0 ≤ θ → θ ≤ 2 * Real.pi →
        ‖Complex.exp (Complex.I * θ) - 1‖ = 2 * Real.sin (θ / 2) := by
      intro h1 h2
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hnorm h1 h2] at h3
      rcases le_total θ Real.pi with h | h
      · have := (key (θ / 2) ⟨by linarith, by linarith⟩).1 (by linarith)
        constructor <;> linarith
      · have := (key (Real.pi - θ / 2) ⟨by linarith, by linarith⟩).1
          (by rw [Real.sin_pi_sub]; linarith)
        constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ θ := by linarith
      have h4 : θ ≤ 2 * Real.pi := by linarith
      refine ⟨⟨h3, h4⟩, ?_⟩
      rw [hnorm h3 h4]
      rcases le_total θ Real.pi with h | h
      · have := (key (θ / 2) ⟨by linarith, by linarith⟩).2 (by linarith)
        linarith
      · have := (key (Real.pi - θ / 2) ⟨by linarith, by linarith⟩).2 (by linarith)
        rw [Real.sin_pi_sub] at this
        linarith
  rw [hset, Real.volume_real_Ioo, Real.volume_real_Icc, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  field_simp
  ring

/-- The chord of the unit circle at distance `d` from the centre is longer than `√3` exactly when
`d < 1 / 2`. -/
theorem bertrand_chord_iff {d : ℝ} (hd : 0 ≤ d) : √3 < 2 * √(1 - d ^ 2) ↔ d < 1 / 2 := by
  have h2 : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : √3 < 2 * √(1 - d ^ 2) ↔ (3 : ℝ) < 4 * (1 - d ^ 2) := by
    rw [h2, ← Real.sqrt_mul (by norm_num), Real.sqrt_lt_sqrt_iff (by norm_num)]
  rw [h3]
  constructor <;> intro h <;> nlinarith

/-- **Bertrand's paradox, random distance** (Gilboa, footnote 8, p. 25). With the distance of the
chord from the centre uniform on `[0, 1]`, the chord is longer than `√3` with probability
`1 / 2`. -/
theorem claim_4_bertrand_distance :
    volume.real {d : ℝ | d ∈ Set.Icc 0 1 ∧ √3 < 2 * √(1 - d ^ 2)} /
      volume.real (Set.Icc (0 : ℝ) 1) = 1 / 2 := by
  have hset : {d : ℝ | d ∈ Set.Icc 0 1 ∧ √3 < 2 * √(1 - d ^ 2)} = Set.Ico 0 (1 / 2) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, (bertrand_chord_iff h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, (bertrand_chord_iff h1).2 h2⟩
  rw [hset, Real.volume_real_Ico, Real.volume_real_Icc]
  norm_num

/-- **Bertrand's paradox, random midpoint** (Gilboa, footnote 8, p. 25). With the midpoint of the
chord uniform on the unit disc, the chord is longer than `√3` with probability `1 / 4`. -/
theorem claim_4_bertrand_midpoint :
    volume.real {z : ℂ | ‖z‖ < 1 ∧ √3 < 2 * √(1 - ‖z‖ ^ 2)} /
      volume.real {z : ℂ | ‖z‖ < 1} = 1 / 4 := by
  have h1 : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by
    ext z
    simp
  have h2 : {z : ℂ | ‖z‖ < 1 ∧ √3 < 2 * √(1 - ‖z‖ ^ 2)} = Metric.ball 0 (1 / 2) := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [bertrand_chord_iff (norm_nonneg z)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
  rw [h1, h2, measureReal_def, measureReal_def, Complex.volume_ball, Complex.volume_ball]
  have hpi := Real.pi_pos
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  field_simp
  norm_num

end Gilboa.StatesEvidence
