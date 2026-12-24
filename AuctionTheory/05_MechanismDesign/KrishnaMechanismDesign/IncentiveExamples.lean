/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import KrishnaMechanismDesign.DirectMechanisms
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Two imprecise statements of §5.1

Krishna, *Auction Theory*, pp. 64-65 and the note on absolute continuity on p. 83.

* `isIC_iff_monotone_printed_false`: "a mechanism is incentive compatible if and only if the
  associated `q_i` is nondecreasing" (p. 65) is false without the payoff formula (5.7). The correct
  statement is `DirectMechanism.isIC_iff`.
* `convex_absolutelyContinuous_printed_false`: "every convex function is absolutely continuous"
  (p. 83) is false on a closed interval, because a convex function can jump at an end point.
  `payoff_absolutelyContinuous`: the equilibrium payoff function of an incentive compatible
  mechanism is absolutely continuous, which is what the text needs.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-- **p. 65** (Krishna), as printed, is false: one buyer with a value uniform on `[0, 1]` always
gets the object and pays what he reports. Then `q = 1` is nondecreasing, but reporting `0` is better
than the truth, so the mechanism is not incentive compatible. -/
theorem isIC_iff_monotone_printed_false :
    ∃ (E : Env (Fin 1)) (K : DirectMechanism (Fin 1)), K.IsRegular E ∧
      K.FeasibleOn E (saleAlloc (Fin 1)) ∧ (∀ i, MonotoneOn (K.q E i) (E.X i)) ∧ ¬ K.IsIC E := by
  let E : Env (Fin 1) := Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos
  let K : DirectMechanism (Fin 1) := ⟨fun _ _ => 1, fun x i => x i⟩
  have := E.isProbabilityMeasure_prior
  have h01 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ∈ E.X 0 := fun z hz => by
    change z ∈ closedSupport ((1 : ℝ) : EReal)
    rwa [closedSupport_coe]
  have hint : ∀ x z, K.interimPayoff E 0 x z = x - z := fun x z => by
    simp [K, DirectMechanism.interimPayoff]
  refine ⟨E, K, ⟨fun i z _ => by simp [K], fun i z _ => by simp [K]⟩, fun x _ => ?_,
    fun i => ?_, fun h => ?_⟩
  · exact ⟨fun _ => zero_le_one, by simp [K]⟩
  · intro x _ y _ _
    simp [K, DirectMechanism.q]
  · have h1 := h 0 1 (h01 1 (by simp)) 0 (h01 0 (by simp))
    rw [DirectMechanism.payoff, hint, hint] at h1
    norm_num at h1

/-- **p. 83** (Krishna), as printed, is false: the function that is `0` on `[0, 1)` and `1` at `1`
is convex on `[0, 1]` but not absolutely continuous there. -/
theorem convex_absolutelyContinuous_printed_false :
    ∃ U : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 1) U ∧ ¬ AbsolutelyContinuousOnInterval U 0 1 := by
  refine ⟨fun x => if x < 1 then 0 else 1, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩,
    fun h => ?_⟩
  · simp only [smul_eq_mul]
    rcases lt_or_ge (a * x + b * y) 1 with h | h
    · simp only [h, ↓reduceIte]
      split_ifs <;> simp [ha, hb, add_nonneg]
    · have h1 : a * x ≤ a := mul_le_of_le_one_right ha hx.2
      have h2 : b * y ≤ b := mul_le_of_le_one_right hb hy.2
      simp only [not_lt.2 h, ↓reduceIte]
      have h3 : a * (if x < 1 then (0 : ℝ) else 1) = a := by
        split_ifs with hx1
        · rcases ha.eq_or_lt with h0 | h0
          · simp [← h0]
          · have := mul_lt_mul_of_pos_left hx1 h0
            linarith
        · simp
      have h4 : b * (if y < 1 then (0 : ℝ) else 1) = b := by
        split_ifs with hy1
        · rcases hb.eq_or_lt with h0 | h0
          · simp [← h0]
          · have := mul_lt_mul_of_pos_left hy1 h0
            linarith
        · simp
      rw [h3, h4, hab]
  · have hc := h.continuousOn
    rw [Set.uIcc_of_le zero_le_one] at hc
    have h1 : Filter.Tendsto (fun x : ℝ => if x < 1 then (0 : ℝ) else 1) (nhdsWithin 1 (Set.Iio 1))
        (nhds 1) := by
      have h2 := hc 1 (by simp)
      simp only [ContinuousWithinAt, lt_irrefl, ↓reduceIte] at h2
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one' ℝ)]
      exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
    have h3 : Filter.Tendsto (fun x : ℝ => if x < 1 then (0 : ℝ) else 1)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Set.mem_Iio.1 hx]
    exact one_ne_zero (tendsto_nhds_unique h1 h3)

/-- **pp. 64, 83** (Krishna), corrected: the equilibrium payoff function of an incentive compatible
mechanism with bounded `q_i` is absolutely continuous on every compact interval of values, end
points included. -/
theorem payoff_absolutelyContinuous {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Env ι}
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} {B : NNReal}
    (hB : ∀ z ∈ E.X i, |K.q E i z| ≤ B) {a b : ℝ} (ha : a ∈ E.X i) (hb : b ∈ E.X i) :
    AbsolutelyContinuousOnInterval (K.payoff E i) a b := by
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := B) ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact hIC.payoff_lipschitz hK hB (E.uIcc_subset ha hb hy) (E.uIcc_subset ha hb hx)

end Krishna.MechanismDesign
