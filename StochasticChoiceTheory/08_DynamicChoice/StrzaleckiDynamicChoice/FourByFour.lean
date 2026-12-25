/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDynamicChoice.JointBlockMarschak
import StrzaleckiDynamicChoice.StateDependence

/-!
# Marginality and the dynamic Block-Marschak axiom are not sufficient

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (p. 102): with more than three alternatives in
each period there are joint choice probabilities with a state-dependent random utility
representation that satisfy Marginality and the dynamic Block-Marschak axiom, but have no
(state-independent) dynamic random utility representation. The book refers to Example 2 of Chambers,
Masatlioglu and Turansick without details. The example here, with four alternatives in each period
and two equally likely types, is our own.

* Type 0 has `1 ≻ 0 ≻ 3 ≻ 2` in period 1; in period 2 it has `1 ≻ 0 ≻ 2 ≻ 3` after a choice of `0`
  or `1`, and `1 ≻ 0 ≻ 3 ≻ 2` after a choice of `2` or `3`.
* Type 1 is obtained from type 0 by exchanging `0` with `1` and `2` with `3`.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

/-- The utilities of period 1 in the example with four alternatives. -/
def fourFirst : Fin 2 → Fin 4 → ℕ := ![![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The state-dependent utilities of period 2 in the example with four alternatives. -/
def fourSecond : Fin 2 → Fin 4 → Fin 4 → ℕ :=
  ![![![2, 3, 1, 0], ![2, 3, 1, 0], ![2, 3, 0, 1], ![2, 3, 0, 1]],
    ![![3, 2, 0, 1], ![3, 2, 0, 1], ![3, 2, 1, 0], ![3, 2, 1, 0]]]

/-- The number of types that choose `x₁` from `A₁` and then `x₂` from `A₂`. -/
def fourCount (A₁ A₂ : Finset (Fin 4)) (x₁ x₂ : Fin 4) : ℕ :=
  (Finset.univ.filter fun i => (∀ y ∈ A₁, fourFirst i y ≤ fourFirst i x₁) ∧
    ∀ y ∈ A₂, fourSecond i x₁ y ≤ fourSecond i x₁ x₂).card

/-- The number of types that choose `x₁` does not depend on the later menu. -/
theorem fourCount_first : ∀ A₂ : Finset (Fin 4), A₂.Nonempty → ∀ A₁, ∀ x₁ ∈ A₁,
    ∑ x₂ ∈ A₂, fourCount A₁ A₂ x₁ x₂ = fourCount A₁ {0} x₁ 0 := by
  decide +kernel

/-- The number of types that choose `x₂` in period 2 does not depend on the first menu. -/
theorem fourCount_second : ∀ A₁ : Finset (Fin 4), A₁.Nonempty → ∀ A₂, ∀ x₂ ∈ A₂,
    ∑ x₁ ∈ A₁, fourCount A₁ A₂ x₁ x₂ = fourCount {0} A₂ 0 x₂ := by
  decide +kernel

/-- If `d` is never chosen from `{c, d}` after `b` from `{a, b}`, then almost surely it is not true
that `b` is at least as good as `a` and `d` at least as good as `c`. -/
theorem DRURep.ae_not_of_eq_zero {X₁ X₂ Ω : Type*} [DecidableEq X₁] [DecidableEq X₂]
    [MeasurableSpace Ω] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₂ → ℝ} {ρ : JointSCF X₁ X₂}
    (h : DRURep P U₁ U₂ ρ) {a b : X₁} {c d : X₂} (h0 : ρ.P {a, b} {c, d} b d = 0) :
    ∀ᵐ ω ∂P, ¬ (U₁ ω a ≤ U₁ ω b ∧ U₂ ω c ≤ U₂ ω d) := by
  have := h.isProb
  rw [h.prob_eq _ _ b (by simp) d (by simp), measureReal_eq_zero_iff] at h0
  have h1 : ∀ᵐ ω ∂P, ω ∉ argmaxEvent U₁ {a, b} b ∩ argmaxEvent U₂ {c, d} d :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with ω hω hle
  refine hω ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hle.1
    · rw [Finset.mem_singleton.1 hy]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hle.2
    · rw [Finset.mem_singleton.1 hy]

/-- **With four alternatives in each period, Marginality and the dynamic Block-Marschak axiom do not
imply dynamic random utility** (Strzalecki, p. 102), not even together with a state-dependent
representation. Joint Supermodularity holds as well. -/
theorem claim_7_2_four_by_four : ∃ ρ : JointSCF (Fin 4) (Fin 4), HasSDRU ρ ∧ Marginality ρ ∧
    JointBlockMarschak ρ ∧ JointSupermodularity ρ ∧ ¬ HasDRU ρ := by
  obtain ⟨ρ, hs, h⟩ := exists_finite_sdru (ι := Fin 2) (w := fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num) fourFirst fourSecond (by decide) (by decide)
  have hc : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂,
      ρ.P A₁ A₂ x₁ x₂ = fourCount A₁ A₂ x₁ x₂ * (1 / 2) := by
    intro A₁ A₂ x₁ hx₁ x₂ hx₂
    rw [h A₁ A₂ x₁ hx₁ x₂ hx₂, Finset.sum_const, nsmul_eq_mul, fourCount]
    congr
  have hb := claim_7_2_joint_blockMarschak hs
  refine ⟨ρ, hs, ⟨fun A₁ x₁ hx₁ A₂ B₂ => ?_, fun A₂ x₂ hx₂ A₁ B₁ => ?_⟩, hb,
    claim_7_2_blockMarschak_supermodular hb, ?_⟩
  · have key : ∀ C : Menu (Fin 4), ∑ x₂ ∈ C.1, ρ.P A₁ C.1 x₁ x₂ =
        fourCount A₁ {0} x₁ 0 * (1 / 2) := fun C => by
      rw [Finset.sum_congr rfl fun x₂ hx₂ => hc A₁ C.1 x₁ hx₁ x₂ hx₂, ← Finset.sum_mul,
        ← Nat.cast_sum, fourCount_first C.1 C.2 A₁ x₁ hx₁]
    exact (key A₂).trans (key B₂).symm
  · have key : ∀ C : Menu (Fin 4), ∑ x₁ ∈ C.1, ρ.P C.1 A₂ x₁ x₂ =
        fourCount {0} A₂ 0 x₂ * (1 / 2) := fun C => by
      rw [Finset.sum_congr rfl fun x₁ hx₁ => hc C.1 A₂ x₁ hx₁ x₂ hx₂, ← Finset.sum_mul,
        ← Nat.cast_sum, fourCount_second C.1 C.2 A₂ x₂ hx₂]
    exact (key A₁).trans (key B₁).symm
  · rintro ⟨Ω, m, P, U₁, U₂, hr⟩
    have := hr.isProb
    have z : ∀ a b c d : Fin 4, fourCount {a, b} {c, d} b d = 0 →
        ∀ᵐ ω ∂P, ¬ (U₁ ω a ≤ U₁ ω b ∧ U₂ ω c ≤ U₂ ω d) := fun a b c d h0 =>
      hr.ae_not_of_eq_zero (by rw [hc _ _ b (by simp) d (by simp), h0, Nat.cast_zero, zero_mul])
    have hF : ∀ᵐ ω ∂P, False := by
      filter_upwards [z 0 1 1 0 (by decide), z 1 0 0 1 (by decide), z 0 1 2 3 (by decide),
        z 1 0 3 2 (by decide), z 2 3 3 2 (by decide), z 3 2 2 3 (by decide),
        z 2 3 1 0 (by decide), z 3 2 0 1 (by decide)] with ω h1 h2 h3 h4 h5 h6 h7 h8
      rcases le_total (U₁ ω 0) (U₁ ω 1) with t1 | t1
      · have t3 : U₂ ω 0 ≤ U₂ ω 1 := (le_total _ _).resolve_right fun t => h1 ⟨t1, t⟩
        have t4 : U₂ ω 3 ≤ U₂ ω 2 := (le_total _ _).resolve_left fun t => h3 ⟨t1, t⟩
        rcases le_total (U₁ ω 2) (U₁ ω 3) with t2 | t2
        · exact h5 ⟨t2, t4⟩
        · exact h8 ⟨t2, t3⟩
      · have t3 : U₂ ω 1 ≤ U₂ ω 0 := (le_total _ _).resolve_right fun t => h2 ⟨t1, t⟩
        have t4 : U₂ ω 2 ≤ U₂ ω 3 := (le_total _ _).resolve_right fun t => h4 ⟨t1, t⟩
        rcases le_total (U₁ ω 2) (U₁ ω 3) with t2 | t2
        · exact h7 ⟨t2, t3⟩
        · exact h6 ⟨t2, t4⟩
    exact IsProbabilityMeasure.ne_zero P (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))

end Strzalecki.DynamicChoice
