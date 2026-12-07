/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Selecting every efficient imputation by a strictly increasing welfare functional

Kreps I, Problem 8.5, p. 195, and the converse discussion on p. 178. The explicit
functional is defined on the entire finite-dimensional utility space. A finite feasible
set also admits a continuous piecewise-linear strictly increasing functional.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*} [Fintype H]

/-- Total shortfall below the distinguished utility imputation. -/
def WelfareDeficit (a v : H → ℝ) : ℝ := ∑ h, max (a h - v h) 0

/-- Total utility gain relative to the distinguished imputation. -/
def WelfareGain (a v : H → ℝ) : ℝ := ∑ h, (v h - a h)

/-- Shortfalls are nonnegative. -/
theorem welfareDeficit_nonneg (a v : H → ℝ) : 0 ≤ WelfareDeficit a v :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Zero shortfall is equivalent to weak improvement for every household. -/
theorem welfareDeficit_zero_iff (a v : H → ℝ) : WelfareDeficit a v = 0 ↔ a ≤ v := by
  rw [WelfareDeficit, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  simp only [Finset.mem_univ, forall_const, max_eq_right_iff, sub_nonpos]
  rfl

/-- Increasing all utilities can only decrease the shortfall. -/
theorem welfareDeficit_antitone (a : H → ℝ) : Antitone (WelfareDeficit a) := by
  intro v w hvw
  exact Finset.sum_le_sum fun h _ => max_le_max (sub_le_sub_left (hvw h) _) le_rfl

/-- Total gain strictly increases with a strict coordinatewise improvement. -/
theorem welfareGain_strictMono (a : H → ℝ) : StrictMono (WelfareGain a) := by
  intro v w hvw
  have hs := positive_weighted_sum_strictMono (H := H) (a := fun _ => 1)
    (fun _ => zero_lt_one) hvw
  simpa [WelfareGain, Finset.sum_sub_distrib] using sub_lt_sub_right hs (∑ h, a h)

/-- A welfare functional separating the distinguished imputation from every nondominator. -/
noncomputable def SeparatingWelfare (a v : H → ℝ) : ℝ :=
  if 0 < WelfareDeficit a v then
    -WelfareDeficit a v * Real.exp (-WelfareGain a v) else WelfareGain a v

/-- The distinguished imputation has welfare zero. -/
theorem separatingWelfare_self (a : H → ℝ) : SeparatingWelfare a a = 0 := by
  simp [SeparatingWelfare, WelfareDeficit, WelfareGain]

/-- The separating welfare functional is strictly increasing on the whole utility space. -/
theorem separatingWelfare_strictMono (a : H → ℝ) : StrictMono (SeparatingWelfare a) := by
  intro v w hvw
  have hd := welfareDeficit_antitone a hvw.le
  have hg := welfareGain_strictMono a hvw
  by_cases hw : 0 < WelfareDeficit a w
  · have hv : 0 < WelfareDeficit a v := hw.trans_le hd
    simp only [SeparatingWelfare, ite_eq_left hv, ite_eq_left hw]
    have he : Real.exp (-WelfareGain a w) < Real.exp (-WelfareGain a v) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hg)
    have hm := mul_lt_mul_of_pos_left he hw
    have hm' := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-WelfareGain a v)).le
    nlinarith
  · have hwd : WelfareDeficit a w = 0 := le_antisymm (not_lt.mp hw)
      (welfareDeficit_nonneg a w)
    have hwa := (welfareDeficit_zero_iff a w).mp hwd
    have hgw : 0 ≤ WelfareGain a w := Finset.sum_nonneg fun h _ => sub_nonneg.mpr (hwa h)
    by_cases hv : 0 < WelfareDeficit a v
    · simp only [SeparatingWelfare, ite_eq_left hv, ite_eq_right hw]
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) (Real.exp_pos _)).trans_le hgw
    · simpa only [SeparatingWelfare, ite_eq_right hv, ite_eq_right hw] using hg

/-- At an efficient point, a feasible vector with zero shortfall equals that point's imputation. -/
theorem efficient_zero_deficit {A : Set X} {u : H → X → ℝ} {x y : X}
    (hx : ParetoEfficient (fun h => UtilityPref (u h)) A x) (hy : y ∈ A)
    (hd : WelfareDeficit (UtilityImputation u x) (UtilityImputation u y) = 0) :
    UtilityImputation u y = UtilityImputation u x := by
  have hle := (welfareDeficit_zero_iff _ _).mp hd
  apply le_antisymm
  · intro h
    by_contra hn
    apply hx.2 y hy
    exact (paretoDominates_utility_iff u y x).mpr ⟨hle, h, lt_of_not_ge hn⟩
  · exact hle

omit [Fintype H] in
/-- **Problem 8.5**, every efficient point maximizes an explicit strictly increasing functional. -/
theorem problem_8_5 [Finite H] {A : Set X} {u : H → X → ℝ} {x : X}
    (hx : ParetoEfficient (fun h => UtilityPref (u h)) A x) :
    ∃ W : (H → ℝ) → ℝ, StrictMono W ∧
      ∀ y ∈ A, W (UtilityImputation u y) ≤ W (UtilityImputation u x) := by
  let := Fintype.ofFinite H
  refine ⟨SeparatingWelfare (UtilityImputation u x), separatingWelfare_strictMono _, ?_⟩
  intro y hy
  rw [separatingWelfare_self]
  by_cases hd : 0 < WelfareDeficit (UtilityImputation u x) (UtilityImputation u y)
  · simp only [SeparatingWelfare, ite_eq_left hd]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.exp_pos _).le
  · have hz := le_antisymm (not_lt.mp hd) (welfareDeficit_nonneg _ _)
    rw [efficient_zero_deficit hx hy hz, separatingWelfare_self]

/-- Continuous penalty functional for finite feasible sets. -/
def PenaltyWelfare (a : H → ℝ) (M : ℝ) (v : H → ℝ) : ℝ :=
  WelfareGain a v - M * WelfareDeficit a v

/-- Nonnegative shortfall penalties preserve strict monotonicity. -/
theorem penaltyWelfare_strictMono (a : H → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    StrictMono (PenaltyWelfare a M) := by
  intro v w hvw
  have h1 := welfareGain_strictMono a hvw
  have h2 := mul_le_mul_of_nonneg_left (welfareDeficit_antitone a hvw.le) hM
  dsimp [PenaltyWelfare]
  linarith

/-- The finite-menu welfare construction is continuous on the whole utility space. -/
theorem penaltyWelfare_continuous (a : H → ℝ) (M : ℝ) : Continuous (PenaltyWelfare a M) := by
  unfold PenaltyWelfare WelfareGain WelfareDeficit
  fun_prop

omit [Fintype H] in
/-- **Discussion following Proposition 8.9**, finite menus admit continuous selectors. -/
theorem finite_efficient_continuous_welfare [Finite H] {A : Set X} (hA : A.Finite)
    {u : H → X → ℝ} {x : X} (hx : ParetoEfficient (fun h => UtilityPref (u h)) A x) :
    ∃ W : (H → ℝ) → ℝ, Continuous W ∧ StrictMono W ∧
      ∀ y ∈ A, W (UtilityImputation u y) ≤ W (UtilityImputation u x) := by
  classical
  let := Fintype.ofFinite H
  let a := UtilityImputation u x
  let M := ∑ y ∈ hA.toFinset,
    max (WelfareGain a (UtilityImputation u y) / WelfareDeficit a (UtilityImputation u y)) 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨PenaltyWelfare a M, penaltyWelfare_continuous a M,
    penaltyWelfare_strictMono a hM, ?_⟩
  intro y hy
  have hself : PenaltyWelfare a M (UtilityImputation u x) = 0 := by
    simp [PenaltyWelfare, WelfareGain, WelfareDeficit, a]
  rw [hself]
  by_cases hd : 0 < WelfareDeficit a (UtilityImputation u y)
  · have hb : WelfareGain a (UtilityImputation u y) / WelfareDeficit a (UtilityImputation u y)
        ≤ M := by
      apply (le_max_left _ (0 : ℝ)).trans
      apply Finset.single_le_sum (f := fun z =>
        max (WelfareGain a (UtilityImputation u z) / WelfareDeficit a (UtilityImputation u z)) 0)
      · exact fun _ _ => le_max_right _ _
      · exact hA.mem_toFinset.mpr hy
    have hm := (div_le_iff₀ hd).mp hb
    exact sub_nonpos.mpr hm
  · have hz := le_antisymm (not_lt.mp hd) (welfareDeficit_nonneg _ _)
    have he := efficient_zero_deficit hx hy hz
    rw [he, hself]

end Kreps.SocialChoiceEfficiency
