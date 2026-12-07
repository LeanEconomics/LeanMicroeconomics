/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.DiscontinuousUtility
import ExpenditureMinimization.ConsumerDuality

/-!
# Sharp duality under weaker regularity

Kreps I, Problem 10.6, p. 256. Upper semicontinuity gives both demand inclusions.
Continuity and local insatiability restore different pairs of equalities, as proved
in ConsumerDuality and Semicontinuity. A two-good locally insatiable upper semicontinuous
utility disproves the reverse demand equality; continuous constant utility disproves
the consumer-side equalities without local insatiability. Together with the one-good
jump example, these give explicit failures for each relaxed regularity combination.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology

/-- A two-good upper semicontinuous utility that rewards reaching one unit of good zero. -/
noncomputable def TwoGoodJump (x : Fin 2 → ℝ) : ℝ := JumpScalar (x 0) + x 1

/-- The two-good jump utility is upper semicontinuous on the consumption domain. -/
theorem twoGoodJump_upperSemicontinuous : UpperSemicontinuousOn TwoGoodJump (nonnegOrthant 2) := by
  let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ => x 0
  have hF : Continuous F := by fun_prop
  have hJ := jumpUtility_upperSemicontinuous.comp (g := F) (t := nonnegOrthant 2) hF.continuousOn
    (fun x hx _ => hx 0)
  exact hJ.add (continuous_apply 1).continuousOn.upperSemicontinuousOn

/-- Increasing the second good slightly establishes local insatiability everywhere. -/
theorem twoGoodJump_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref TwoGoodJump) := by
  intro x hx ε hε
  let y : Fin 2 → ℝ := ![x 0, x 1 + ε / 2]
  have hy : y ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact hx 0
    · exact add_nonneg (hx 1) (half_pos hε).le
  have hd : euclidDist y x = ε / 2 := by
    simp [euclidDist, y, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
  have hu : TwoGoodJump x < TwoGoodJump y := by
    simp only [TwoGoodJump, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨y, hy, hd ▸ (half_le_self hε.le), hu.le, not_le_of_gt hu⟩

/-- The bundle using only good one minimizes expenditure for target utility one. -/
theorem twoGoodJump_minimizer :
    (![0, 1] : Fin 2 → ℝ) ∈ HicksianDemand TwoGoodJump (fun _ => 1) 1 := by
  refine ⟨⟨?_, ?_⟩, fun y hy => ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [TwoGoodJump, JumpScalar]
  · have hyu := hy.2
    simp only [TwoGoodJump, JumpScalar] at hyu
    simp only [dotProduct, Fin.sum_univ_two, one_mul]
    norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_add]
    by_cases h : 1 ≤ y 0
    · linarith [hy.1 1]
    · simpa only [ite_eq_right h, add_zero] using hyu

/-- The same bundle fails the consumer problem because the other good triggers the bonus. -/
theorem twoGoodJump_not_consumer :
    (![0, 1] : Fin 2 → ℝ) ∉ walrasianDemand TwoGoodJump (fun _ => 1) 1 := by
  intro hx
  have hz : (![1, 0] : Fin 2 → ℝ) ∈ budgetSet (fun _ => 1) 1 := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [dotProduct, Fin.sum_univ_two]
  have h := hx.2 (![1, 0] : Fin 2 → ℝ) hz
  norm_num [TwoGoodJump, JumpScalar] at h

/-- **Problem 10.6:** upper semicontinuity plus local insatiability does not preserve
the expenditure-to-consumer demand identity. -/
theorem problem_10_6_upper_demand_failure :
    HicksianDemand TwoGoodJump (fun _ => 1) 1 ≠
      walrasianDemand TwoGoodJump (fun _ => 1) (expenditure TwoGoodJump (fun _ => 1) 1) := by
  have he : expenditure TwoGoodJump (fun _ => 1) 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using expenditure_eq_of_mem twoGoodJump_minimizer
  rw [he]
  intro h
  exact twoGoodJump_not_consumer (h ▸ twoGoodJump_minimizer)

/-- **Problem 10.6:** continuous constant utility shows why the consumer-to-expenditure
identities require local insatiability. -/
theorem problem_10_6_continuous_consumer_failure :
    expenditure (fun _ : Fin 1 → ℝ => (0 : ℝ)) (fun _ => 1)
        (indirectUtility (fun _ : Fin 1 → ℝ => (0 : ℝ)) (fun _ => 1) 1) < 1 ∧
      HicksianDemand (fun _ : Fin 1 → ℝ => (0 : ℝ)) (fun _ => 1) 0 ≠
        walrasianDemand (fun _ => 0) (fun _ => 1) 1 := by
  have hx := modified_consumer_not_expenditure.2.1
  have hv := indirectUtility_eq_of_mem hx
  refine ⟨?_, ?_⟩
  · rw [hv]
    have he := proposition_10_4b_zero (fun _ : Fin 1 → ℝ => (0 : ℝ))
      (p := fun _ => 1) (fun _ => one_pos)
    change expenditure (fun _ => 0) (fun _ => 1) 0 = 0 at he
    rw [he]
    norm_num
  · intro h
    exact modified_consumer_not_expenditure.2.2 (h.symm ▸ hx)

/-- **Problem 10.6:** with upper semicontinuity alone, Hicksian demand at achieved
indirect utility is contained in the original consumer demand correspondence. -/
theorem problem_10_6_upper_consumer_subset {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    HicksianDemand u p (indirectUtility u p y) ⊆ walrasianDemand u p y := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_consumer_attained hu hp hy
  have hv := indirectUtility_eq_of_mem hx
  intro z hz
  have hzx : u x ≤ u z := by simpa only [hv] using hz.1.2
  have hcx : x ∈ empConstraintSet u (indirectUtility u p y) := ⟨hx.1.1, hv.le⟩
  exact ⟨⟨hz.1.1, (hz.2 x hcx).trans hx.1.2⟩, fun w hw => (hx.2 w hw).trans hzx⟩

/-- **Problem 10.6:** with upper semicontinuity alone, consumer demand at the expenditure
budget is contained in Hicksian demand at the original feasible target. -/
theorem problem_10_6_upper_expenditure_subset {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : (empConstraintSet u v).Nonempty) :
    walrasianDemand u p (expenditure u p v) ⊆ HicksianDemand u p v := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_expenditure_attained hu hp hv
  intro z hz
  have hxb : x ∈ budgetSet p (expenditure u p v) :=
    ⟨hx.1.1, (expenditure_eq_of_mem hx).ge⟩
  refine ⟨⟨hz.1.1, hx.1.2.trans (hz.2 x hxb)⟩, fun w hw => ?_⟩
  exact hz.1.2.trans (supportFn_le (exp_bddBelow hp _) hw)

end Kreps.ExpenditureMinimization
