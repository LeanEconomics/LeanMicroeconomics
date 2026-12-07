/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.Semicontinuity

/-!
# Duality failures with upper semicontinuous utility

Kreps I, Problems 10.4 and 10.6, p. 256. The explicit utility x + 1{x ≥ 1} is
normalized, unbounded, upper semicontinuous and locally insatiable, but discontinuous.
All targets in [1,2] have the same expenditure and minimizing bundle. Thus binding
utility, strict increase of expenditure and the reverse utility identity fail even
when upper semicontinuity and local insatiability both hold. This is a separate
regularity counterexample; it does not claim to implement Figure 10.2.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology

/-- A strictly increasing scalar utility with one upward jump. -/
noncomputable def JumpScalar (t : ℝ) : ℝ := t + if 1 ≤ t then 1 else 0

/-- The one-good jump example, extended to the ambient commodity space. -/
noncomputable def JumpUtility (x : Fin 1 → ℝ) : ℝ := JumpScalar (x 0)

/-- The upward jump preserves strict monotonicity. -/
theorem jumpScalar_strictMono : StrictMono JumpScalar := by
  intro x y hxy
  unfold JumpScalar
  split_ifs <;> linarith

/-- The jump utility is upper semicontinuous on the whole consumption domain. -/
theorem jumpUtility_upperSemicontinuous : UpperSemicontinuousOn JumpUtility (nonnegOrthant 1) := by
  apply (upperSemicontinuousOn_iff_isClosed_hypograph (exp_isClosed_nonnegOrthant 1)).mpr
  have heq : {z : (Fin 1 → ℝ) × ℝ | z.1 ∈ nonnegOrthant 1 ∧ z.2 ≤ JumpUtility z.1} =
      {z | 0 ≤ z.1 0 ∧ z.2 ≤ z.1 0} ∪ {z | 1 ≤ z.1 0 ∧ z.2 ≤ z.1 0 + 1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, nonnegOrthant, Fin.forall_fin_one,
      JumpUtility, JumpScalar]
    split_ifs with h₁
    · constructor
      · intro hz
        exact Or.inr ⟨h₁, hz.2⟩
      · intro hz
        rcases hz with hz | hz
        · exact ⟨hz.1, by linarith [hz.2]⟩
        · exact ⟨by linarith [hz.1], hz.2⟩
    · constructor
      · intro hz
        exact Or.inl ⟨hz.1, by simpa only [add_zero] using hz.2⟩
      · intro hz
        rcases hz with hz | hz
        · exact ⟨hz.1, by simpa only [add_zero] using hz.2⟩
        · exact False.elim (h₁ hz.1)
  rw [heq]
  have hc : Continuous (fun z : (Fin 1 → ℝ) × ℝ => z.1 0) := by fun_prop
  exact ((isClosed_le continuous_const hc).inter (isClosed_le continuous_snd hc)).union
    ((isClosed_le continuous_const hc).inter (isClosed_le continuous_snd (hc.add_const 1)))

/-- The jump utility is locally insatiable, including at the origin and jump point. -/
theorem jumpUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 1) (utilityPref JumpUtility) := by
  intro x hx ε hε
  let y : Fin 1 → ℝ := fun i => x i + ε / 2
  have hy : y ∈ nonnegOrthant 1 := fun i => add_nonneg (hx i) (half_pos hε).le
  have hd : euclidDist y x = ε / 2 := by
    simp only [euclidDist, y, Fin.sum_univ_one, add_sub_cancel_left,
      Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
  have hu : JumpUtility x < JumpUtility y := jumpScalar_strictMono (by dsimp [y]; linarith)
  exact ⟨y, hy, hd ▸ (half_le_self hε.le), hu.le, not_le_of_gt hu⟩

/-- Every target is exceeded, so the example has the unbounded utility normalization
of Problems 10.3–10.4. -/
theorem jumpUtility_unbounded (v : ℝ) : ∃ x ∈ nonnegOrthant 1, v < JumpUtility x := by
  let x : Fin 1 → ℝ := fun _ => max v 1 + 1
  have hx : 1 ≤ x 0 := by dsimp [x]; linarith [le_max_right v 1]
  refine ⟨x, fun _ => by dsimp [x]; linarith [le_max_right v 1], ?_⟩
  simp only [JumpUtility, JumpScalar, ite_eq_left hx]
  dsimp [x]
  linarith [le_max_left v 1]

/-- All targets in the jump interval have the same unique minimizing bundle. -/
theorem jumpUtility_hicksian {v : ℝ} (hv₁ : 1 ≤ v) (hv₂ : v ≤ 2) :
    HicksianDemand JumpUtility (fun _ => 1) v = {fun _ => 1} := by
  have hc : empConstraintSet JumpUtility v = {x : Fin 1 → ℝ | 1 ≤ x 0} := by
    ext x
    simp only [empConstraintSet, Set.mem_ofPred_eq, nonnegOrthant, Fin.forall_fin_one,
      JumpUtility, JumpScalar]
    split_ifs with h₁
    · constructor
      · intro _
        exact h₁
      · intro hx
        exact ⟨by linarith, by linarith⟩
    · constructor
      · intro hx
        exact False.elim (h₁ (by linarith [hx.2]))
      · intro hx
        exact False.elim (h₁ hx)
  ext x
  change (x ∈ empConstraintSet JumpUtility v ∧
    ∀ y ∈ empConstraintSet JumpUtility v, (fun _ => (1 : ℝ)) ⬝ᵥ x ≤
      (fun _ => (1 : ℝ)) ⬝ᵥ y) ↔ x ∈ ({fun _ => (1 : ℝ)} : Set (Fin 1 → ℝ))
  rw [hc]
  simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_one, one_mul,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    have hle := hmin (fun _ => 1) le_rfl
    have he : x 0 = 1 := le_antisymm hle hx
    ext i
    fin_cases i
    exact he
  · rintro rfl
    exact ⟨le_rfl, fun _ hy => hy⟩

/-- Expenditure is constant throughout the utility jump despite local insatiability. -/
theorem jumpUtility_expenditure {v : ℝ} (hv₁ : 1 ≤ v) (hv₂ : v ≤ 2) :
    expenditure JumpUtility (fun _ => 1) v = 1 := by
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ∈ HicksianDemand JumpUtility (fun _ => 1) v := by
    rw [jumpUtility_hicksian hv₁ hv₂]
    exact Set.mem_singleton _
  simpa [dotProduct] using expenditure_eq_of_mem hx

/-- The consumer spends one at the jump point and obtains utility two. -/
theorem jumpUtility_indirect : indirectUtility JumpUtility (fun _ => 1) 1 = 2 := by
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ∈ walrasianDemand JumpUtility (fun _ => 1) 1 := by
    refine ⟨⟨fun _ => zero_le_one, by simp [dotProduct]⟩, fun y hy => ?_⟩
    have hy₀ : y 0 ≤ 1 := by simpa [dotProduct] using hy.2
    exact jumpScalar_strictMono.monotone hy₀
  rw [indirectUtility_eq_of_mem hx]
  norm_num [JumpUtility, JumpScalar]

/-- **Problems 10.4 and 10.6:** even upper semicontinuity and local insatiability do not
give binding target utility, strictly increasing expenditure, or the reverse utility identity. -/
theorem jumpUtility_failures :
    JumpUtility (fun _ => 1) ≠ (3 / 2 : ℝ) ∧
      expenditure JumpUtility (fun _ => 1) 1 = expenditure JumpUtility (fun _ => 1) 2 ∧
      indirectUtility JumpUtility (fun _ => 1)
        (expenditure JumpUtility (fun _ => 1) (3 / 2)) ≠ (3 / 2 : ℝ) := by
  refine ⟨by norm_num [JumpUtility, JumpScalar], ?_, ?_⟩
  · rw [jumpUtility_expenditure le_rfl (by norm_num),
      jumpUtility_expenditure (by norm_num) le_rfl]
  · rw [jumpUtility_expenditure (by norm_num) (by norm_num), jumpUtility_indirect]
    norm_num

/-- The counterexample satisfies the book's zero-utility normalization. -/
theorem jumpUtility_zero : JumpUtility 0 = 0 := by norm_num [JumpUtility, JumpScalar]

/-- The failure is genuinely a failure of continuity, not of local insatiability. -/
theorem jumpUtility_not_continuous : ¬ContinuousOn JumpUtility (nonnegOrthant 1) := by
  intro hu
  have hv : AdmissibleTarget JumpUtility 2 :=
    ⟨by rw [jumpUtility_zero]; norm_num, jumpUtility_unbounded 2⟩
  have hs := proposition_10_4c_utility hu (p := fun _ => 1) (fun _ => one_pos)
    (v := 1) (by rw [jumpUtility_zero]; norm_num) hv (by norm_num)
  have he := jumpUtility_failures.2.1
  exact (ne_of_lt hs) he

end Kreps.ExpenditureMinimization
