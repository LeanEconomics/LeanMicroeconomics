/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LiteralLogDemand

/-!
# A one-good nonsmooth-utility counterexample

Kreps I, Problem 11.2, p. 287 asks for an example, with the hint to use one good.
The utility constructed here is `t + max 0 (t - 1)`. It is continuous and
strictly increasing, hence locally nonsatiated, and has unique actual demand
`y/p` at every positive price and nonnegative income. Despite this simple
demand, actual indirect utility is nondifferentiable both in income and in
price at unit price and income. An absolute-value identity proves the kink;
the price result uses the reciprocal change of variable. This is a constructed
solution to the exercise, not a utility formula printed in the book.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- Every strictly increasing one-good utility has the unique affordable maximum y/p. -/
theorem oneGood_demand {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin 1 → ℝ} {y : ℝ} (hp : 0 < p 0) (hy : 0 ≤ y) :
    walrasianDemand (fun x => f (x 0)) p y = {fun _ => y / p 0} := by
  have hx : (fun _ : Fin 1 => y / p 0) ∈ budgetSet p y := by
    constructor
    · intro i; exact div_nonneg hy hp.le
    · simp [dotProduct, mul_div_cancel₀ _ hp.ne']
  have hz (z : Fin 1 → ℝ) (hz : z ∈ budgetSet p y) : z 0 ≤ y / p 0 := by
    apply (le_div_iff₀ hp).mpr
    simpa [dotProduct, mul_comm] using hz.2
  ext z
  constructor
  · intro hm
    have he : z 0 = y / p 0 := le_antisymm (hz z hm.1) (hf.le_iff_le.mp (hm.2 _ hx))
    apply Set.mem_singleton_iff.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using he
  · rintro rfl
    exact ⟨hx, fun z hz' => hf.monotone (hz z hz')⟩

/-- The actual optimized value of a strictly increasing one-good utility is f(y/p). -/
theorem oneGood_indirect {f : ℝ → ℝ} (hf : StrictMono f)
    {p : Fin 1 → ℝ} {y : ℝ} (hp : 0 < p 0) (hy : 0 ≤ y) :
    indirectUtility (fun x => f (x 0)) p y = f (y / p 0) := by
  apply indirectUtility_eq_of_mem (x := fun _ => y / p 0)
  rw [oneGood_demand hf hp hy]
  rfl

/-- Strictly increasing one-good utility is locally nonsatiated, including at the origin. -/
theorem oneGood_locallyNonsatiated {f : ℝ → ℝ} (hf : StrictMono f) :
    LocallyNonsatiated (nonnegOrthant 1) (utilityPref (fun x => f (x 0))) := by
  intro x hx ε hε
  refine ⟨fun _ => x 0 + ε, ?_, ?_, ?_⟩
  · intro i; exact add_nonneg (hx 0) hε.le
  · unfold euclidDist
    rw [Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    simp
  · have h := hf (show x 0 < x 0 + ε by linarith)
    exact ⟨h.le, not_le.mpr h⟩

/-- A continuous increasing utility with a kink at one, constructed for Problem 11.2. -/
noncomputable def kinkValue (t : ℝ) : ℝ := t + max 0 (t - 1)

/-- The constructed kinked utility is strictly increasing on the real line. -/
theorem kinkValue_strictMono : StrictMono kinkValue := by
  intro a b hab
  have hm : max 0 (a - 1) ≤ max 0 (b - 1) := max_le_max le_rfl (by linarith)
  unfold kinkValue
  linarith

/-- The constructed kinked utility is continuous. -/
theorem kinkValue_continuous : Continuous kinkValue := by unfold kinkValue; fun_prop

/-- An absolute-value identity isolates the kink at one. -/
theorem kinkValue_abs (t : ℝ) : 2 * kinkValue t - 3 * t + 1 = |t - 1| := by
  unfold kinkValue
  by_cases h : t ≤ 1
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right (by linarith), abs_of_pos (by linarith)]; ring

/-- The constructed utility is not differentiable at its positive kink. -/
theorem kinkValue_not_differentiable : ¬ DifferentiableAt ℝ kinkValue 1 := by
  intro h
  have hh : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) 1 := by
    simpa only [Pi.sub_apply, id_eq, kinkValue_abs] using
      ((h.const_mul 2).sub (differentiableAt_id.const_mul 3)).add_const 1
  have hh' : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) (0 + 1) := by simpa using hh
  have ha := hh'.comp 0 (differentiableAt_id.add_const 1)
  simp only [Function.comp_def, add_sub_cancel_right] at ha
  exact not_differentiableAt_abs_zero ha

/-- Actual indirect utility is not differentiable in income at unit price and income. -/
theorem kink_indirect_income :
    ¬ DifferentiableAt ℝ (fun y => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => 1) y) 1 := by
  intro h
  apply kinkValue_not_differentiable
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
  symm
  simpa using oneGood_indirect kinkValue_strictMono (p := fun _ => 1)
    (by norm_num : (0 : ℝ) < 1) hy.le

/-- Actual indirect utility is not differentiable in price at unit price and income. -/
theorem kink_indirect_price :
    ¬ DifferentiableAt ℝ (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => p) 1) 1 := by
  intro h
  have hi : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) 1 :=
    differentiableAt_id.inv (by norm_num)
  have h' : DifferentiableAt ℝ
      (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
        (fun _ => p) 1) ((1 : ℝ)⁻¹) := by simpa using h
  have hc := h'.comp 1 hi
  apply kinkValue_not_differentiable
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  symm
  simpa using oneGood_indirect kinkValue_strictMono (p := fun _ => t⁻¹)
    (inv_pos.mpr ht) (by norm_num : (0 : ℝ) ≤ 1)

/-- Problem 11.2: continuous locally nonsatiated utility and unique demand coexist with both
value-function kinks. -/
theorem problem_11_2_counterexample :
    Continuous (fun x : Fin 1 → ℝ => kinkValue (x 0)) ∧
    LocallyNonsatiated (nonnegOrthant 1) (utilityPref (fun x => kinkValue (x 0))) ∧
    (∀ (p : Fin 1 → ℝ) (y : ℝ), 0 < p 0 → 0 ≤ y →
      walrasianDemand (fun x => kinkValue (x 0)) p y = {fun _ => y / p 0}) ∧
    ¬ DifferentiableAt ℝ (fun y => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => 1) y) 1 ∧
    ¬ DifferentiableAt ℝ (fun p => indirectUtility (fun x : Fin 1 → ℝ => kinkValue (x 0))
      (fun _ => p) 1) 1 :=
  ⟨kinkValue_continuous.comp (continuous_apply 0),
    oneGood_locallyNonsatiated kinkValue_strictMono,
    fun _ _ hp hy => oneGood_demand kinkValue_strictMono hp hy,
    kink_indirect_income, kink_indirect_price⟩

end Kreps.ClassicDemandTheory
