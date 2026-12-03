/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.RevealedDemand

/-!
# SARP does not imply Walras' law

Kreps I, Section 11.7, p. 285. A one-good instance of the stated globally satiated,
strictly convex preference has utility `u(x) = -x`. Its satiation point is zero,
which is the unique optimum at every nonnegative income. SARP holds, but Walras'
law fails at every positive income.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice

/-- A continuous one-good utility globally satiated at the origin. -/
def satiatedUtility (x : Fin 1 → ℝ) : ℝ := -x 0

/-- The satiation example is continuous. -/
theorem satiatedUtility_continuous : Continuous satiatedUtility := by
  unfold satiatedUtility
  fun_prop

/-- The origin is the unique global satiation point on the consumption domain. -/
theorem satiatedUtility_unique_maximum {x : Fin 1 → ℝ} (hx : x ∈ nonnegOrthant 1) :
    satiatedUtility x ≤ satiatedUtility 0 ∧
      (satiatedUtility x = satiatedUtility 0 ↔ x = 0) := by
  refine ⟨by simpa [satiatedUtility] using neg_nonpos.mpr (hx 0), ?_⟩
  constructor
  · intro he
    have h0 : x 0 = 0 := by simpa [satiatedUtility] using he
    ext i
    fin_cases i
    exact h0
  · rintro rfl
    rfl

/-- The satiated preference is strictly convex, as required by the book's counterexample. -/
theorem satiatedUtility_strictlyConvex :
    PrefStrictlyConvex (nonnegOrthant 1) (utilityPref satiatedUtility) := by
  intro x _ y _ z _ hy hz hyz a ha ha1
  have hy0 : y 0 ≤ x 0 := neg_le_neg_iff.mp hy
  have hz0 : z 0 ≤ x 0 := neg_le_neg_iff.mp hz
  have hne : y 0 ≠ z 0 := by
    intro he
    apply hyz
    ext i
    fin_cases i
    exact he
  have hlt : a * y 0 + (1 - a) * z 0 < x 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hxy : 0 < x 0 - y 0 := sub_pos.mpr (h.trans_le hz0)
      have hgood := mul_pos ha hxy
      have hother := mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hz0)
      nlinarith
    · have hxz : 0 < x 0 - z 0 := sub_pos.mpr (h.trans_le hy0)
      have hgood := mul_pos (sub_pos.mpr ha1) hxz
      have hother := mul_nonneg ha.le (sub_nonneg.mpr hy0)
      nlinarith
  change -x 0 ≤ -(a * y 0 + (1 - a) * z 0) ∧
    ¬ -(a * y 0 + (1 - a) * z 0) ≤ -x 0
  constructor <;> linarith

/-- Zero is the unique utility-maximizing bundle at every feasible income. -/
theorem satiatedUtility_demand {p : Fin 1 → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    walrasianDemand satiatedUtility p y = {0} := by
  ext x
  change (x ∈ budgetSet p y ∧ ∀ z ∈ budgetSet p y, satiatedUtility z ≤ satiatedUtility x) ↔
    x = 0
  constructor
  · intro hx
    exact (satiatedUtility_unique_maximum hx.1.1).2.mp
      (le_antisymm (satiatedUtility_unique_maximum hx.1.1).1
        (hx.2 0 (zero_mem_budgetSet p hy)))
  · rintro rfl
    exact ⟨zero_mem_budgetSet p hy, fun z hz => (satiatedUtility_unique_maximum hz.1).1⟩

/-- **Section 11.7:** continuous strictly convex preferences can satisfy SARP and violate
Walras' law because they have a global satiation point. -/
theorem sarp_does_not_imply_walrasLaw :
    Continuous satiatedUtility ∧
      PrefStrictlyConvex (nonnegOrthant 1) (utilityPref satiatedUtility) ∧
      (∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand satiatedUtility p y = {0}) ∧
      DemandSARP (fun _ _ => (0 : Fin 1 → ℝ)) ∧
      ¬WalrasLaw (fun _ _ => (0 : Fin 1 → ℝ)) := by
  refine ⟨satiatedUtility_continuous, satiatedUtility_strictlyConvex,
    fun _ _ _ hy => satiatedUtility_demand hy,
    demandSARP_of_unique_utility (fun _ _ _ hy => satiatedUtility_demand hy), ?_⟩
  intro hW
  have he := hW (fun _ => 1) 1 ⟨fun _ => one_pos, one_pos⟩
  norm_num at he

end Kreps.ClassicDemandTheory
