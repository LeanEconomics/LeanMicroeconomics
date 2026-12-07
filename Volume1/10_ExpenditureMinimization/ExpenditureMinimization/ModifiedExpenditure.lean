/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.JacksonRecovery
import ExpenditureMinimization.ConsumerDuality

/-!
# Expenditure using a reference consumption bundle

Kreps I, Problem 10.9, p. 257. The reference-bundle function is attained, jointly
continuous, homogeneous and concave in prices, and nondecreasing in prices and the
reference bundle. At every positive price it represents the original preferences,
so it is ordinally invariant and quasiconcave in the reference bundle. Positive-price
inequalities recover the exact weak preference contour. Equality with reference cost
characterizes consumer optimality, and the unique minimizing bundle is the price
gradient. Every theorem states the regularity assumptions it actually uses.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- **Problem 10.9:** expenditure with a reference bundle rather than a utility target. -/
noncomputable def ModifiedExpenditure (u : (Fin k → ℝ) → ℝ) (p x : Fin k → ℝ) : ℝ :=
  expenditure u p (u x)

/-- Every reference bundle supplies an admissible target for monotone locally insatiable utility. -/
theorem reference_target_admissible {u : (Fin k → ℝ) → ℝ}
    (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) : AdmissibleTarget u (u x) :=
  ⟨hm (fun _ => le_rfl) hx hx, locallyNonsatiated_globallyInsatiable hl x hx⟩

/-- **Problem 10.9:** expenditure is attained at every reference bundle. -/
theorem modifiedExpenditure_attained {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k) :
    ∃ z ∈ HicksianDemand u p (u x), p ⬝ᵥ z = ModifiedExpenditure u p x := by
  obtain ⟨z, hz⟩ := exercise_3_E_3 hu hp ⟨x, hx, le_rfl⟩
  exact ⟨z, hz, (expenditure_eq_of_mem hz).symm⟩

/-- **Problem 10.9:** reference expenditure is homogeneous of degree one and concave in prices. -/
theorem modifiedExpenditure_price_shape (u : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    HD1OnPos (fun p => ModifiedExpenditure u p x) ∧
      ConcaveOn ℝ (posPrices k) (fun p => ModifiedExpenditure u p x) ∧
      MonotoneOnPos (fun p => ModifiedExpenditure u p x) :=
  ⟨fun p _ _ ha => proposition_10_4a u p (u x) ha, proposition_10_4d u (u x),
    fun _ _ hp hpq => proposition_10_4c_prices u hp hpq (u x)⟩

/-- **Problem 10.9:** the modified expenditure function is jointly continuous in prices
and reference consumption, including zero-coordinate reference bundles. -/
theorem modifiedExpenditure_continuous {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    ContinuousOn (fun z : (Fin k → ℝ) × (Fin k → ℝ) => ModifiedExpenditure u z.1 z.2)
      {z | StrictlyPositive z.1 ∧ z.2 ∈ nonnegOrthant k} := by
  have hmap : ContinuousOn (fun z : (Fin k → ℝ) × (Fin k → ℝ) => (z.1, u z.2))
      {z | StrictlyPositive z.1 ∧ z.2 ∈ nonnegOrthant k} :=
    continuous_fst.continuousOn.prodMk
      (hu.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  have hc := (proposition_10_3b_value hu hl).comp
    (f := fun z : (Fin k → ℝ) × (Fin k → ℝ) => (z.1, u z.2)) hmap
    (fun z hz => ⟨hz.1, reference_target_admissible hm hl hz.2⟩)
  exact hc

/-- **Problem 10.9:** at each fixed positive price, modified expenditure represents
exactly the original weak preference over reference bundles. -/
theorem modifiedExpenditure_order {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p x y : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k) (hy : y ∈ nonnegOrthant k) :
    ModifiedExpenditure u p x ≤ ModifiedExpenditure u p y ↔ u x ≤ u y := by
  constructor
  · intro h
    by_contra hn
    have hs := proposition_10_4c_utility hu hp (reference_target_admissible hm hl hy).1
      (reference_target_admissible hm hl hx) (lt_of_not_ge hn)
    exact (not_le_of_gt hs) h
  · intro h
    rcases h.eq_or_lt with he | hlt
    · simp only [ModifiedExpenditure, he, le_refl]
    · exact (proposition_10_4c_utility hu hp (reference_target_admissible hm hl hx).1
        (reference_target_admissible hm hl hy) hlt).le

/-- **Problem 10.9:** actual utility magnitudes disappear under an increasing relabeling
or any other utility representation of the same reference comparisons. -/
theorem modifiedExpenditure_ordinal_invariance {u w : (Fin k → ℝ) → ℝ}
    (huw : ∀ x ∈ nonnegOrthant k, ∀ y ∈ nonnegOrthant k, u x ≤ u y ↔ w x ≤ w y)
    (p : Fin k → ℝ) {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    ModifiedExpenditure u p x = ModifiedExpenditure w p x := by
  have heq : empConstraintSet u (u x) = empConstraintSet w (w x) := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1, (huw x hx y hy.1).mp hy.2⟩
    · intro hy
      exact ⟨hy.1, (huw x hx y hy.1).mpr hy.2⟩
  unfold ModifiedExpenditure expenditure
  rw [heq]

/-- **Problem 10.9:** modified expenditure never exceeds the cost of the reference bundle. -/
theorem modifiedExpenditure_le_cost (u : (Fin k → ℝ) → ℝ) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k) :
    ModifiedExpenditure u p x ≤ p ⬝ᵥ x := supportFn_le (exp_bddBelow hp _) ⟨hx, le_rfl⟩

/-- **Problem 10.9:** equality with reference cost characterizes an optimal consumer bundle. -/
theorem modifiedExpenditure_eq_cost_iff {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k) :
    ModifiedExpenditure u p x = p ⬝ᵥ x ↔ x ∈ walrasianDemand u p (p ⬝ᵥ x) := by
  rw [← problem_10_8 hu hl hp hx]
  constructor
  · intro he
    refine ⟨⟨hx, le_rfl⟩, fun y hy => ?_⟩
    rw [← he]
    exact supportFn_le (exp_bddBelow hp _) hy
  · intro hm
    exact expenditure_eq_of_mem hm

/-- **Problem 10.9:** all positive-price inequalities recover the exact weak preference
contour of a continuous monotone quasiconcave reference utility. -/
theorem modifiedExpenditure_contour_recovery {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {x y : Fin k → ℝ}
    (hx : x ∈ nonnegOrthant k) (hy : y ∈ nonnegOrthant k) :
    u x ≤ u y ↔ ∀ p, StrictlyPositive p → ModifiedExpenditure u p x ≤ p ⬝ᵥ y := by
  have heq := regular_utility_real_contour hu hq hm (reference_target_admissible hm hl hx)
  have hmem := Set.ext_iff.mp heq y
  simpa only [empConstraintSet, RecoveredContour, recoveredSet, Set.mem_ofPred_eq,
    hy, true_and, ModifiedExpenditure] using hmem

/-- **Problem 10.9:** the zero reference bundle has zero modified expenditure. -/
theorem modifiedExpenditure_zero (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : ModifiedExpenditure u p 0 = 0 := proposition_10_4b_zero u hp

/-- **Problem 10.9:** modified expenditure is nondecreasing in the reference bundle. -/
theorem modifiedExpenditure_reference_monotone {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : MonotoneOn (ModifiedExpenditure u p) (nonnegOrthant k) :=
  fun _ hx _ hy hxy => (modifiedExpenditure_order hu hm hl hp hx hy).mpr (hm hx hy hxy)

/-- **Problem 10.9:** fixed-price modified expenditure is a quasiconcave representation
of the same preferences over reference bundles. -/
theorem modifiedExpenditure_reference_quasiconcave {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u) (hm : MonotoneOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : QuasiconcaveOn ℝ (nonnegOrthant k) (ModifiedExpenditure u p) := by
  intro r x hx y hy a b ha hb hab
  have hz := convex_nonnegOrthant k hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  rcases le_total (u x) (u y) with hxy | hyx
  · have hc := hq (u x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hxy⟩ ha hb hab
    exact hx.2.trans ((modifiedExpenditure_order hu hm hl hp hx.1 hz).mpr hc.2)
  · have hc := hq (u y) ⟨hx.1, hyx⟩ ⟨hy.1, le_rfl⟩ ha hb hab
    exact hy.2.trans ((modifiedExpenditure_order hu hm hl hp hy.1 hz).mpr hc.2)

/-- **Problem 10.9:** a unique modified minimizer is the gradient in prices. -/
theorem modifiedExpenditure_shephard {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p x z : Fin k → ℝ}
    (hp : StrictlyPositive p) (hz : HicksianDemand u p (u x) = {z}) :
    HasFDerivAt (fun q => ModifiedExpenditure u q x) (dualityDotCLM z) p :=
  proposition_10_6 hu hp hz

end Kreps.ExpenditureMinimization
