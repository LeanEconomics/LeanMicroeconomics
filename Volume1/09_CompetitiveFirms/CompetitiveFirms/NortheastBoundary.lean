/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProfitEnvelope
import Mathlib.Analysis.Convex.Mul

/-!
# Efficient segments, supporting prices and differentiability

Kreps, p. 221. An efficient straight segment need not have a strictly positive
supporting price, even for closed convex free-disposal technology satisfying the
recession condition. The explicit three-good example distinguishes nonnegative
support from support in the open price domain. The positive-price interpretation
of the informal converse therefore needs a supporting-price qualification.

The remaining claims are proved without a convexity assumption on the technology:
a supported midpoint makes both endpoints optimal, all their convex combinations
are subgradients, and distinct endpoints imply nondifferentiability wherever profit
is locally finite. See docs/corrections.md for the precise scope.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- A closed convex disposal technology with an efficient segment supported only at zero input
prices. -/
def BoundarySegmentTechnology : Set (Fin 3 → ℝ) :=
  {z | z 0 ≤ 1 ∧ z 1 ≤ 1 ∧ z 2 ≤ -(max 0 (z 0 + z 1)) ^ 2}

/-- The efficient line segment (t, -t, 0) used to examine the converse discussion on p. 221. -/
def boundaryPlan (t : ℝ) : Fin 3 → ℝ := ![t, -t, 0]

/-- The whole line segment between t = -1 and t = 1 is technologically feasible. -/
theorem boundaryPlan_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boundaryPlan t ∈ BoundarySegmentTechnology := by
  change t ≤ 1 ∧ -t ≤ 1 ∧ 0 ≤ -(max 0 (t + -t)) ^ 2
  refine ⟨ht.2, by linarith [ht.1], ?_⟩
  norm_num

/-- No feasible plan weakly dominates a point on the segment unless it is that point. -/
theorem boundaryPlan_efficient {t : ℝ} {w : Fin 3 → ℝ}
    (hw : w ∈ BoundarySegmentTechnology) (hle : boundaryPlan t ≤ w) :
    w = boundaryPlan t := by
  have h0 : t ≤ w 0 := hle 0
  have h1 : -t ≤ w 1 := hle 1
  have h2 : 0 ≤ w 2 := hle 2
  have hm : 0 ≤ w 0 + w 1 := by linarith
  have hquad := hw.2.2
  rw [max_eq_right hm] at hquad
  have hs : w 0 + w 1 = 0 := by nlinarith [sq_nonneg (w 0 + w 1)]
  ext i
  fin_cases i
  · change w 0 = t
    linarith
  · change w 1 = -t
    linarith
  · change w 2 = 0
    nlinarith [sq_nonneg (w 0 + w 1)]

/-- Every point in the central segment fails to maximize profit at every strictly positive
price. -/
theorem boundaryPlan_not_positive_supply {t : ℝ}
    (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    boundaryPlan t ∉ supply BoundarySegmentTechnology p := by
  let e := min (1 / 4 : ℝ) (p 0 / (2 * p 2))
  have hp2 := hp 2
  have he : 0 < e := lt_min (by norm_num) (div_pos (hp 0) (by positivity))
  have he1 : e ≤ 1 / 4 := min_le_left _ _
  have hep : 2 * p 2 * e ≤ p 0 := by
    have h := min_le_right (1 / 4 : ℝ) (p 0 / (2 * p 2))
    have hmul := (le_div_iff₀ (show 0 < 2 * p 2 by positivity)).mp h
    nlinarith
  let w : Fin 3 → ℝ := ![t + e, -t, -e ^ 2]
  have hw : w ∈ BoundarySegmentTechnology := by
    change t + e ≤ 1 ∧ -t ≤ 1 ∧ -e ^ 2 ≤ -(max 0 (t + e + -t)) ^ 2
    have hsum : t + e + -t = e := by ring
    rw [hsum, max_eq_right he.le]
    exact ⟨by linarith [ht.2], by linarith [ht.1], le_rfl⟩
  intro hs
  have h := hs.2 w hw
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, boundaryPlan, w] at h
  have hmul := mul_le_mul_of_nonneg_right hep he.le
  have hpos := mul_pos (hp 0) he
  change p 0 * (t + e) + (p 1 * -t + (p 2 * -e ^ 2 + 0)) ≤
    p 0 * t + (p 1 * -t + (p 2 * 0 + 0)) at h
  nlinarith

/-- The counterexample technology is closed. -/
theorem boundarySegment_closed : IsClosed BoundarySegmentTechnology := by
  exact (isClosed_le (continuous_apply 0) continuous_const).inter
    ((isClosed_le (continuous_apply 1) continuous_const).inter
      (isClosed_le (continuous_apply 2) (by fun_prop)))

/-- The counterexample permits free disposal in every coordinate. -/
theorem boundarySegment_freeDisposal : FreeDisposal BoundarySegmentTechnology := by
  intro z hz w hw
  have hm : max 0 (w 0 + w 1) ≤ max 0 (z 0 + z 1) :=
    max_le_max le_rfl (add_le_add (hw 0) (hw 1))
  refine ⟨(hw 0).trans hz.1, (hw 1).trans hz.2.1, ?_⟩
  have hsq := sq_le_sq₀ (le_max_left 0 (w 0 + w 1)) (le_max_left 0 (z 0 + z 1))
  exact (hw 2).trans (hz.2.2.trans (neg_le_neg (hsq.mpr hm)))

/-- The counterexample is convex, so its efficient segment is not an artifact of nonconvexity. -/
theorem boundarySegment_convex : Convex ℝ BoundarySegmentTechnology := by
  have hlin : ConvexOn ℝ (Set.univ : Set (Fin 3 → ℝ)) (fun z => z 0 + z 1) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hm : ConvexOn ℝ (Set.univ : Set (Fin 3 → ℝ))
      (fun z => max 0 (z 0 + z 1)) := (convexOn_const 0 convex_univ).sup hlin
  have hsq := hm.pow (fun _ _ => le_max_left _ _) 2
  intro x hx y hy a b ha hb hab
  have hv := hsq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  change (max 0 ((a • x + b • y) 0 + (a • x + b • y) 1)) ^ 2 ≤
    a * (max 0 (x 0 + x 1)) ^ 2 + b * (max 0 (y 0 + y 1)) ^ 2 at hv
  refine ⟨?_, ?_, ?_⟩
  · change a * x 0 + b * y 0 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · change a * x 1 + b * y 1 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · change a * x 2 + b * y 2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The counterexample satisfies Kreps's recession condition and has finite positive-price
profits. -/
theorem boundarySegment_recession : RecessionProperty BoundarySegmentTechnology := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨p 0 + p 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h0 := mul_le_mul_of_nonneg_left hz.1 (hp 0).le
  have h1 := mul_le_mul_of_nonneg_left hz.2.1 (hp 1).le
  have h2 : p 2 * z 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp 2).le
    (hz.2.2.trans (neg_nonpos.mpr (sq_nonneg _)))
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  linarith

/-- A nonnegative supporting price with two zero coordinates supports the whole segment. -/
theorem boundaryPlan_zero_price_supply {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boundaryPlan t ∈ supply BoundarySegmentTechnology ![0, 0, 1] := by
  refine ⟨boundaryPlan_mem ht, ?_⟩
  intro z hz
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, boundaryPlan]
  change 0 * z 0 + (0 * z 1 + (1 * z 2 + 0)) ≤
    0 * t + (0 * -t + (1 * 0 + 0))
  nlinarith [hz.2.2, sq_nonneg (max 0 (z 0 + z 1))]

/-- Convex combinations of the displayed efficient plans remain on the displayed line. -/
theorem boundaryPlan_affine (t s a : ℝ) :
    a • boundaryPlan t + (1 - a) • boundaryPlan s = boundaryPlan (a * t + (1 - a) * s) := by
  ext i
  fin_cases i <;> dsimp [boundaryPlan] <;> ring

/-- The counterexample fails the exact improved-combination condition of Proposition 9.5. -/
theorem boundarySegment_not_improvedCombination :
    ¬ ImprovedCombination BoundarySegmentTechnology := by
  intro h
  have h0 := boundaryPlan_mem (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  have h1 := boundaryPlan_mem (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by
    constructor <;> norm_num)
  have hne : boundaryPlan 0 ≠ boundaryPlan (1 / 2) := by
    intro he
    have h := congrFun he 0
    norm_num [boundaryPlan] at h
  obtain ⟨a, d, _, _, hd, hdne, hm⟩ := h _ h0 _ h1 hne
  rw [add_assoc, boundaryPlan_affine] at hm
  have he := boundaryPlan_efficient hm (show boundaryPlan (a * 0 + (1 - a) * (1 / 2)) ≤
    d + boundaryPlan (a * 0 + (1 - a) * (1 / 2)) from le_add_of_nonneg_left hd)
  exact hdne (add_right_cancel (he.trans (zero_add _).symm))

/-- A price supporting the midpoint of two feasible plans supports both endpoint plans. -/
theorem midpoint_support_endpoints {n : ℕ} {Z : Set (Fin n → ℝ)}
    {z w p : Fin n → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hm : ∀ v ∈ Z, p ⬝ᵥ v ≤ p ⬝ᵥ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w)) :
    z ∈ supply Z p ∧ w ∈ supply Z p := by
  have hz' := hm z hz
  have hw' := hm w hw
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hz' hw'
  constructor
  · refine ⟨hz, fun v hv => ?_⟩
    have h := hm v hv
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    linarith
  · refine ⟨hw, fun v hv => ?_⟩
    have h := hm v hv
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    linarith

/-- Every convex combination of two optimal plans is a profit subgradient, even if it is
infeasible. -/
theorem supply_segment_subgradient {n : ℕ} {Z : Set (Fin n → ℝ)}
    {z w p : Fin n → ℝ} (hz : z ∈ supply Z p) (hw : w ∈ supply Z p)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ProfitSubgradient Z p (a • z + (1 - a) • w) := by
  have he : p ⬝ᵥ w = p ⬝ᵥ z := le_antisymm (hz.2 w hw.1) (hw.2 z hz.1)
  constructor
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, he]
    have hv : a * (p ⬝ᵥ z) + (1 - a) * (p ⬝ᵥ z) = p ⬝ᵥ z := by ring
    rw [hv]
    exact ((mem_supply_iff).mp hz).2
  · intro q _
    have hval : q ⬝ᵥ (a • z + (1 - a) • w) ≤ max (q ⬝ᵥ z) (q ⬝ᵥ w) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (q ⬝ᵥ z) (q ⬝ᵥ w)) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (q ⬝ᵥ z) (q ⬝ᵥ w))
        (sub_nonneg.mpr ha1)
      nlinarith
    apply (EReal.coe_le_coe_iff.mpr hval).trans
    rcases le_total (q ⬝ᵥ z) (q ⬝ᵥ w) with h | h
    · rw [max_eq_right h]
      exact le_profitFn hw.1
    · rw [max_eq_left h]
      exact le_profitFn hz.1

/-- Two distinct supported endpoints imply nondifferentiability where profit is locally finite. -/
theorem supported_segment_not_differentiable {n : ℕ} {Z : Set (Fin n → ℝ)}
    (hcl : IsClosed Z) {z w p : Fin n → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hne : z ≠ w)
    (hm : ∀ v ∈ Z, p ⬝ᵥ v ≤ p ⬝ᵥ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w))
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun v => q ⬝ᵥ v) '' Z)) :
    ¬ DifferentiableAt ℝ (profit Z) p := by
  intro hd
  obtain ⟨v, hv, _⟩ := proposition_9_21 hcl ⟨z, hz⟩ hfin hd
  obtain ⟨hzp, hwp⟩ := midpoint_support_endpoints hz hw hm
  rw [hv, Set.mem_singleton_iff] at hzp hwp
  exact hne (hzp.trans hwp.symm)

end Kreps.CompetitiveFirms
