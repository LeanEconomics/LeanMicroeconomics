/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.SmoothExpenditure

/-!
# Expenditure calculus and smooth Hicksian demand

Kreps I, Problem 11.6, p. 288. Necessary expenditure Kuhn–Tucker conditions include
the constraint qualification that some consumed good has a nonzero marginal utility.
The multiplier is positive; feasibility, the supporting-gradient inequality and
complementary slackness suffice globally, in particular for differentiable concave utility.

The smoothness theorem starts with C² utility on the orthant, local insatiability,
local unique Marshallian optima, an interior current optimum and a nonsingular
bordered Hessian. It derives C¹ Marshallian demand, C¹ indirect utility and a strictly
positive income derivative. An implicit income inverse and exact duality then produce
a jointly C¹ Hicksian selection equal to the full EMP correspondence near the base
price and target. No demand derivative or expenditure continuity is assumed.
This is an interior theorem; it does not assert smoothness across changes of active goods.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- Problem 11.6: the binding EMP and its positive multiplier follow from a consumed-good
constraint qualification. -/
theorem emp_kuhn_tucker_necessary {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {v : ℝ} (hv : u 0 < v) {x : Fin k → ℝ} (hx : x ∈ hicksianDemand u p v)
    {D : (Fin k → ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt u D x)
    (hqual : ∃ j, 0 < x j ∧ D (Pi.single j 1) ≠ 0) :
    u x = v ∧ ∃ mu : ℝ, 0 < mu ∧
      (∀ j, mu * gradientVec D j ≤ p j) ∧ x ⬝ᵥ (p - mu • gradientVec D) = 0 := by
  obtain ⟨lam, hlam, hkt, hemp⟩ := exercise_3_E_1 hu hp hv hx hD
  obtain ⟨j, hxj, hDj⟩ := hqual
  have hlpos : 0 < lam := exercise_3_E_1_lam_pos hlam (fun i hi => (hkt i).2 hi) hxj hDj
  exact ⟨proposition_3_E_3_ii hu hp hv.le hx, 1 / lam, one_div_pos.mpr hlpos,
    (hemp hlpos).1, (hemp hlpos).2⟩

/-- A supporting gradient and expenditure complementary slackness certify a global EMP minimum. -/
theorem emp_kuhn_tucker_sufficient {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {p x : Fin k → ℝ} {v mu : ℝ} (hx : x ∈ nonnegOrthant k) (hv : u x = v)
    {D : (Fin k → ℝ) →L[ℝ] ℝ} (hmu : 0 < mu)
    (hsupport : ∀ y ∈ nonnegOrthant k, u y ≤ u x + D (y - x))
    (hfoc : ∀ j, mu * gradientVec D j ≤ p j)
    (hcomp : x ⬝ᵥ (p - mu • gradientVec D) = 0) :
    x ∈ hicksianDemand u p v := by
  refine ⟨⟨hx, hv.ge⟩, fun y hy => ?_⟩
  have hgrad : 0 ≤ gradientVec D ⬝ᵥ (y - x) := by
    have h := hsupport y hy.1
    rw [fderiv_apply_eq_gradient_dot] at h
    linarith [hy.2]
  have hprice : mu * (gradientVec D ⬝ᵥ y) ≤ p ⬝ᵥ y := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hfoc j, hy.1 j]
  have hbind : p ⬝ᵥ x = mu * (gradientVec D ⬝ᵥ x) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x p,
      dotProduct_comm x (gradientVec D)] at hcomp
    linarith
  rw [dotProduct_sub] at hgrad
  rw [hbind]
  exact (mul_le_mul_of_nonneg_left (by linarith : gradientVec D ⬝ᵥ x ≤
    gradientVec D ⬝ᵥ y) hmu.le).trans hprice

/-- For differentiable concave utility, the EMP Kuhn–Tucker conditions are globally sufficient. -/
theorem emp_kuhn_tucker_sufficient_concave {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {D : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ}
    (hu : ConcaveOn ℝ (nonnegOrthant k) u)
    (hd : ∀ y ∈ nonnegOrthant k, HasFDerivAt u (D y) y)
    {p x : Fin k → ℝ} {v mu : ℝ} (hx : x ∈ nonnegOrthant k) (hv : u x = v)
    (hmu : 0 < mu) (hfoc : ∀ j, mu * gradientVec (D x) j ≤ p j)
    (hcomp : x ⬝ᵥ (p - mu • gradientVec (D x)) = 0) :
    x ∈ hicksianDemand u p v := by
  apply emp_kuhn_tucker_sufficient hx hv hmu ?_ hfoc hcomp
  intro y hy
  simpa only [add_sub_cancel] using theorem_M_C_1_necessity
    (z := y - x) hd hu hx (by simpa only [add_sub_cancel] using hy)

/-- Primitive utility, local unique interior optima and bordered nonsingularity give C¹
Marshallian demand. -/
theorem interior_demand_contDiffAt {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) : ContDiffAt ℝ 1 s a := by
  apply interior_optimum_contDiffAt hu contDiffAt_fst contDiffAt_snd
    (local_demand_continuousAt hu.continuousOn ha hs) ha.1 hpos ?_ ?_ hb
  · filter_upwards [hs] with q hq
    rw [hq]
    rfl
  · filter_upwards [hs] with q hq
    exact proposition_3_D_2_ii (representsOn_utilityPref _ u) hl
      (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl)

/-- Composition with actual smooth interior demand makes the indirect utility C¹. -/
theorem smooth_indirect_of_interior_demand {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    {a : (Fin k → ℝ) × ℝ} {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a)) (hsc : ContDiffAt ℝ 1 s a) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a := by
  have huc := (hu.contDiffAt (positive_orthant_mem_nhds hpos)).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  apply (huc.comp a hsc).congr_of_eventuallyEq
  filter_upwards [hs] with q hq
  exact indirectUtility_eq_of_mem (show s q ∈ walrasianDemand u q.1 q.2 by rw [hq]; rfl)

/-- Bordered nonsingularity forces a positive multiplier and hence a positive marginal value of
income. -/
theorem bordered_income_derivative_pos {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) :
    0 < fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
  have hx : s a ∈ walrasianDemand u a.1 a.2 := by rw [hs.self_of_nhds]; rfl
  have hdu := (hu.contDiffAt (positive_orthant_mem_nhds hpos)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  obtain ⟨lam, hlam, he⟩ := equation_3_D_4 ha.1 hx hdu.hasFDerivAt hpos
  have hg : marginalGradient u (s a) = lam • a.1 := he
  have hn : lam ≠ 0 := by
    intro hz
    apply borderedOperator_gradient_ne_zero hb
    rw [hg, hz, zero_smul]
  have heq : lam = fderiv ℝ
      (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) := by
    have hu1 : ContDiffOn ℝ 1 u (nonnegOrthant k) := hu.of_le (by norm_num)
    apply corollary_11_2 hu1 hl ha hs lam
    intro j _
    rw [fderivWithin_of_mem_nhds (positive_orthant_mem_nhds hpos)]
    exact congrFun hg j
  rw [← heq]
  exact lt_of_le_of_ne hlam (Ne.symm hn)

/-- The implicit income inverse and exact duality identify a jointly C¹ Hicksian selection. -/
theorem hicksian_smooth_of_smooth_demand {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hsc : ContDiffAt ℝ 1 s a)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) ≠ 0) :
    ∃ h : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ContDiffAt ℝ 1 h (a.1, indirectUtility u a.1 a.2) ∧
      ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), hicksianDemand u q.1 q.2 = {h q} := by
  obtain ⟨e, he0, hec, heq⟩ := smooth_income_inverse hv hd
  let g := fun q : (Fin k → ℝ) × ℝ => (q.1, e q)
  have hg : ContDiffAt ℝ 1 g (a.1, indirectUtility u a.1 a.2) := contDiffAt_fst.prodMk hec
  have hg0 : g (a.1, indirectUtility u a.1 a.2) = a := by simp [g, he0]
  refine ⟨s ∘ g, ?_, ?_⟩
  · exact (hg0 ▸ hsc).comp _ hg
  · have hnear : ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2),
        walrasianDemand u (g q).1 (g q).2 = {s (g q)} := by
      have ht := hg.continuousAt.tendsto
      rw [hg0] at ht
      exact ht.eventually hs
    have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1)
      (a := (a.1, indirectUtility u a.1 a.2)) continuousAt_fst ha.1
    have hy := hec.continuousAt.eventually (eventually_gt_nhds (he0 ▸ ha.2))
    filter_upwards [hnear, hp, hy, heq] with q hq hqp hqy heqq
    have hid := equation_3_E_4_right (representsOn_utilityPref _ u) hu hl hqp hqy.le
    rw [heqq] at hid
    exact hid.symm.trans hq

/-- Problem 11.6: primitive C² utility and a nonsingular interior bordered Hessian yield locally
unique, jointly C¹ Hicksian demand. -/
theorem problem_11_6 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q})
    (hpos : StrictlyPositive (s a))
    (hb : (borderedOperator (marginalGradient u (s a))
      (fderiv ℝ (marginalGradient u) (s a))).IsInvertible) :
    ∃ h : ((Fin k → ℝ) × ℝ) → Fin k → ℝ,
      ContDiffAt ℝ 1 h (a.1, indirectUtility u a.1 a.2) ∧
      ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), hicksianDemand u q.1 q.2 = {h q} := by
  have hsc := interior_demand_contDiffAt hu hl ha hs hpos hb
  exact hicksian_smooth_of_smooth_demand hu.continuousOn hl ha hs hsc
    (smooth_indirect_of_interior_demand hu hs hpos hsc)
    (bordered_income_derivative_pos hu hl ha hs hpos hb).ne'

end Kreps.ClassicDemandTheory
