/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.SmoothDemand

/-!
# Smooth expenditure from the income inverse

Kreps I, Problem 11.3, p. 287. Apply the implicit-function theorem directly to
`v(p,y) - target = 0`. Its partial derivative in income is an invertible scalar
map. The resulting local income branch stays positive; exact consumer duality
identifies that branch with actual expenditure. No continuity or differentiability
of expenditure is assumed. The proof gives joint C¹ expenditure in price and target,
and specializes to the price-only statement requested in the exercise.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A nonzero real multiple of the identity is invertible, with explicit reciprocal inverse. -/
theorem scalarMap_invertible {d : ℝ} (hd : d ≠ 0) :
    (d • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    simp [← mul_assoc, inv_mul_cancel₀ hd]
  · apply ContinuousLinearMap.ext
    intro x
    simp [← mul_assoc, mul_inv_cancel₀ hd]

/-- A C¹ indirect-value map with nonzero income derivative has a C¹ local income inverse. -/
theorem smooth_income_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {v : P × ℝ → ℝ} {a : P × ℝ}
    (hv : ContDiffAt ℝ 1 v a) (hd : fderiv ℝ v a (0, 1) ≠ 0) :
    ∃ e : P × ℝ → ℝ, e (a.1, v a) = a.2 ∧
      ContDiffAt ℝ 1 e (a.1, v a) ∧
      ∀ᶠ q in 𝓝 (a.1, v a), v (q.1, e q) = q.2 := by
  let F : (P × ℝ) × ℝ → ℝ := fun q => v (q.1.1, q.2) - q.1.2
  let b : (P × ℝ) × ℝ := ((a.1, v a), a.2)
  have hF : ContDiffAt ℝ 1 F b :=
    (hv.comp b (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hmap : HasFDerivAt (fun t : ℝ => (a.1, t))
      (ContinuousLinearMap.inr ℝ P ℝ) a.2 := by
    convert! (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2) using 1
  have hpart : HasFDerivAt (fun t => F ((a.1, v a), t))
      ((fderiv ℝ v a).comp (ContinuousLinearMap.inr ℝ P ℝ)) a.2 := by
    exact ((hv.differentiableAt (by norm_num)).hasFDerivAt.comp a.2 hmap).sub_const (v a)
  have harg : HasFDerivAt (fun t : ℝ => ((a.1, v a), t))
      (ContinuousLinearMap.inr ℝ (P × ℝ) ℝ) a.2 := by
    convert! (hasFDerivAt_const (a.1, v a) a.2).prodMk (hasFDerivAt_id a.2) using 1
  have he := hpart.unique ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp a.2 harg)
  have hscalar : (fderiv ℝ v a).comp (ContinuousLinearMap.inr ℝ P ℝ) =
      (fderiv ℝ v a (0, 1)) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    have ht : ((0 : P), t) = t • ((0 : P), (1 : ℝ)) := by simp
    change (fderiv ℝ v a) (0, t) = (fderiv ℝ v a (0, 1)) * t
    rw [ht, map_smul, smul_eq_mul, mul_comm]
  have hinv : ((fderiv ℝ F b).comp
      (ContinuousLinearMap.inr ℝ (P × ℝ) ℝ)).IsInvertible := by
    rw [← he, hscalar]
    exact scalarMap_invertible hd
  let e := hF.implicitFunction (by norm_num) hinv
  refine ⟨e, hF.implicitFunction_apply_self (by norm_num) hinv,
    hF.contDiffAt_implicitFunction (by norm_num) hinv, ?_⟩
  have h := hF.eventually_apply_implicitFunction (by norm_num) hinv
  filter_upwards [h] with q hq
  change v (q.1, e q) - q.2 = v (a.1, a.2) - v a at hq
  have ha : (a.1, a.2) = a := rfl
  rw [ha, sub_self] at hq
  exact sub_eq_zero.mp hq

/-- Problem 11.3, strengthened: exact duality identifies the implicit branch with jointly C¹
expenditure. -/
theorem problem_11_3_joint {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2)
      (a.1, indirectUtility u a.1 a.2) := by
  obtain ⟨e, he0, hec, heq⟩ := smooth_income_inverse hv hd
  have hepos : ∀ᶠ q in 𝓝 (a.1, indirectUtility u a.1 a.2), 0 < e q := by
    have h := hec.continuousAt.eventually (eventually_gt_nhds (he0 ▸ ha.2))
    exact h
  have hp := positive_near (f := fun q : (Fin k → ℝ) × ℝ => q.1)
    (a := (a.1, indirectUtility u a.1 a.2)) continuousAt_fst ha.1
  apply hec.congr_of_eventuallyEq
  filter_upwards [heq, hepos, hp] with q hq hqy hqp
  have h := equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hqp hqy.le
  rw [hq] at h
  exact h

/-- Problem 11.3: C¹ indirect utility and a positive income derivative imply C¹ expenditure in
prices. -/
theorem problem_11_3 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    (hv : ContDiffAt ℝ 1 (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a)
    (hd : 0 < fderiv ℝ (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2) a (0, 1)) :
    ContDiffAt ℝ 1 (fun p => expenditure u p (indirectUtility u a.1 a.2)) a.1 := by
  have h := problem_11_3_joint hu hl ha hv hd.ne'
  have hg : ContDiffAt ℝ 1
      (fun p : Fin k → ℝ => (p, indirectUtility u a.1 a.2)) a.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  change ContDiffAt ℝ 1 ((fun q : (Fin k → ℝ) × ℝ => expenditure u q.1 q.2) ∘
    (fun p : Fin k → ℝ => (p, indirectUtility u a.1 a.2))) a.1
  exact h.comp a.1 hg

end Kreps.ClassicDemandTheory
