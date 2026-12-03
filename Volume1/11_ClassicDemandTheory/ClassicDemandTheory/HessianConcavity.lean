/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ClassicalDemand.AppendixMC
import ClassicDemandTheory.Slutsky

/-!
# Hessians, symmetry and concavity

Kreps I, Definition 11.11 and the accompanying mathematical facts, p. 280.
The Hessian is the matrix of the derivative of the utility derivative. Primitive
C² smoothness on an open convex domain yields symmetry and the equivalence
between concavity and a negative semidefinite Hessian. Negative definiteness
suffices for strict concavity. Convexity of the domain is explicit: the zero
function on the punctured line is smooth with zero Hessian but is not concave
on that nonconvex domain in Mathlib's standard sense.

The matrix definition and seven supporting calculus proofs are selected adapted
copies from `MWGClassicalDemand/AppendixMJ.lean` and `AppendixMCHessian.lean`,
under `MicroeconomicTheory/03_ClassicalDemand/`, revision
`9fa10bffa67d6e9286dd41d9274a5539799bb1f7`. Their proofs and names are retained
with the receiving namespace and focused imports. The C² wrappers, source
definition and open-domain counterexample are new. These are selected excerpts,
not additional whole-module copies.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology
variable {N : ℕ}

/-- **Section M.J** (MWG, p. 955). The Hessian matrix `D²f(x)` of a second derivative
`D2 = D(∇f)(x)`: entries `∂²f/∂xₙ∂xₘ = D2 eₙ eₘ`. -/
def hessianMatrix (D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun n m => D2 (Pi.single n 1) (Pi.single m 1)

/-- The quadratic form of the Hessian matrix is `z·D²f(x)z = D2 z z`. -/
theorem hessianMatrix_quad (D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ) (z : Fin N → ℝ) :
    z ⬝ᵥ (hessianMatrix D2).mulVec z = D2 z z := by
  have hz : z = ∑ n, z n • (Pi.single n 1 : Fin N → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hz]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    hessianMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Along the line `t ↦ x + tz`, the derivative of `t ↦ ∇f(x + tz)·z` at `0` is `D2 z z`. -/
theorem mj_line_second_deriv {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x : Fin N → ℝ}
    (h2 : HasFDerivAt (fderiv ℝ f) D2 x) (z : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • z) z) (D2 z z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
  have h2' : HasFDerivAt (fderiv ℝ f) D2 (x + (0 : ℝ) • z) := by simpa using h2
  have hc := h2'.comp_hasDerivAt (0 : ℝ) h1
  have := hc.clm_apply (hasDerivAt_const (0 : ℝ) z)
  simpa using this

/-- If `f` is differentiable near `x`, then near `t = 0` the line restriction has derivative
`∇f(x + tz)·z`. -/
theorem mj_line_deriv_eventually {f : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (z : Fin N → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • z)) (fderiv ℝ f (x + t • z) z) t := by
  have hpath : Tendsto (fun t : ℝ => x + t • z) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hpath.eventually hdiff] with t ht
  exact mc_line_hasDerivAt_at ht.hasFDerivAt

/-- The derivative of `t ↦ ∇f(x + tz)·z` at any `s`, from the second derivative at `x + sz`. -/
theorem mc_line_second_deriv_at {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x z : Fin N → ℝ} {s : ℝ}
    (h2 : HasFDerivAt (fderiv ℝ f) D2 (x + s • z)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • z) z) (D2 z z) s := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • z) z s := by
    simpa using ((hasDerivAt_id s).smul_const z).const_add x
  have hc := h2.comp_hasDerivAt s h1
  have := hc.clm_apply (hasDerivAt_const s z)
  simpa using this

/-- A positive second directional derivative at `x` puts `f` strictly above its tangent line
along `z`, just to the right of `0`. -/
theorem mc_eventually_gt_of_quad_pos {f : (Fin N → ℝ) → ℝ}
    {D2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ} {x z : Fin N → ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (h2 : HasFDerivAt (fderiv ℝ f) D2 x)
    (hpos : 0 < D2 z z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f x + t * fderiv ℝ f x z < f (x + t • z) := by
  have hψ := mj_line_second_deriv h2 z
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f x z < fderiv ℝ f (x + t • z) z := by
    filter_upwards [hψ.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht
    linarith
  obtain ⟨δ, hδ, hδset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨ε, hε, hεset⟩ := Metric.eventually_nhds_iff.mp (mj_line_deriv_eventually hdiff z)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with t ht
  have htδ : t < δ := ht.2.trans_le (min_le_left _ _)
  have htε : t < ε := ht.2.trans_le (min_le_right _ _)
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
      (fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) s := by
    intro s hs
    have hd := hεset (show dist s 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
    exact (hd.sub ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp)
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
    (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) ht.1
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le, hs.2.le⟩)
  have hcpos : 0 < fderiv ℝ f (x + c • z) z - fderiv ℝ f x z := by
    exact sub_pos.mpr (hδset ⟨hc.1, hc.2.trans htδ⟩)
  rw [hcs, sub_zero, lt_div_iff₀ ht.1, zero_mul] at hcpos
  simp only [zero_smul, add_zero, zero_mul, sub_zero] at hcpos
  linarith

/-- **Theorem M.C.2** (MWG, p. 933). On an open convex set, `f` is concave if and only if
`D²f(y)` is negative semidefinite at every `y ∈ A`. -/
theorem theorem_M_C_2 {A : Set (Fin N → ℝ)} (hAo : IsOpen A) (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {D2 : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ y ∈ A, DifferentiableAt ℝ f y) (h2 : ∀ y ∈ A, HasFDerivAt (fderiv ℝ f) (D2 y) y) :
    ConcaveOn ℝ A f ↔ ∀ y ∈ A, NegSemidef (hessianMatrix (D2 y)) := by
  have hf' : ∀ y ∈ A, HasFDerivAt f (fderiv ℝ f y) y := fun y hy => (hf y hy).hasFDerivAt
  constructor
  · intro hc y hy z
    rw [hessianMatrix_quad]
    by_contra hpos
    push Not at hpos
    have hdiff : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w :=
      Filter.mem_of_superset (hAo.mem_nhds hy) fun w hw => hf w hw
    have hev := mc_eventually_gt_of_quad_pos hdiff (h2 y hy) hpos
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • z ∈ A := by
      have hpath : Tendsto (fun t : ℝ => y + t • z) (𝓝 0) (𝓝 y) := by
        have : Continuous (fun t : ℝ => y + t • z) := by fun_prop
        simpa using this.tendsto 0
      exact (hpath.eventually (hAo.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htA⟩ := (hev.and hmem).exists
    have := theorem_M_C_1_necessity hf' hc hy htA
    rw [map_smul, smul_eq_mul] at this
    linarith
  · intro hnsd
    apply theorem_M_C_1_sufficiency (f' := fun y => fderiv ℝ f y) hA
    intro x hx z hxz
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ A := by
      intro t ht
      have : x + t • z = t • (x + z) + (1 - t) • x := by module
      rw [this]
      exact hA hxz hx ht.1 (by linarith [ht.2]) (by ring)
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • z) z) (D2 (x + t • z) z z) t :=
      fun t ht => mc_line_second_deriv_at (h2 _ (hseg t ht))
    have hψle : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ f (x + t • z) z ≤ fderiv ℝ f x z := by
      intro t ht
      rcases ht.1.lt_or_eq with ht0 | ht0
      · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
          (fun s : ℝ => fderiv ℝ f (x + s • z) z) (fun s => D2 (x + s • z) z z) ht0
          (fun s hs => (hψ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        have hneg : D2 (x + c • z) z z ≤ 0 := by
          have := hnsd _ (hseg c ⟨hc.1.le, hc.2.le.trans ht.2⟩) z
          rwa [hessianMatrix_quad] at this
        rw [hcs, div_nonpos_iff] at hneg
        simp only [zero_smul, add_zero, sub_zero] at hneg
        rcases hneg with h | h <;> linarith [h.1, h.2]
      · rw [← ht0, zero_smul, add_zero]
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
      (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) one_pos
      (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s hs))).sub
        ((hasDerivAt_id s).mul_const _)).continuousAt.continuousWithinAt)
      (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s ⟨hs.1.le, hs.2.le⟩))).sub
          ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp))
    have := hψle c ⟨hc.1.le, hc.2.le⟩
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, div_one] at hcs
    linarith

/-- **Theorem M.C.2** (MWG, p. 933), strict part. If `D²f(y)` is negative definite at every
`y ∈ A`, then `f` is strictly concave on `A`. -/
theorem theorem_M_C_2_strict {A : Set (Fin N → ℝ)} (hA : Convex ℝ A)
    {f : (Fin N → ℝ) → ℝ} {D2 : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hf : ∀ y ∈ A, DifferentiableAt ℝ f y) (h2 : ∀ y ∈ A, HasFDerivAt (fderiv ℝ f) (D2 y) y)
    (hnd : ∀ y ∈ A, NegDef (hessianMatrix (D2 y))) : StrictConcaveOn ℝ A f := by
  have hf' : ∀ y ∈ A, HasFDerivAt f (fderiv ℝ f y) y := fun y hy => (hf y hy).hasFDerivAt
  apply theorem_M_C_1_strict (f' := fun y => fderiv ℝ f y) hA
  intro x hx z hz hxz
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ A := by
    intro t ht
    have : x + t • z = t • (x + z) + (1 - t) • x := by module
    rw [this]
    exact hA hxz hx ht.1 (by linarith [ht.2]) (by ring)
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • z) z) (D2 (x + t • z) z z) t :=
    fun t ht => mc_line_second_deriv_at (h2 _ (hseg t ht))
  have hψlt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • z) z < fderiv ℝ f x z := by
    intro t ht
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ => fderiv ℝ f (x + s • z) z) (fun s => D2 (x + s • z) z z) ht.1
      (fun s hs => (hψ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hneg : D2 (x + c • z) z z < 0 := by
      have := hnd _ (hseg c ⟨hc.1.le, hc.2.le.trans ht.2⟩) z hz
      rwa [hessianMatrix_quad] at this
    rw [hcs, div_neg_iff] at hneg
    simp only [zero_smul, add_zero, sub_zero] at hneg
    rcases hneg with h | h
    · linarith [h.2, ht.1]
    · linarith [h.1]
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (x + s • z) - s * fderiv ℝ f x z)
    (fun s => fderiv ℝ f (x + s • z) z - fderiv ℝ f x z) one_pos
    (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s hs))).sub
      ((hasDerivAt_id s).mul_const _)).continuousAt.continuousWithinAt)
    (fun s hs => ((mc_line_hasDerivAt_at (hf' _ (hseg s ⟨hs.1.le, hs.2.le⟩))).sub
        ((hasDerivAt_id s).mul_const (fderiv ℝ f x z))).congr_deriv (by simp))
  have := hψlt c ⟨hc.1, hc.2.le⟩
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, div_one] at hcs
  linarith


/-- Definition 11.11(a): the matrix of second partial derivatives of utility. -/
noncomputable def utilityHessian (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := hessianMatrix (fderiv ℝ (fderiv ℝ f) x)

/-- On an open domain, C² utility has symmetric second partial derivatives. -/
theorem utilityHessian_symmetric {A : Set (Fin N → ℝ)} (hA : IsOpen A)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A) {x : Fin N → ℝ}
    (hx : x ∈ A) (i j : Fin N) : utilityHessian f x i j = utilityHessian f x j i := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hA (by norm_num)
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hA.mem_nhds hx] with y hy
    exact ((hf.differentiableOn (by norm_num) y hy).differentiableAt
      (hA.mem_nhds hy)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually he
    ((hg.differentiableOn_one x hx).differentiableAt (hA.mem_nhds hx)).hasFDerivAt
    (Pi.single i 1) (Pi.single j 1)

/-- On an open convex domain, C² utility is concave exactly when its Hessian is negative
semidefinite everywhere. -/
theorem concave_iff_hessian_nonpositive {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    (hAc : Convex ℝ A) {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A) :
    ConcaveOn ℝ A f ↔ ∀ x ∈ A, NegSemidef (utilityHessian f x) := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hAo (by norm_num)
  exact theorem_M_C_2 hAo hAc
    (fun x hx => (hf.differentiableOn (by norm_num) x hx).differentiableAt (hAo.mem_nhds hx))
    (fun x hx => ((hg.differentiableOn_one x hx).differentiableAt
      (hAo.mem_nhds hx)).hasFDerivAt)

/-- A negative definite Hessian gives strict concavity on the open convex domain. -/
theorem strictlyConcave_of_hessian_negative {A : Set (Fin N → ℝ)} (hAo : IsOpen A)
    (hAc : Convex ℝ A) {f : (Fin N → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f A)
    (hn : ∀ x ∈ A, NegDef (utilityHessian f x)) : StrictConcaveOn ℝ A f := by
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) A := hf.fderiv_of_isOpen hAo (by norm_num)
  exact theorem_M_C_2_strict hAc
    (fun x hx => (hf.differentiableOn (by norm_num) x hx).differentiableAt (hAo.mem_nhds hx))
    (fun x hx => ((hg.differentiableOn_one x hx).differentiableAt
      (hAo.mem_nhds hx)).hasFDerivAt) hn

/-- An open domain alone is insufficient: constant utility on the punctured line has zero
curvature but its domain is not convex. -/
theorem open_domain_needs_convexity :
    IsOpen {x : ℝ | x ≠ 0} ∧ ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ x : ℝ, deriv (deriv (fun _ : ℝ => (0 : ℝ))) x = 0) ∧
      ¬ ConcaveOn ℝ {x : ℝ | x ≠ 0} (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨isOpen_ne, contDiff_const, ?_, ?_⟩
  · intro x; simp
  · intro h
    have hh := h.1 (show (-1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
      (show (1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num at hh

end Kreps.ClassicDemandTheory
