/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.CyclicMonotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import StrzaleckiDiscreteChoice.DemandConditions

/-!
# Demand systems with a potential

Strzalecki, *Stochastic Choice Theory*, Section 10.5.3 (p. 144) and Appendix A.10.3 (pp. 174-175):
symmetric partials mean that `ρ` is a gradient; symmetric partials and gross substitutes give a
symmetric and positive semi-definite Jacobian; Theorem A.10.1 on cyclic monotonicity.

The potential of a cyclically monotone function is `CE.Foundations.theorem_1_9`; the existence of
a primitive of a closed form is Mathlib's Poincaré lemma for convex sets.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology

variable {X : Type*} [Fintype X]

/-! ### Gradients and subgradients -/

/-- The linear form `w ↦ p · w`. -/
noncomputable def pairing (p : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ x, p x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x

/-- The value of the linear form. -/
theorem pairing_apply (p w : X → ℝ) : pairing p w = p ⬝ᵥ w := by
  simp [pairing, dotProduct]

/-- `ρ = ∇V`: at every `v` the function `V` has the gradient `ρ(·, v)`. -/
def IsGradient (V : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop :=
  ∀ v, HasFDerivAt V (pairing (ρ.P v)) v

/-- `ρ(·, v)` is a subgradient of `V` at every `v`. -/
def IsSubgradient (V : (X → ℝ) → ℝ) (ρ : DemandSystem X) : Prop :=
  ∀ v w, V v + ρ.P v ⬝ᵥ (w - v) ≤ V w

variable {V : (X → ℝ) → ℝ} {ρ : DemandSystem X}

/-- The derivative of a potential along a line. -/
theorem IsGradient.hasDerivAt_line (h : IsGradient V ρ) (v w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => V (v + s • w)) (ρ.P (v + t • w) ⬝ᵥ w) t := by
  have h1 : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have h2 := (h (v + t • w)).comp_hasDerivAt t h1
  rwa [pairing_apply] at h2

/-- The partial derivative of a potential is the share. -/
theorem IsGradient.hasDerivAt_update [DecidableEq X] (h : IsGradient V ρ) (v : X → ℝ) (x : X)
    (t : ℝ) :
    HasDerivAt (fun s => V (Function.update v x s)) (ρ.P (Function.update v x t) x) t := by
  have h1 := hasDerivAt_update_comp (h (Function.update v x t)).differentiableAt
  rw [(h _).fderiv, pairing_apply, dotProduct_single, mul_one] at h1
  exact h1

/-- A convex function with gradient `ρ` has the subgradient `ρ`. -/
theorem IsGradient.isSubgradient (h : IsGradient V ρ) (hV : ConvexOn ℝ Set.univ V) :
    IsSubgradient V ρ := by
  intro v w
  have h1 : ConvexOn ℝ Set.univ fun s : ℝ => V (v + s • (w - v)) := by
    have h2 := hV.comp_affineMap (AffineMap.lineMap v w : ℝ →ᵃ[ℝ] (X → ℝ))
    rw [Set.preimage_univ] at h2
    have e : (V ∘ (AffineMap.lineMap v w : ℝ →ᵃ[ℝ] (X → ℝ))) =
        fun s : ℝ => V (v + s • (w - v)) := funext fun s => by
      simp [AffineMap.lineMap_apply, add_comm]
    rwa [e] at h2
  have h3 := h.hasDerivAt_line v (w - v) 0
  rw [zero_smul, add_zero] at h3
  have h4 := h1.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos h3
  simp only [slope_def_field, one_smul, zero_smul, add_zero, sub_zero, div_one] at h4
  have e : v + (w - v) = w := by abel
  rw [e] at h4
  linarith

/-- A function with subgradients is convex. -/
theorem IsSubgradient.convexOn (h : IsSubgradient V ρ) : ConvexOn ℝ Set.univ V := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h (a • v + b • w) v) ha
  have h2 := mul_le_mul_of_nonneg_left (h (a • v + b • w) w) hb
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  have e1 : b = 1 - a := by linarith
  subst e1
  nlinarith [h1, h2]

/-- The coordinates of the shares are bounded by one in absolute value. -/
theorem AttributeSCF.norm_sub_le (ρ : DemandSystem X) (v w u : X → ℝ) :
    |(ρ.P v - ρ.P w) ⬝ᵥ u| ≤ (∑ x, |ρ.P v x - ρ.P w x|) * ‖u‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u x) (abs_nonneg _)

/-- **A function with continuous subgradients is differentiable**, and its gradient is the
subgradient. -/
theorem IsSubgradient.isGradient (h : IsSubgradient V ρ) (hc : Continuous ρ.P) :
    IsGradient V ρ := by
  intro v
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 : Tendsto (fun w => ∑ x, |ρ.P w x - ρ.P v x|) (𝓝 v) (𝓝 0) := by
    have h2 : Continuous fun w => ∑ x, |ρ.P w x - ρ.P v x| :=
      continuous_finsetSum _ fun x _ => (((continuous_apply x).comp hc).sub continuous_const).abs
    have h3 := h2.tendsto v
    simpa using h3
  filter_upwards [h1.eventually_lt_const hc0] with w hw
  have h2 := h v w
  have h3 := h w v
  have h4 := ρ.norm_sub_le w v (w - v)
  have h5 : (ρ.P w - ρ.P v) ⬝ᵥ (w - v) = ρ.P w ⬝ᵥ (w - v) - ρ.P v ⬝ᵥ (w - v) := sub_dotProduct _ _ _
  have h6 : ρ.P w ⬝ᵥ (v - w) = -(ρ.P w ⬝ᵥ (w - v)) := by
    rw [← dotProduct_neg]
    congr 1
    abel
  have h7 := (abs_le.1 h4).2
  have h8 : (∑ x, |ρ.P w x - ρ.P v x|) * ‖w - v‖ ≤ c * ‖w - v‖ :=
    mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
  rw [pairing_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-! ### Symmetric partials -/

variable [DecidableEq X]

set_option maxSynthPendingDepth 3 in
omit [DecidableEq X] in
/-- If `ρ` is a gradient, the bilinear form of the Jacobian is symmetric. -/
theorem IsGradient.symm (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) (v u w : X → ℝ) :
    w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w := by
  have h1 : HasFDerivAt (fun v => pairing (ρ.P v)) (∑ x, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x)) v :=
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_pi'.1 (hd v).hasFDerivAt x).smul_const _
  have h2 := second_derivative_symmetric h h1 u w
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
    smul_eq_mul] at h2
  simp only [dotProduct]
  rw [Finset.sum_congr rfl fun x _ => mul_comm (w x) _, h2]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **A gradient has symmetric partials** (Strzalecki, pp. 144, 175). -/
theorem IsGradient.symmetricPartials (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ := by
  intro v x y _
  have h1 := h.symm hd v (Pi.single y 1) (Pi.single x 1)
  rw [single_one_dotProduct, single_one_dotProduct] at h1
  rw [sharePartial_eq hd, sharePartial_eq hd, h1]

/-- With symmetric partials the bilinear form of the Jacobian is symmetric. -/
theorem SymmetricPartials.symm (h : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P)
    (v u w : X → ℝ) : w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w := by
  simp only [dotProduct, fderiv_eq_sum hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    ring
  · rw [h v x y hxy]
    ring

set_option maxSynthPendingDepth 3 in
/-- **Symmetric partials give a potential** (Strzalecki, pp. 144, 175). -/
theorem SymmetricPartials.exists_gradient (h : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P) :
    ∃ V, IsGradient V ρ := by
  have h1 : ∀ v, HasFDerivAt (fun v => pairing (ρ.P v)) (∑ x, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : X => ℝ) x).comp (fderiv ℝ ρ.P v)).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x)) v := fun v =>
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_pi'.1 (hd v).hasFDerivAt x).smul_const _
  obtain ⟨V, hV⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := fun v => pairing (ρ.P v)) isOpen_univ
    (fun v _ => (h1 v).differentiableAt.differentiableWithinAt) fun v _ u w => by
      have h2 := h.symm hd v u w
      rw [(h1 v).fderiv]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, smul_eq_mul]
      simp only [dotProduct] at h2
      rw [Finset.sum_congr rfl fun x _ => mul_comm _ (w x), h2]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  exact ⟨V, fun v => hV v (Set.mem_univ v)⟩

/-- **Symmetric partials are equivalent to `ρ = ∇V`** for some differentiable `V` (Strzalecki,
p. 144), for a differentiable `ρ`. -/
theorem claim_10_5_symmetric_iff_gradient (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ ↔ ∃ V, IsGradient V ρ :=
  ⟨fun h => h.exists_gradient hd, fun ⟨_, h⟩ => h.symmetricPartials hd⟩

/-! ### Gross substitutes and definiteness -/

/-- **The Jacobian as a weighted graph Laplacian**: with symmetric partials
`w · J w = -½ ∑_{x,y} (w_x - w_y)² ∂ρ_x/∂v_y`. -/
theorem jacobianForm_laplacian (hs : SymmetricPartials ρ) (hd : Differentiable ℝ ρ.P)
    (v w : X → ℝ) : jacobianForm ρ v w =
      -(1 / 2) * ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v := by
  have hsym : ∀ x y, sharePartial ρ x y v = sharePartial ρ y x v := fun x y => by
    by_cases hxy : x = y
    · rw [hxy]
    · exact hs v x y hxy
  have hcol : ∀ y, ∑ x, sharePartial ρ x y v = 0 := fun y => by
    have h1 := sum_fderiv hd v (Pi.single y 1)
    rwa [Finset.sum_congr rfl fun x _ => (sharePartial_eq hd x y v).symm] at h1
  have h1 : ∑ x, ∑ y, w x ^ 2 * sharePartial ρ x y v = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun y _ => hsym x y, hcol, mul_zero]
  have h2 : ∑ x, ∑ y, w y ^ 2 * sharePartial ρ x y v = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.mul_sum, hcol, mul_zero]
  have h3 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v =
      ∑ x, ∑ y, w x ^ 2 * sharePartial ρ x y v + ∑ x, ∑ y, w y ^ 2 * sharePartial ρ x y v -
        2 * ∑ x, ∑ y, w x * w y * sharePartial ρ x y v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h3, h1, h2, jacobianForm_eq hd]
  ring

/-- **Symmetric partials and gross substitutes imply that the Jacobian is symmetric and positive
semi-definite** (Strzalecki, p. 144). The weak form of gross substitutes is enough. -/
theorem claim_10_5_posSemidef (hs : SymmetricPartials ρ) (hg : WeakGrossSubstitutes ρ)
    (hd : Differentiable ℝ ρ.P) :
    (∀ v u w, w ⬝ᵥ fderiv ℝ ρ.P v u = u ⬝ᵥ fderiv ℝ ρ.P v w) ∧ PosSemidefJacobian ρ := by
  refine ⟨hs.symm hd, fun v w => ?_⟩
  rw [jacobianForm_laplacian hs hd]
  have h1 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v ≤ 0 :=
    Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => by
      by_cases hxy : x = y
      · simp [hxy]
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hg v x y hxy)
  linarith

/-- **With strict gross substitutes the Jacobian is positive definite** on the vectors with sum
zero: the conditions of Theorem 10.11 are weaker than those of Theorem 10.5 (Strzalecki,
p. 149). -/
theorem claim_10_8_posDef (hs : SymmetricPartials ρ) (hg : GrossSubstitutes ρ)
    (hd : Differentiable ℝ ρ.P) : PosDefJacobian ρ := by
  intro v w hw hne
  rw [jacobianForm_laplacian hs hd]
  have h0 : ∀ x y, (w x - w y) ^ 2 * sharePartial ρ x y v ≤ 0 := fun x y => by
    by_cases hxy : x = y
    · simp [hxy]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hg v x y hxy).le
  obtain ⟨x, y, hxy⟩ : ∃ x y, w x ≠ w y := by
    by_contra h
    push Not at h
    refine hne (funext fun x => ?_)
    rw [Finset.sum_congr rfl fun y _ => h y x, Finset.sum_const, nsmul_eq_mul] at hw
    have : Nonempty X := ⟨x⟩
    exact (mul_eq_zero.1 hw).resolve_left (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne')
  have h1 : (w x - w y) ^ 2 * sharePartial ρ x y v < 0 :=
    mul_neg_of_pos_of_neg (by have := sub_ne_zero.2 hxy; positivity)
      (hg v x y fun e => hxy (by rw [e]))
  have h2 : ∑ x, ∑ y, (w x - w y) ^ 2 * sharePartial ρ x y v < 0 :=
    Finset.sum_neg' (fun x _ => Finset.sum_nonpos fun y _ => h0 x y)
      ⟨x, Finset.mem_univ x, Finset.sum_neg' (fun y _ => h0 x y) ⟨y, Finset.mem_univ y, h1⟩⟩
  linarith

omit [DecidableEq X] in
/-- Positive definite Jacobians are positive semi-definite, under translation invariance. -/
theorem PosDefJacobian.posSemidef (h : PosDefJacobian ρ) (hT : TranslationInvariance ρ)
    (hd : Differentiable ℝ ρ.P) : PosSemidefJacobian ρ := by
  intro v w
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    simp [jacobianForm]
  let m : ℝ := (∑ x, w x) / Fintype.card X
  let u : X → ℝ := fun x => w x - m
  have hu : ∑ x, u x = 0 := by
    simp only [u, m, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp
    ring
  have e : w = u + fun _ => m := funext fun x => by simp [u]
  have h1 : jacobianForm ρ v w = jacobianForm ρ v u := by
    unfold jacobianForm
    rw [e, map_add, hT.fderiv_const hd, add_zero, add_dotProduct]
    have h2 : (fun _ : X => m) ⬝ᵥ fderiv ℝ ρ.P v u = 0 := by
      simp only [dotProduct, ← Finset.mul_sum, sum_fderiv hd, mul_zero]
    rw [h2, add_zero]
  rw [h1]
  by_cases h0 : u = 0
  · simp [jacobianForm, h0]
  · exact (h v u hu h0).le

/-! ### Every interior vector of shares is attained -/

omit [DecidableEq X] in
/-- A potential of `ρ` grows by `k` if all utilities grow by `k`, because the shares sum to
one. -/
theorem IsGradient.add_const (h : IsGradient V ρ) (v : X → ℝ) (k : ℝ) :
    V (fun x => v x + k) = V v + k := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (v + s • fun _ : X => (1 : ℝ)) - s) 0 t := by
    intro t
    have h2 := (h.hasDerivAt_line v (fun _ => 1) t).sub (hasDerivAt_id t)
    have h3 : ρ.P (v + t • fun _ : X => (1 : ℝ)) ⬝ᵥ (fun _ : X => (1 : ℝ)) = 1 := by
      simp only [dotProduct, mul_one, ρ.sum_eq_one]
    rw [h3, sub_self] at h2
    exact h2
  have h4 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) k 0
  have e : (v + k • fun _ : X => (1 : ℝ)) = fun x => v x + k := funext fun x => by simp
  simp only [zero_smul, add_zero, sub_zero, e] at h4
  linarith

omit [DecidableEq X] in
/-- **A gradient system is translation invariant.** -/
theorem IsGradient.translationInvariance (h : IsGradient V ρ) : TranslationInvariance ρ := by
  classical
  intro v k
  have h1 : HasFDerivAt (fun w : X → ℝ => V (fun x => w x + k))
      (pairing (ρ.P fun x => v x + k)) v :=
    (h fun x => v x + k).comp v ((hasFDerivAt_id v).add_const (fun _ : X => k))
  have h2 : (fun w : X → ℝ => V (fun x => w x + k)) = fun w => V w + k :=
    funext fun w => h.add_const w k
  rw [h2] at h1
  have h3 := h1.unique ((h v).add_const k)
  funext x
  have h4 := congrArg (fun L => L (Pi.single x 1)) h3
  simpa only [pairing_apply, dotProduct_single, mul_one] using h4

/-- **Condition (i) of Theorem 10.5 follows from condition (iii)**: symmetric partials imply
translation invariance, because the shares sum to one. -/
theorem SymmetricPartials.translationInvariance (h : SymmetricPartials ρ)
    (hd : Differentiable ℝ ρ.P) : TranslationInvariance ρ :=
  (h.exists_gradient hd).choose_spec.translationInvariance

/-- **Every interior vector of shares is attained.** Let `ρ = ∇V` with `V` convex, and let `ρ`
satisfy full limit demand. Then for all `p > 0` with sum one there is `v`
with `ρ(·, v) = p`: it minimises `V(v) - p · v`. -/
theorem IsGradient.exists_eq (h : IsGradient V ρ) (hV : ConvexOn ℝ Set.univ V)
    (hF : FullLimitDemand ρ) {p : X → ℝ} (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    ∃ v, ρ.P v = p := by
  have hX : Nonempty X := ρ.nonempty 0
  have hsub := h.isSubgradient hV
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun v => (h v).continuousAt
  let f : (X → ℝ) → ℝ := fun v => V v - p ⬝ᵥ v
  have hfc : Continuous f := hVc.sub (by unfold dotProduct; fun_prop)
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let m : ℝ := p x₀
  have hm : 0 < m := hp x₀
  have hu : ∀ x, ∃ u : X → ℝ, 1 - m / 2 < ρ.P u x := fun x => by
    obtain ⟨t, ht⟩ := ((hF 0 x).eventually (lt_mem_nhds (by linarith : 1 - m / 2 < 1))).exists
    exact ⟨_, ht⟩
  choose u hu using hu
  let C : ℝ := ∑ x, |V (u x) - ρ.P (u x) ⬝ᵥ u x|
  let N : Set (X → ℝ) := {v | (∀ y, v y ≤ 0) ∧ ∃ x, v x = 0}
  have hbound : ∀ v ∈ N, m / 2 * ‖v‖ - C ≤ f v := by
    rintro v ⟨hv, x, hx⟩
    have h1 := hsub (u x) v
    rw [dotProduct_sub] at h1
    have h2 : -C ≤ V (u x) - ρ.P (u x) ⬝ᵥ u x := by
      have h3 : |V (u x) - ρ.P (u x) ⬝ᵥ u x| ≤ C :=
        Finset.single_le_sum (f := fun x => |V (u x) - ρ.P (u x) ⬝ᵥ u x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      linarith [neg_abs_le (V (u x) - ρ.P (u x) ⬝ᵥ u x)]
    obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun y => |v y|) Finset.univ_nonempty
    have hnorm : ‖v‖ ≤ |v z| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y => hz y (Finset.mem_univ y)
    have hterm : ∀ y, 0 ≤ (ρ.P (u x) y - p y) * v y := fun y => by
      by_cases hy : y = x
      · rw [hy, hx, mul_zero]
      · have h4 := ρ.add_le_one (u x) hy
        have h5 := hx₀ y (Finset.mem_univ y)
        have h6 := hu x
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hv y)
    have h3 : m / 2 * |v z| ≤ ρ.P (u x) ⬝ᵥ v - p ⬝ᵥ v := by
      rw [← sub_dotProduct]
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (ρ.P (u x) - p) y * v y)
        (fun y _ => hterm y) (Finset.mem_univ z))
      by_cases hy : z = x
      · rw [hy, hx]
        simp
      · have h4 := ρ.add_le_one (u x) hy
        have h5 := hx₀ z (Finset.mem_univ z)
        have h6 := hu x
        rw [abs_of_nonpos (hv z), Pi.sub_apply]
        nlinarith [hv z]
    have h7 : m / 2 * ‖v‖ ≤ m / 2 * |v z| := mul_le_mul_of_nonneg_left hnorm (by linarith)
    simp only [f]
    linarith
  have hNclosed : IsClosed N := by
    have e : N = (⋂ y, {v : X → ℝ | v y ≤ 0}) ∩ ⋃ x, {v : X → ℝ | v x = 0} := by
      ext v
      simp [N]
    rw [e]
    exact (isClosed_iInter fun y => isClosed_le (continuous_apply y) continuous_const).inter
      (isClosed_iUnion_of_finite fun x => isClosed_eq (continuous_apply x) continuous_const)
  let R : ℝ := 2 / m * (|f 0| + |C|)
  have hR : 0 ≤ R := by positivity
  have h0N : (0 : X → ℝ) ∈ N := ⟨fun _ => le_rfl, hX.some, rfl⟩
  have hcomp := (isCompact_closedBall (0 : X → ℝ) R).inter_left hNclosed
  obtain ⟨v₀, hv₀, hmin⟩ := hcomp.exists_isMinOn ⟨0, h0N, by simpa using hR⟩
    hfc.continuousOn
  have hminN : ∀ v ∈ N, f v₀ ≤ f v := by
    intro v hv
    by_cases hball : ‖v‖ ≤ R
    · exact hmin ⟨hv, by simpa using hball⟩
    · have h1 : f v₀ ≤ f 0 := hmin ⟨h0N, by simpa using hR⟩
      have h2 := hbound v hv
      have h3 : m / 2 * R = |f 0| + |C| := by
        simp only [R]
        field_simp
      have h4 : m / 2 * R ≤ m / 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_left (not_le.1 hball).le (by linarith)
      linarith [le_abs_self (f 0), le_abs_self C]
  have hglob : ∀ v, f v₀ ≤ f v := by
    intro v
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have h1 := hminN (fun y => v y + -v x)
      ⟨fun y => by linarith [hx y (Finset.mem_univ y)], x, by ring⟩
    have h2 : f (fun y => v y + -v x) = f v := by
      simp only [f]
      rw [h.add_const]
      have h3 : p ⬝ᵥ (fun y => v y + -v x) = p ⬝ᵥ v - v x := by
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
        ring
      rw [h3]
      ring
    rwa [h2] at h1
  have hd : HasFDerivAt f (pairing (ρ.P v₀) - pairing p) v₀ := by
    have h1 := (h v₀).sub (pairing p).hasFDerivAt
    have e : (V - (pairing p : (X → ℝ) → ℝ)) = f := funext fun v => by
      simp only [Pi.sub_apply, f, pairing_apply]
    rwa [e] at h1
  have h0 : pairing (ρ.P v₀) - pairing p = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hglob) hd
  refine ⟨v₀, funext fun x => ?_⟩
  classical
  have h1 := congrArg (fun L => L (Pi.single x 1)) h0
  simp only [sub_apply, pairing_apply, dotProduct_single, mul_one, zero_apply] at h1
  linarith

/-! ### Theorem A.10.1 -/

omit [DecidableEq X] in
/-- Cyclic monotonicity in the sign convention of Chambers and Echenique. -/
theorem cyclicMonotonicity_iff : CyclicMonotonicity ρ ↔
    CE.Foundations.CyclicallyMonotone Set.univ fun v => {-ρ.P v} := by
  have key : ∀ (n : ℕ) (x z : ℕ → X → ℝ), (∀ i < n, z i ∈ ({-ρ.P (x i)} : Set (X → ℝ))) →
      ∑ i ∈ Finset.range n, z i ⬝ᵥ (x (i + 1) - x i) =
        ∑ i ∈ Finset.range n, ρ.P (x i) ⬝ᵥ (x i - x (i + 1)) := fun n x z hz =>
    Finset.sum_congr rfl fun i hi => by
      rw [Set.mem_singleton_iff.1 (hz i (Finset.mem_range.1 hi)), neg_dotProduct,
        ← dotProduct_neg, neg_sub]
  constructor
  · intro h n x z _ hz hc
    rw [key n x z hz]
    exact h n x hc
  · intro h n x hc
    have h1 := h n x (fun i => -ρ.P (x i)) (fun _ _ => trivial) (fun _ _ => rfl) hc
    rwa [key n x _ fun _ _ => rfl] at h1

omit [DecidableEq X] in
/-- Cyclic monotonicity is the existence of a function with subgradients `ρ`; no continuity is
needed. -/
theorem cyclicMonotonicity_iff_subgradient :
    CyclicMonotonicity ρ ↔ ∃ V, IsSubgradient V ρ := by
  have h1 := (CE.Foundations.theorem_1_9_finite_values (X := Set.univ)
    (ρ := fun v => {-ρ.P v}) Set.univ_nonempty
      (Or.inl fun _ _ => Set.singleton_nonempty _)).out 1 2
  rw [cyclicMonotonicity_iff, h1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun v => -u v, fun v w => ?_⟩
    have h2 := hu v trivial w trivial _ rfl
    rw [neg_dotProduct] at h2
    linarith
  · rintro ⟨V, hV⟩
    refine ⟨fun v => -V v, ?_⟩
    rintro v - w - _ rfl
    have h2 := hV v w
    rw [neg_dotProduct]
    linarith

omit [DecidableEq X] in
/-- **Theorem A.10.1, (a) iff (c)** (Strzalecki, p. 175), for every continuous `ρ`: cyclic
monotonicity holds iff `ρ = ∇V` for some convex and differentiable `V`. -/
theorem theorem_A_10_1_continuous (hc : Continuous ρ.P) :
    CyclicMonotonicity ρ ↔ ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ := by
  rw [cyclicMonotonicity_iff_subgradient]
  exact ⟨fun ⟨V, h⟩ => ⟨V, h.convexOn, h.isGradient hc⟩,
    fun ⟨V, h1, h2⟩ => ⟨V, h2.isSubgradient h1⟩⟩

omit [DecidableEq X] in
/-- The derivative of `t ↦ ρ(v + t w) · w` is the quadratic form of the Jacobian. -/
theorem hasDerivAt_share_line (hd : Differentiable ℝ ρ.P) (v w : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w) (jacobianForm ρ (v + t • w) w) t := by
  have h1 : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have h2 := hasDerivAt_pi.1 ((hd (v + t • w)).hasFDerivAt.comp_hasDerivAt t h1)
  have h3 : HasDerivAt (fun s : ℝ => ∑ x, ρ.P (v + s • w) x * w x)
      (∑ x, fderiv ℝ ρ.P (v + t • w) w x * w x) t :=
    HasDerivAt.fun_sum fun x _ => (h2 x).mul_const (w x)
  have e : jacobianForm ρ (v + t • w) w = ∑ x, fderiv ℝ ρ.P (v + t • w) w x * w x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  exact h3

omit [DecidableEq X] in
/-- A potential is convex iff the Jacobian is positive semi-definite. -/
theorem IsGradient.convexOn_iff (h : IsGradient V ρ) (hd : Differentiable ℝ ρ.P) :
    ConvexOn ℝ Set.univ V ↔ PosSemidefJacobian ρ := by
  constructor
  · intro hV v w
    have hs := h.isSubgradient hV
    have hm : Monotone fun s : ℝ => ρ.P (v + s • w) ⬝ᵥ w := by
      intro s t hst
      rcases hst.eq_or_lt with rfl | hlt
      · exact le_rfl
      have h1 := hs (v + s • w) (v + t • w)
      have h2 := hs (v + t • w) (v + s • w)
      have e1 : v + t • w - (v + s • w) = (t - s) • w := by module
      have e2 : v + s • w - (v + t • w) = (-(t - s)) • w := by module
      rw [e1, dotProduct_smul, smul_eq_mul] at h1
      rw [e2, dotProduct_smul, smul_eq_mul] at h2
      have h3 : 0 ≤ (t - s) * (ρ.P (v + t • w) ⬝ᵥ w - ρ.P (v + s • w) ⬝ᵥ w) := by linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (sub_pos.2 hlt))
    have h1 := hasDerivAt_share_line hd v w 0
    rw [zero_smul, add_zero] at h1
    rw [← h1.deriv]
    exact hm.deriv_nonneg
  · intro hp
    refine IsSubgradient.convexOn (ρ := ρ) fun v w => ?_
    have hm : Monotone fun s : ℝ => ρ.P (v + s • (w - v)) ⬝ᵥ (w - v) :=
      monotone_of_deriv_nonneg (fun s => (hasDerivAt_share_line hd v _ s).differentiableAt)
        fun s => by
          rw [(hasDerivAt_share_line hd v _ s).deriv]
          exact hp _ _
    obtain ⟨t, ht, h1⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => V (v + s • (w - v)))
      (fun s => ρ.P (v + s • (w - v)) ⬝ᵥ (w - v)) one_pos
      (fun s _ => (h.hasDerivAt_line v _ s).continuousAt.continuousWithinAt)
      fun s _ => h.hasDerivAt_line v _ s
    have h2 := hm ht.1.le
    simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at h1 h2
    have e : v + (w - v) = w := by abel
    rw [e] at h1
    linarith

/-- **Theorem A.10.1** (Strzalecki, p. 175). For a continuously differentiable `ρ` the following are
equivalent: (a) `ρ` satisfies cyclic monotonicity; (b) `ρ` has symmetric partials and a positive
semi-definite Jacobian; (c) `ρ = ∇V` for some convex and differentiable `V`. -/
theorem theorem_A_10_1 (h : ContDiff ℝ 1 ρ.P) :
    [CyclicMonotonicity ρ, SymmetricPartials ρ ∧ PosSemidefJacobian ρ,
      ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ].TFAE := by
  have hd : Differentiable ℝ ρ.P := h.differentiable one_ne_zero
  tfae_have 1 ↔ 3 := theorem_A_10_1_continuous h.continuous
  tfae_have 3 → 2 := fun ⟨V, h1, h2⟩ => ⟨h2.symmetricPartials hd, (h2.convexOn_iff hd).1 h1⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ => by
    obtain ⟨V, hV⟩ := h1.exists_gradient hd
    exact ⟨V, (hV.convexOn_iff hd).2 h2, hV⟩
  tfae_finish

/-- **Symmetric partials and positive semi-definiteness hold iff `ρ` is the gradient of a convex
function** (Strzalecki, p. 144). -/
theorem claim_10_5_convex_gradient (h : ContDiff ℝ 1 ρ.P) :
    SymmetricPartials ρ ∧ PosSemidefJacobian ρ ↔ ∃ V, ConvexOn ℝ Set.univ V ∧ IsGradient V ρ :=
  (theorem_A_10_1 h).out 2 3

end Strzalecki.DiscreteChoice
