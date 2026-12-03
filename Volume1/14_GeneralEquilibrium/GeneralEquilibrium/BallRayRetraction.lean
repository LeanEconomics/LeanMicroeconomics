/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, KrepsFoundations contributors
-/
import GeneralEquilibrium.FixedPoint.BrouwerBall

/-!
# The literal ray construction in Figure A8.1

Kreps I, Appendix 8, p. 536. Starting at `y = f x`, the ray through `x` reaches the
unit sphere at the explicit quadratic root below. Its parameter is nonnegative beyond
`x`, the endpoint is on the sphere, boundary points are fixed, and the construction
is continuous whenever `x ≠ f x`. The final no-retraction result is derived from the
independently proved Brouwer theorem, rather than assumed.

The quadratic identities adapt the attributed local `FixedPoint/BrouwerBall.lean`,
originally Robert Kirkby's LeanEconomics proof at revision
`04deccaf63f7e95d0d23c50fed44c7ea69f57e5a`. Here they are exported for arbitrary pairs
of points and for continuous maps, without the upstream smooth approximation step.
-/

namespace Kreps.GeneralEquilibrium

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared length of the direction from the ray's origin to its through-point. -/
noncomputable def rayQuadraticA (x y : E) : ℝ := ⟪x - y, x - y⟫

/-- Linear term in the sphere-intersection equation based at the through-point. -/
noncomputable def rayQuadraticB (x y : E) : ℝ := ⟪x, x - y⟫

/-- Constant term in the sphere-intersection equation. -/
noncomputable def rayQuadraticC (x : E) : ℝ := ⟪x, x⟫ - 1

/-- Discriminant of the ray/sphere intersection. -/
noncomputable def rayDiscriminant (x y : E) : ℝ :=
  rayQuadraticB x y ^ 2 - rayQuadraticA x y * rayQuadraticC x

/-- The outward root, measured from `x` along the direction `x-y`. -/
noncomputable def rayExtensionParameter (x y : E) : ℝ :=
  (-rayQuadraticB x y + Real.sqrt (rayDiscriminant x y)) / rayQuadraticA x y

/-- The point where the ray from `y` through `x` reaches the unit sphere. -/
noncomputable def ballRayEndpoint (x y : E) : E :=
  x + rayExtensionParameter x y • (x - y)

/-- Distinct ray points give a positive quadratic coefficient. -/
theorem rayQuadraticA_pos {x y : E} (hne : x ≠ y) : 0 < rayQuadraticA x y := by
  rw [rayQuadraticA, real_inner_self_eq_norm_sq]
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  positivity

/-- The identity relating the linear coefficient to the distances of the two ray points. -/
theorem rayQuadratic_identity (x y : E) :
    2 * rayQuadraticB x y = ‖x‖ ^ 2 - ‖y‖ ^ 2 + rayQuadraticA x y := by
  simp only [rayQuadraticB, rayQuadraticA, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- On the unit ball, the discriminant is nonnegative and at least the squared linear term. -/
theorem rayDiscriminant_bounds {x y : E} (hx : ‖x‖ ≤ 1) :
    0 ≤ rayDiscriminant x y ∧ rayQuadraticB x y ^ 2 ≤ rayDiscriminant x y := by
  have ha : 0 ≤ rayQuadraticA x y := real_inner_self_nonneg
  have hc : rayQuadraticC x ≤ 0 := by
    rw [rayQuadraticC, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x]
  have hprod := mul_nonpos_of_nonneg_of_nonpos ha hc
  dsimp [rayDiscriminant]
  constructor <;> nlinarith [sq_nonneg (rayQuadraticB x y)]

/-- The ray goes outward from `x`; it does not reverse toward `y`. -/
theorem rayExtensionParameter_nonneg {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    0 ≤ rayExtensionParameter x y := by
  have hD := rayDiscriminant_bounds (y := y) hx
  have hs := Real.sq_sqrt hD.1
  have hs0 := Real.sqrt_nonneg (rayDiscriminant x y)
  have hb : rayQuadraticB x y ≤ Real.sqrt (rayDiscriminant x y) := by nlinarith
  exact div_nonneg (by linarith) (rayQuadraticA_pos hne).le

/-- The formula really lies on the ray from `y` through `x`, at or beyond `x`. -/
theorem ballRayEndpoint_on_ray {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    ∃ t : ℝ, 1 ≤ t ∧ ballRayEndpoint x y = y + t • (x - y) := by
  refine ⟨1 + rayExtensionParameter x y, by linarith [rayExtensionParameter_nonneg hx hne], ?_⟩
  simp only [ballRayEndpoint, add_smul, one_smul]
  abel

/-- Substitution of the outward quadratic root gives a point exactly on the unit sphere. -/
theorem ballRayEndpoint_norm {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    ‖ballRayEndpoint x y‖ = 1 := by
  have ha := rayQuadraticA_pos hne
  have hD := (rayDiscriminant_bounds (y := y) hx).1
  let s := Real.sqrt (rayDiscriminant x y)
  let l := rayExtensionParameter x y
  have hs2 : s ^ 2 = rayQuadraticB x y ^ 2 - rayQuadraticA x y * rayQuadraticC x :=
    Real.sq_sqrt hD
  have hl : l * rayQuadraticA x y = s - rayQuadraticB x y := by
    dsimp [l, rayExtensionParameter, s]
    field_simp
    ring
  have hinner : ⟪ballRayEndpoint x y, ballRayEndpoint x y⟫ =
      ⟪x, x⟫ + 2 * l * rayQuadraticB x y + l ^ 2 * rayQuadraticA x y := by
    simp only [ballRayEndpoint, rayQuadraticB, rayQuadraticA, l, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, real_inner_comm x (x - y)]
    simp only [RCLike.conj_to_real]
    ring
  have hkey : rayQuadraticA x y *
      (2 * l * rayQuadraticB x y + l ^ 2 * rayQuadraticA x y + rayQuadraticC x) = 0 := by
    linear_combination (l * rayQuadraticA x y + s + rayQuadraticB x y) * hl + hs2
  have hkey' := (mul_eq_zero.mp hkey).resolve_left ha.ne'
  have hnormsq : ‖ballRayEndpoint x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    dsimp [rayQuadraticC] at hkey'
    linarith
  nlinarith [norm_nonneg (ballRayEndpoint x y)]

/-- If the through-point is already on the boundary and the origin is in the ball,
the outward ray endpoint is that through-point. -/
theorem ballRayEndpoint_boundary {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    ballRayEndpoint x y = x := by
  have hc : rayQuadraticC x = 0 := by simp [rayQuadraticC, hx]
  have hb : 0 ≤ rayQuadraticB x y := by
    have hr := rayQuadratic_identity x y
    have ha : 0 ≤ rayQuadraticA x y := real_inner_self_nonneg
    rw [hx] at hr
    nlinarith [norm_nonneg y]
  have hl : rayExtensionParameter x y = 0 := by
    simp only [rayExtensionParameter, rayDiscriminant, hc, mul_zero, sub_zero,
      Real.sqrt_sq hb, neg_add_cancel, zero_div]
  simp only [ballRayEndpoint, hl, zero_smul, add_zero]

/-- The ray map is continuous for a continuous map with no coincidences on the ball. -/
theorem ballRayEndpoint_continuous {f : E → E}
    (hf : ContinuousOn f (closedBall 0 1))
    (hne : ∀ x ∈ closedBall (0 : E) 1, f x ≠ x) :
    ContinuousOn (fun x => ballRayEndpoint x (f x)) (closedBall 0 1) := by
  have hu : ContinuousOn (fun x => x - f x) (closedBall 0 1) := continuousOn_id.sub hf
  have ha : ContinuousOn (fun x => ⟪x - f x, x - f x⟫) (closedBall 0 1) := hu.inner hu
  have hb : ContinuousOn (fun x => ⟪x, x - f x⟫) (closedBall 0 1) :=
    continuousOn_id.inner hu
  have hc : ContinuousOn (fun x : E => ⟪x, x⟫ - (1 : ℝ)) (closedBall 0 1) :=
    (continuousOn_id.inner continuousOn_id).sub continuousOn_const
  have hD := (hb.pow 2).sub (ha.mul hc)
  have hl := (hb.neg.add hD.sqrt).div ha (fun x hx => (rayQuadraticA_pos (hne x hx).symm).ne')
  exact continuousOn_id.add (hl.smul hu)

/-- There is no continuous retraction of a finite-dimensional ball onto its boundary.
This derives the obstruction independently from the proved Brouwer theorem. -/
theorem no_continuous_ball_retraction [FiniteDimensional ℝ E] {r : E → E}
    (hc : ContinuousOn r (closedBall 0 1))
    (hs : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1)
    (hi : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  obtain ⟨x, hx, hfix⟩ := FixedPoint.brouwer_closedBall hc.neg (fun x hx => by
    rw [mem_closedBall_zero_iff]
    change ‖-r x‖ ≤ 1
    rw [norm_neg, hs x hx])
  change -r x = x at hfix
  have hxnorm : ‖x‖ = 1 := by
    calc
      ‖x‖ = ‖-r x‖ := congrArg norm hfix.symm
      _ = 1 := by rw [norm_neg, hs x hx]
  rw [hi x hxnorm] at hfix
  have hsmul : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hfix
  have hxzero : x = 0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  rw [hxzero, norm_zero] at hxnorm
  norm_num at hxnorm

/-- Figure A8.1's construction and contradiction, for the literal two-dimensional disk. -/
theorem figure_A8_1 {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f (closedBall 0 1)) (hm : Set.MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = x := by
  by_contra hn
  push Not at hn
  apply no_continuous_ball_retraction (ballRayEndpoint_continuous hf hn)
  · intro x hx
    exact ballRayEndpoint_norm (mem_closedBall_zero_iff.mp hx) (hn x hx).symm
  · intro x hx
    exact ballRayEndpoint_boundary hx
      (mem_closedBall_zero_iff.mp (hm (mem_closedBall_zero_iff.mpr hx.le)))

end Kreps.GeneralEquilibrium
