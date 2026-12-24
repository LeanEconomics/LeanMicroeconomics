/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# When is the marginal cost of utility convex? (Footnote 9, p. 273)

Laffont and Martimort, p. 273. For a utility `u` with inverse `h`, `h' = 1/u'(h)`. The footnote says
that `h'` is convex when prudence is less than three times risk aversion, `p_u < 3 r_u`, and that
this holds for every utility with constant relative risk aversion.

* `footnote_7_9`: `p_u < 3 r_u` makes `h'` strictly convex, `p_u = 3 r_u` makes it affine at the
  margin, and `p_u > 3 r_u` makes it strictly concave;
* `footnote_7_9_crra`: with constant relative risk aversion `ρ > 0` the condition holds iff
  `ρ > 1/2`;
* `footnote_7_9_printed_false`: for `ρ = 1/3` the condition fails and `h'` is not convex.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

/-- The absolute risk aversion `-u''/u'`. -/
noncomputable def riskAversionCoeff (u1 u2 : ℝ → ℝ) (x : ℝ) : ℝ := -u2 x / u1 x

/-- The absolute prudence `-u'''/u''`. -/
noncomputable def prudenceCoeff (u2 u3 : ℝ → ℝ) (x : ℝ) : ℝ := -u3 x / u2 x

/-- A utility on an open interval `X` with three derivatives `u1 > 0`, `u2 < 0`, `u3`, and its
inverse `h` on the open interval `J` of utility levels. -/
structure ThriceUtility (X J : Set ℝ) (u u1 u2 u3 h : ℝ → ℝ) : Prop where
  convex : Convex ℝ J
  isOpen : IsOpen J
  h_mem : ∀ v ∈ J, h v ∈ X
  d1 : ∀ x ∈ X, HasDerivAt u (u1 x) x
  d2 : ∀ x ∈ X, HasDerivAt u1 (u2 x) x
  d3 : ∀ x ∈ X, HasDerivAt u2 (u3 x) x
  pos : ∀ x ∈ X, 0 < u1 x
  neg : ∀ x ∈ X, u2 x < 0
  dh : ∀ v ∈ J, HasDerivAt h (1 / u1 (h v)) v

namespace ThriceUtility

variable {X J : Set ℝ} {u u1 u2 u3 h : ℝ → ℝ}

/-- The second derivative of `h` is `-u''/u'³`. -/
theorem second (H : ThriceUtility X J u u1 u2 u3 h) {v : ℝ} (hv : v ∈ J) :
    HasDerivAt (fun v => 1 / u1 (h v)) (-u2 (h v) / u1 (h v) ^ 3) v := by
  have hx := H.h_mem v hv
  have hne := (H.pos _ hx).ne'
  have := (((H.d2 _ hx).comp v (H.dh v hv)).inv hne)
  simp only [one_div]
  refine this.congr_deriv ?_
  simp only [Function.comp]
  field_simp

/-- The third derivative of `h` is `(3 u''² - u' u''')/u'⁵`. -/
theorem third (H : ThriceUtility X J u u1 u2 u3 h) {v : ℝ} (hv : v ∈ J) :
    HasDerivAt (fun v => -u2 (h v) / u1 (h v) ^ 3)
      ((3 * u2 (h v) ^ 2 - u1 (h v) * u3 (h v)) / u1 (h v) ^ 5) v := by
  have hx := H.h_mem v hv
  have hne := (H.pos _ hx).ne'
  have a := ((H.d3 _ hx).comp v (H.dh v hv)).neg
  have b := ((H.d2 _ hx).comp v (H.dh v hv)).pow 3
  have := a.div b (pow_ne_zero 3 hne)
  refine this.congr_deriv ?_
  simp only [Function.comp, Pi.neg_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The sign of the third derivative of `h` is the sign of `3 r_u - p_u`. -/
theorem sign (H : ThriceUtility X J u u1 u2 u3 h) {x : ℝ} (hx : x ∈ X) :
    (prudenceCoeff u2 u3 x < 3 * riskAversionCoeff u1 u2 x ↔ 0 < 3 * u2 x ^ 2 - u1 x * u3 x) ∧
      (3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x ↔
        3 * u2 x ^ 2 - u1 x * u3 x < 0) := by
  have h1 := H.pos x hx
  have h2 := H.neg x hx
  have e : 3 * riskAversionCoeff u1 u2 x - prudenceCoeff u2 u3 x =
      (3 * u2 x ^ 2 - u1 x * u3 x) / (u1 x * -u2 x) := by
    have := h1.ne'
    have := h2.ne
    simp only [riskAversionCoeff, prudenceCoeff]
    field_simp
    ring
  have h3 : 0 < u1 x * -u2 x := mul_pos h1 (neg_pos.2 h2)
  constructor
  · rw [← sub_pos, e, div_pos_iff_of_pos_right h3]
  · rw [← sub_neg, e, div_neg_iff]
    constructor
    · rintro (h | h)
      · exact absurd h.2 (not_lt.2 h3.le)
      · exact h.1
    · exact fun h => Or.inr ⟨h, h3⟩

end ThriceUtility

/-- **Footnote 9** (Laffont-Martimort, p. 273), first claim, "we let the reader check". If
`p_u < 3 r_u` everywhere, the marginal cost of utility `h' = 1/u'(h)` is strictly convex. If
`p_u > 3 r_u` everywhere, it is strictly concave. -/
theorem footnote_7_9 {X J : Set ℝ} {u u1 u2 u3 h : ℝ → ℝ} (H : ThriceUtility X J u u1 u2 u3 h) :
    ((∀ x ∈ X, prudenceCoeff u2 u3 x < 3 * riskAversionCoeff u1 u2 x) →
      StrictConvexOn ℝ J fun v => 1 / u1 (h v)) ∧
    ((∀ x ∈ X, 3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x) →
      StrictConcaveOn ℝ J fun v => 1 / u1 (h v)) := by
  have hc : ContinuousOn (fun v => 1 / u1 (h v)) J :=
    fun v hv => (H.second hv).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J :=
    fun v hv => (H.third hv).continuousAt.continuousWithinAt
  have hd : ∀ v ∈ J, deriv (fun v => 1 / u1 (h v)) v = -u2 (h v) / u1 (h v) ^ 3 :=
    fun v hv => (H.second hv).deriv
  have hi : interior J = J := H.isOpen.interior_eq
  constructor
  · intro hp
    refine StrictMonoOn.strictConvexOn_of_deriv H.convex hc ?_
    rw [hi]
    have : StrictMonoOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J := by
      refine strictMonoOn_of_deriv_pos H.convex hc2 fun v hv => ?_
      rw [hi] at hv
      rw [(H.third hv).deriv]
      have hx := H.h_mem v hv
      exact div_pos ((H.sign hx).1.1 (hp _ hx)) (pow_pos (H.pos _ hx) 5)
    exact fun a ha b hb hab => by rw [hd a ha, hd b hb]; exact this ha hb hab
  · intro hp
    refine StrictAntiOn.strictConcaveOn_of_deriv H.convex hc ?_
    rw [hi]
    have : StrictAntiOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J := by
      refine strictAntiOn_of_deriv_neg H.convex hc2 fun v hv => ?_
      rw [hi] at hv
      rw [(H.third hv).deriv]
      have hx := H.h_mem v hv
      exact div_neg_of_neg_of_pos ((H.sign hx).2.1 (hp _ hx)) (pow_pos (H.pos _ hx) 5)
    exact fun a ha b hb hab => by rw [hd a ha, hd b hb]; exact this ha hb hab

/-- **Footnote 9** (Laffont-Martimort, p. 273), second claim, corrected. A utility with constant
relative risk aversion `ρ > 0` has marginal utility `x^(-ρ)`. Its risk aversion is `ρ/x`, its
prudence `(ρ + 1)/x`, and the condition `p_u < 3 r_u` holds iff `ρ > 1/2`; it is reversed iff
`ρ < 1/2`. -/
theorem footnote_7_9_crra {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ (-ρ)) (-ρ * x ^ (-ρ - 1)) x ∧
      HasDerivAt (fun x : ℝ => -ρ * x ^ (-ρ - 1)) (ρ * (ρ + 1) * x ^ (-ρ - 2)) x ∧
      riskAversionCoeff (fun x => x ^ (-ρ)) (fun x => -ρ * x ^ (-ρ - 1)) x = ρ / x ∧
      prudenceCoeff (fun x => -ρ * x ^ (-ρ - 1)) (fun x => ρ * (ρ + 1) * x ^ (-ρ - 2)) x =
        (ρ + 1) / x ∧
      ((ρ + 1) / x < 3 * (ρ / x) ↔ 1 / 2 < ρ) ∧ (3 * (ρ / x) < (ρ + 1) / x ↔ ρ < 1 / 2) := by
  have p0 := Real.rpow_pos_of_pos hx (-ρ)
  have e1 : x ^ (-ρ - 1) = x ^ (-ρ) / x := by rw [Real.rpow_sub_one hx.ne']
  have e2 : x ^ (-ρ - 2) = x ^ (-ρ) / x ^ 2 := by
    rw [Real.rpow_sub hx]; norm_num
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hx.ne'), ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Real.hasDerivAt_rpow_const (p := -ρ - 1)
      (Or.inl hx.ne')).const_mul (-ρ)).congr_deriv ?_
    rw [show -ρ - 1 - 1 = -ρ - 2 by ring]; ring
  · simp only [riskAversionCoeff, e1]
    field_simp
  · simp only [prudenceCoeff, e1, e2]
    field_simp
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hx]
    constructor <;> intro h <;> linarith
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hx]
    constructor <;> intro h <;> linarith

/-- The utility `u(x) = (3/2) x^(2/3)` on `x > 0`, with constant relative risk aversion `1/3`, and
its inverse `h(v) = (2v/3)^(3/2)`. -/
theorem thirdRoot_utility : ThriceUtility (Set.Ioi 0) (Set.Ioi 0)
    (fun x => 3 / 2 * x ^ (2 / 3 : ℝ)) (fun x => x ^ (-(1 / 3) : ℝ))
    (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ))
    (fun x => 1 / 3 * (1 / 3 + 1) * x ^ (-(1 / 3) - 2 : ℝ))
    (fun v => (2 / 3 * v) ^ (3 / 2 : ℝ)) := by
  refine ⟨convex_Ioi 0, isOpen_Ioi, fun v hv => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => Real.rpow_pos_of_pos hx _, fun x hx => ?_, fun v hv => ?_⟩
  · exact Real.rpow_pos_of_pos (mul_pos (by norm_num) hv) _
  · refine ((Real.hasDerivAt_rpow_const (p := 2 / 3)
      (Or.inl (ne_of_gt hx))).const_mul (3 / 2)).congr_deriv ?_
    rw [show (2 / 3 - 1 : ℝ) = -(1 / 3) by norm_num]; ring
  · exact (footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx).1
  · exact (footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx).2.1
  · have := Real.rpow_pos_of_pos (show (0 : ℝ) < x from hx) (-(1 / 3) - 1)
    linarith
  · have hw : (0 : ℝ) < 2 / 3 * v := mul_pos (by norm_num) hv
    have h1 : HasDerivAt (fun v : ℝ => 2 / 3 * v) (2 / 3) v := by
      simpa using (hasDerivAt_id v).const_mul (2 / 3 : ℝ)
    refine (h1.rpow_const (p := 3 / 2) (Or.inl hw.ne')).congr_deriv ?_
    rw [← Real.rpow_mul hw.le, one_div, ← Real.rpow_neg hw.le]
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      show (-(3 / 2 * -(1 / 3)) : ℝ) = 1 / 2 by norm_num]
    ring

/-- **Footnote 9 as printed is false** (Laffont-Martimort, p. 273): it says that `p_u < 3 r_u`, and
hence the convexity of `h'`, holds for every utility with constant relative risk aversion. With
relative risk aversion `1/3` the inequality is reversed everywhere and `h'` is not convex. -/
theorem footnote_7_9_printed_false : ∃ u1 u2 u3 h : ℝ → ℝ,
    ThriceUtility (Set.Ioi 0) (Set.Ioi 0) (fun x => 3 / 2 * x ^ (2 / 3 : ℝ)) u1 u2 u3 h ∧
      (∀ x : ℝ, 0 < x → x * riskAversionCoeff u1 u2 x = 1 / 3) ∧
      (∀ x : ℝ, 0 < x → 3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x) ∧
      ¬ ConvexOn ℝ (Set.Ioi 0) fun v => 1 / u1 (h v) := by
  have hr : ∀ x : ℝ, 0 < x → _ := fun x hx => footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx
  have h3 : ∀ x : ℝ, 0 < x → 3 * riskAversionCoeff (fun x => x ^ (-(1 / 3) : ℝ))
      (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ)) x <
        prudenceCoeff (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ))
          (fun x => 1 / 3 * (1 / 3 + 1) * x ^ (-(1 / 3) - 2 : ℝ)) x := by
    intro x hx
    rw [(hr x hx).2.2.1, (hr x hx).2.2.2.1]
    exact (hr x hx).2.2.2.2.2.2 (by norm_num)
  refine ⟨_, _, _, _, thirdRoot_utility, fun x hx => ?_, h3, fun hc => ?_⟩
  · rw [(hr x hx).2.2.1, mul_div_cancel₀ _ hx.ne']
  · have hs := (footnote_7_9 thirdRoot_utility).2 h3
    have one : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 one_pos
    have two : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 two_pos
    have a := hc.2 one two (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have b := hs.2 one two (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    exact absurd a (not_le.2 b)

end Incentives.MixedModels
