/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationMarginals

/-!
# Conditional distributions of affiliated variables

Krishna, *Auction Theory*, Appendix D, pp. 286-287. The joint density is `f (x, y)`; the
conditioning variable `x` is in any lattice `α`, so that `α = ℝ` is the case of two variables and
`α = ι → ℝ` or `α = ℝ × ℝ` the case of several conditioning variables, which the book treats in
one paragraph at the end of p. 287. The density is extended by zero outside the product of
intervals, so all integrals are over the whole space.

* `condMass`, `condDensity`, `condCdf`: the marginal density of `X`, the conditional density
  `f (y | x)` and the conditional distribution function `F (y | x)`.
* `equation_D_3`, `equation_D_4`, with the converses on products of sets where `f > 0`.
* `condDensity_likelihood_ratio_monotoneOn`, `condDensity_hazard_rate_le`,
  `condDensity_reverse_hazard_rate_le`, `condCdf_antitone`: the four stochastic orders.

No continuity or positivity of `f` is assumed: ratios are compared where the denominators are
positive, and each inequality is also given without division.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β : Type*}

/-- The marginal density of `X` at `x`: the integral of the joint density over `y`. -/
noncomputable def condMass [MeasureSpace β] (f : α × β → ℝ) (x : α) : ℝ :=
  ∫ y, f (x, y)

/-- Krishna, p. 286: the conditional density `f (y | x)` of `Y` given `X = x`. -/
noncomputable def condDensity [MeasureSpace β] (f : α × β → ℝ) (x : α) (y : β) : ℝ :=
  f (x, y) / condMass f x

/-- Krishna, p. 286: the conditional distribution function `F (y | x)`. For a vector `y` it is
the probability that all coordinates are at most those of `y`. -/
noncomputable def condCdf [MeasureSpace β] [Preorder β] (f : α × β → ℝ) (x : α) (y : β) : ℝ :=
  ∫ t in Set.Iic y, condDensity f x t

/-- The marginal density is nonnegative. -/
theorem condMass_nonneg [MeasureSpace β] {f : α × β → ℝ} (hf0 : ∀ p, 0 ≤ f p) (x : α) :
    0 ≤ condMass f x :=
  integral_nonneg fun _ => hf0 _

/-- The conditional density is nonnegative. -/
theorem condDensity_nonneg [MeasureSpace β] {f : α × β → ℝ} (hf0 : ∀ p, 0 ≤ f p) (x : α) (y : β) :
    0 ≤ condDensity f x y :=
  div_nonneg (hf0 _) (condMass_nonneg hf0 x)

/-- The conditional density is integrable when the slice is. -/
theorem integrable_condDensity [MeasureSpace β] {f : α × β → ℝ} {x : α}
    (hi : Integrable fun y => f (x, y)) : Integrable (condDensity f x) :=
  hi.div_const _

/-- The conditional density integrates to one where the marginal density is positive. -/
theorem integral_condDensity [MeasureSpace β] {f : α × β → ℝ} {x : α} (hx : 0 < condMass f x) :
    ∫ y, condDensity f x y = 1 := by
  simp only [condDensity]
  rw [integral_div]
  exact div_self hx.ne'

/-- The joint density is the conditional density times the marginal density. -/
theorem condDensity_mul_condMass [MeasureSpace β] {f : α × β → ℝ} {x : α}
    (hx : 0 < condMass f x) (y : β) : condDensity f x y * condMass f x = f (x, y) :=
  div_mul_cancel₀ _ hx.ne'

/-- The conditional density of several variables given another is affiliated. -/
theorem Affiliated.condDensity [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (x : α) : Affiliated (condDensity f x) := by
  have h1 : Affiliated fun y => f (x, y) :=
    hf.comp (φ := fun y => (x, y)) (fun y z => by simp) fun y z => by simp
  have h2 := h1.const_mul (condMass f x)⁻¹
  convert h2 using 1
  funext y
  simp only [Krishna.Foundations.condDensity]
  rw [div_eq_inv_mul]

/-- **Equation (D.3)** (Krishna, p. 286): the ratio `f (x, y') / f (x, y)` is nondecreasing in `x`,
for `y ≤ y'`, where the denominators are positive. -/
theorem equation_D_3 [Lattice α] [Lattice β] {f : α × β → ℝ} (hf : Affiliated f) {x x' : α}
    {y y' : β} (hx : x ≤ x') (hy : y ≤ y') (h0 : 0 < f (x, y)) (h0' : 0 < f (x', y)) :
    f (x, y') / f (x, y) ≤ f (x', y') / f (x', y) := by
  rw [div_le_div_iff₀ h0 h0']
  linarith [hf.cross_le hx hy]

/-- **Equation (D.3)** is equivalent to (D.1), for two variables whose density is positive on a
product of sets (Krishna, p. 286). -/
theorem equation_D_3_iff {A B : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : ∀ x ∈ A, ∀ y ∈ B, 0 < f (x, y)) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x ≤ x' → y ≤ y' →
      f (x, y') / f (x, y) ≤ f (x', y') / f (x', y) := by
  constructor
  · intro h x hx x' hx' y hy y' hy' hxx hyy
    have := h (x', y) ⟨hx', hy⟩ (x, y') ⟨hx, hy'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxx, sup_eq_right.2 hyy, inf_eq_right.2 hxx,
      inf_eq_left.2 hyy] at this
    rw [div_le_div_iff₀ (hf x hx y hy) (hf x' hx' y hy)]
    linarith
  · rintro h ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    simp only at hx hy hx' hy'
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x x' with h1 | h1 <;> rcases le_total y y' with h2 | h2
    · simp [h1, h2, mul_comm]
    · have := h x hx x' hx' y' hy' y hy h1 h2
      rw [div_le_div_iff₀ (hf x hx y' hy') (hf x' hx' y' hy')] at this
      simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      linarith
    · have := h x' hx' x hx y hy y' hy' h1 h2
      rw [div_le_div_iff₀ (hf x' hx' y hy) (hf x hx y hy)] at this
      simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      linarith
    · simp [h1, h2]

/-- The likelihood ratio inequality for conditional densities, without division:
`f (y | x') f (y' | x) ≤ f (y | x) f (y' | x')` for `x ≤ x'` and `y ≤ y'`. -/
theorem condDensity_cross_le [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y') :
    condDensity f x' y * condDensity f x y' ≤ condDensity f x y * condDensity f x' y' := by
  have h := hf.cross_le hx hy
  have h0 := mul_nonneg (inv_nonneg.2 (condMass_nonneg hf0 x))
    (inv_nonneg.2 (condMass_nonneg hf0 x'))
  have := mul_le_mul_of_nonneg_left h h0
  simp only [condDensity, div_eq_mul_inv]
  linarith

/-- **Equation (D.4)** (Krishna, p. 287): `f (y | x') / f (y | x) ≤ f (y' | x') / f (y' | x)` for
`x ≤ x'` and `y ≤ y'`, where the denominators are positive. -/
theorem equation_D_4 [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y')
    (h0 : 0 < condDensity f x y) (h0' : 0 < condDensity f x y') :
    condDensity f x' y / condDensity f x y ≤ condDensity f x' y' / condDensity f x y' := by
  rw [div_le_div_iff₀ h0 h0']
  linarith [condDensity_cross_le hf hf0 hx hy]

/-- **Equation (D.4)** is equivalent to (D.1) (Krishna, pp. 286-287), for two variables whose
density is positive on a product of sets and has positive marginal density. -/
theorem equation_D_4_iff {A B : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : ∀ x ∈ A, ∀ y ∈ B, 0 < f (x, y))
    (hm : ∀ x ∈ A, 0 < condMass f x) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x ≤ x' → y ≤ y' →
      condDensity f x' y / condDensity f x y ≤ condDensity f x' y' / condDensity f x y' := by
  rw [equation_D_3_iff hf]
  refine forall₂_congr fun x hx => forall₂_congr fun x' hx' => forall₂_congr fun y hy =>
    forall₂_congr fun y' hy' => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have p : ∀ x ∈ A, ∀ y ∈ B, 0 < condDensity f x y := fun x hx y hy =>
    div_pos (hf x hx y hy) (hm x hx)
  rw [div_le_div_iff₀ (hf x hx y hy) (hf x' hx' y hy),
    div_le_div_iff₀ (p x hx y hy) (p x hx y' hy')]
  simp only [condDensity]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (condMass f x') (condMass f x),
    div_le_div_iff_of_pos_right (mul_pos (hm x hx) (hm x' hx')), mul_comm (f (x', y)),
    mul_comm (f (x', y'))]

/-- **Monotone likelihood ratio property** (Krishna, p. 287): for `x ≤ x'` the likelihood ratio
`f (· | x') / f (· | x)` is nondecreasing, where the denominator is positive. -/
theorem condDensity_likelihood_ratio_monotoneOn [Lattice α] [Lattice β] [MeasureSpace β]
    {f : α × β → ℝ} (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') :
    MonotoneOn (fun y => condDensity f x' y / condDensity f x y)
      {y | 0 < condDensity f x y} :=
  fun _ hy _ hy' hyy => equation_D_4 hf hf0 hx hyy hy hy'

/-- The hazard rate comparison without division: for `x ≤ x'`,
`f (y | x') P(Y > y | x) ≤ f (y | x) P(Y > y | x')`. -/
theorem condDensity_mul_integral_Ioi_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (y : ℝ) :
    condDensity f x' y * ∫ t in Set.Ioi y, condDensity f x t ≤
      condDensity f x y * ∫ t in Set.Ioi y, condDensity f x' t := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_condDensity hi).const_mul _).integrableOn
    ((integrable_condDensity hi').const_mul _).integrableOn measurableSet_Ioi fun t ht => ?_
  exact condDensity_cross_le hf hf0 hx (le_of_lt ht)

/-- The reverse hazard rate comparison without division: for `x ≤ x'`,
`f (y | x) F (y | x') ≤ f (y | x') F (y | x)`. -/
theorem condDensity_mul_condCdf_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (y : ℝ) :
    condDensity f x y * condCdf f x' y ≤ condDensity f x' y * condCdf f x y := by
  unfold condCdf
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_condDensity hi').const_mul _).integrableOn
    ((integrable_condDensity hi).const_mul _).integrableOn measurableSet_Iic fun t ht => ?_
  have := condDensity_cross_le hf hf0 hx (show t ≤ y from ht)
  linarith

/-- `P(Y > y | x) = 1 - F (y | x)`. -/
theorem integral_Ioi_condDensity {f : α × ℝ → ℝ} {x : α} (hi : Integrable fun y => f (x, y))
    (hm : 0 < condMass f x) (y : ℝ) :
    ∫ t in Set.Ioi y, condDensity f x t = 1 - condCdf f x y := by
  have := integral_add_compl (measurableSet_Iic (a := y)) (integrable_condDensity hi)
  rw [integral_condDensity hm, Set.compl_Iic] at this
  unfold condCdf
  linarith

/-- The conditional distribution function is between `0` and `1`. -/
theorem condCdf_mem_Icc {f : α × ℝ → ℝ} (hf0 : ∀ p, 0 ≤ f p) {x : α}
    (hi : Integrable fun y => f (x, y)) (hm : 0 < condMass f x) (y : ℝ) :
    condCdf f x y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => condDensity_nonneg hf0 x t, ?_⟩
  have h1 := integral_Ioi_condDensity hi hm y
  have h2 : 0 ≤ ∫ t in Set.Ioi y, condDensity f x t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => condDensity_nonneg hf0 x t
  linarith

/-- **First-order stochastic dominance** (Krishna, p. 287): `F (y | x') ≤ F (y | x)` for
`x ≤ x'`. -/
theorem condCdf_antitone [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p)
    {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    (y : ℝ) : condCdf f x' y ≤ condCdf f x y := by
  -- integrate the hazard rate comparison over `s ≤ y`
  have key : ∀ s ≤ y, condDensity f x' s * ∫ t in Set.Ioi y, condDensity f x t ≤
      condDensity f x s * ∫ t in Set.Ioi y, condDensity f x' t := by
    intro s hs
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((integrable_condDensity hi).const_mul _).integrableOn
      ((integrable_condDensity hi').const_mul _).integrableOn measurableSet_Ioi fun t ht => ?_
    exact condDensity_cross_le hf hf0 hx (hs.trans (le_of_lt ht))
  have h2 : (∫ s in Set.Iic y, condDensity f x' s) * ∫ t in Set.Ioi y, condDensity f x t ≤
      (∫ s in Set.Iic y, condDensity f x s) * ∫ t in Set.Ioi y, condDensity f x' t := by
    rw [← integral_mul_const, ← integral_mul_const]
    exact setIntegral_mono_on ((integrable_condDensity hi').mul_const _).integrableOn
      ((integrable_condDensity hi).mul_const _).integrableOn measurableSet_Iic key
  rw [integral_Ioi_condDensity hi hm, integral_Ioi_condDensity hi' hm'] at h2
  change condCdf f x' y * _ ≤ condCdf f x y * _ at h2
  linarith

/-- **Hazard rate dominance** (Krishna, p. 287): the hazard rate
`λ (y | x) = f (y | x) / (1 - F (y | x))` is nonincreasing in `x`, at every `y` with `F (y | x) < 1`
(then also `F (y | x') < 1`, by `condCdf_antitone`). -/
theorem condDensity_hazard_rate_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    {y : ℝ} (hy : condCdf f x y < 1) :
    condDensity f x' y / (1 - condCdf f x' y) ≤ condDensity f x y / (1 - condCdf f x y) := by
  have h1 := condCdf_antitone hf hf0 hx hi hi' hm hm' y
  rw [div_le_div_iff₀ (by linarith) (by linarith), ← integral_Ioi_condDensity hi hm,
    ← integral_Ioi_condDensity hi' hm']
  exact condDensity_mul_integral_Ioi_le hf hf0 hx hi hi' y

/-- **Reverse hazard rate dominance** (Krishna, p. 287, and equation (6.1), p. 88): the reverse
hazard rate `σ (y | x) = f (y | x) / F (y | x)` is nondecreasing in `x`, at every `y` with
`0 < F (y | x')` (then also `0 < F (y | x)`, by `condCdf_antitone`). -/
theorem condDensity_reverse_hazard_rate_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    {y : ℝ} (hy : 0 < condCdf f x' y) :
    condDensity f x y / condCdf f x y ≤ condDensity f x' y / condCdf f x' y := by
  have h1 := condCdf_antitone hf hf0 hx hi hi' hm hm' y
  rw [div_le_div_iff₀ (by linarith) hy]
  exact condDensity_mul_condCdf_le hf hf0 hx hi hi' y

/-- **The conditional laws are ordered**: for `x ≤ x'` the law of the (vector) `Y` given `X = x'`
dominates its law given `X = x` in the affiliation order. All comparisons of conditional
expectations follow from this. -/
theorem affLE_condDensity [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') :
    AffLE (volume.withDensity fun y => ENNReal.ofReal (condDensity f x y))
      (volume.withDensity fun y => ENNReal.ofReal (condDensity f x' y)) := by
  have m : ∀ x, Measurable (condDensity f x) := fun x =>
    (hfm.comp measurable_prodMk_left).div_const _
  refine AffLE.withDensity_ofReal hβ (m _) (m _) (condDensity_nonneg hf0 _)
    (condDensity_nonneg hf0 _) fun y y' => ?_
  have h0 := mul_nonneg (inv_nonneg.2 (condMass_nonneg hf0 x))
    (inv_nonneg.2 (condMass_nonneg hf0 x'))
  have := mul_le_mul_of_nonneg_left (hf.slice_le hx y y') h0
  simp only [condDensity, div_eq_mul_inv]
  linarith

end Krishna.Foundations
