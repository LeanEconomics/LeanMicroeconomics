/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import StrzaleckiLogitMixtures.GumbelSurplus

/-!
# Generalised extreme values

Strzalecki, *Stochastic Choice Theory*, Appendix A.3.1 (pp. 167-168): shocks with the joint
distribution function `G(ε) = exp(-H(e^{-ε}))`, where `H` is homogeneous of degree `α`.

* The social surplus is `(log H(e^v) + γ) / α`; the book prints `log H(e^v)`.
* The choice probabilities are the partial derivatives of `α⁻¹ log H(e^v)`. The proof is the one
  indicated in the book: they are the gradient of the social surplus (`surplus_hasDerivAt`, the
  finite-dimensional core of the Williams-Daly-Zachary lemma). No differentiability of `H` has to be
  assumed.

The theorems are about shocks that have this distribution function. That `G` is a distribution
function with a density for every admissible `H` is not proved; for logit and nested logit the
shocks are constructed in this project.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The utility vector `u` with `s` added to the utility of `x`. -/
noncomputable def shiftAt (u : X → ℝ) (x : X) (s : ℝ) : X → ℝ :=
  fun y => u y + if y = x then s else 0

theorem shiftAt_zero (u : X → ℝ) (x : X) : shiftAt u x 0 = u := by
  funext y
  simp [shiftAt]

theorem shiftAt_self (u : X → ℝ) (x : X) (s : ℝ) : shiftAt u x s x = u x + s := by
  simp [shiftAt]

theorem shiftAt_of_ne (u : X → ℝ) {x y : X} (h : y ≠ x) (s : ℝ) : shiftAt u x s y = u y := by
  simp [shiftAt, h]

theorem shiftAt_add (v e : X → ℝ) (x : X) (s : ℝ) :
    (fun y => shiftAt v x s y + e y) = shiftAt (fun y => v y + e y) x s := by
  funext y
  simp only [shiftAt]
  ring

/-- The maximum utility moves by at most `|s - t|`. -/
theorem max_shiftAt_le (A : Menu X) (u : X → ℝ) (x : X) (s t : ℝ) :
    A.1.sup' A.2 (shiftAt u x s) ≤ A.1.sup' A.2 (shiftAt u x t) + |s - t| := by
  refine Finset.sup'_le _ _ fun y hy => ?_
  have h1 := Finset.le_sup' (shiftAt u x t) hy
  have h2 : shiftAt u x s y ≤ shiftAt u x t y + |s - t| := by
    by_cases h : y = x
    · subst h
      rw [shiftAt_self, shiftAt_self]
      have := le_abs_self (s - t)
      linarith
    · rw [shiftAt_of_ne u h, shiftAt_of_ne u h]
      have := abs_nonneg (s - t)
      linarith
  linarith

/-- **The choice probability is the derivative of the social surplus** with respect to the utility
of the alternative (the step that Strzalecki, p. 168, takes from Lemma 10.4). -/
theorem surplus_hasDerivAt {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ)
    (A : Menu X) {x : X} (hx : x ∈ A.1) (hint : Integrable (fun ω => A.1.sup' A.2 (U ω)) P) :
    HasDerivAt (fun s => socialSurplus P (fun ω => shiftAt (U ω) x s) A) (ρ.P A.1 x) 0 := by
  classical
  have := h.isProb
  have hU := fun y => measurable_pi_iff.1 h.measurable y
  have hm := measurableSet_argmaxEvent h.measurable A.1 x
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun s ω => A.1.sup' A.2 (shiftAt (U ω) x s)) (bound := fun _ => 1)
    (F' := (argmaxEvent U A.1 x).indicator 1) univ_mem
    (Eventually.of_forall fun s => (measurable_menuMax (U := fun ω => shiftAt (U ω) x s)
      (fun y => (hU y).add_const _) A).aestronglyMeasurable)
    (by simpa only [shiftAt_zero] using hint)
    (measurable_one.indicator hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · have h1 := key.2
    rw [integral_indicator_one hm, ← h.prob_eq A.1 x hx] at h1
    exact h1
  · refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    have h1 := max_shiftAt_le A (U ω) x s t
    have h2 := max_shiftAt_le A (U ω) x t s
    rw [abs_sub_comm t s] at h2
    simp only [Real.dist_eq, Real.coe_nnabs, abs_one, one_mul]
    rw [abs_le]
    constructor <;> linarith
  · filter_upwards [h.isProper A.1 A.2] with ω hω
    obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hω
    have hlt : ∀ y ∈ A.1, y ≠ z → U ω y < U ω z := fun y hy hne =>
      lt_of_le_of_ne (hmax y hy) fun he => hne (huniq y ⟨hy, fun w hw => he ▸ hmax w hw⟩)
    have hcont : ∀ y, Continuous fun s => shiftAt (U ω) x s y := fun y => by
      unfold shiftAt
      split_ifs <;> fun_prop
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
        A.1.sup' A.2 (shiftAt (U ω) x s) = shiftAt (U ω) x s z := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ A.1, shiftAt (U ω) x s y ≤ shiftAt (U ω) x s z := by
        refine (eventually_all_finset A.1).2 fun y hy => ?_
        by_cases hyz : y = z
        · exact Eventually.of_forall fun s => by rw [hyz]
        · have h2 := ((hcont y).tendsto 0).eventually_lt ((hcont z).tendsto 0)
            (by simpa only [shiftAt_zero] using hlt y hy hyz)
          exact h2.mono fun s hs => hs.le
      exact h1.mono fun s hs => le_antisymm (Finset.sup'_le _ _ hs) (Finset.le_sup' _ hz)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    by_cases hzx : z = x
    · subst hzx
      rw [Set.indicator_of_mem (show ω ∈ argmaxEvent U A.1 z from hmax)]
      simp only [shiftAt_self]
      exact (hasDerivAt_id (0 : ℝ)).const_add (U ω z)
    · rw [Set.indicator_of_notMem fun hm : ω ∈ argmaxEvent U A.1 x =>
        hzx (huniq x ⟨hx, hm⟩).symm]
      simp only [shiftAt_of_ne _ hzx]
      exact hasDerivAt_const _ _

/-- If the maximum utility has the distribution function `exp(-K e^{-m/lam})`, where `K` depends on
the utility of `x`, then the probability of choosing `x` is the derivative of `lam log K`. -/
theorem choice_eq_deriv_log {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P (fun ω x => v x + ε ω x) ρ) (A : Menu X) {x : X} (hx : x ∈ A.1) {lam : ℝ}
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK : ∀ s, 0 < K s)
    (hcdf : ∀ s m : ℝ, P.real {ω | A.1.sup' A.2 (fun y => shiftAt v x s y + ε ω y) ≤ m} =
      Real.exp (-(K s * Real.exp (-(m / lam))))) :
    HasDerivAt (fun s => lam * Real.log (K s)) (ρ.P A.1 x) 0 := by
  have := h.isProb
  have hU : ∀ s y, Measurable fun ω => shiftAt v x s y + ε ω y := fun s y => by
    have h1 := (measurable_pi_iff.1 h.measurable y).add_const (shiftAt v x s y - v y)
    have h2 : (fun ω => shiftAt v x s y + ε ω y) =
        fun ω => v y + ε ω y + (shiftAt v x s y - v y) := funext fun ω => by ring
    exact h2 ▸ h1
  have h1 := fun s => expectation_of_cdf (measurable_menuMax (hU s) A) hlam (hK s) (hcdf s)
  have h2 := surplus_hasDerivAt h A hx (by simpa only [shiftAt_zero] using (h1 0).1)
  have h3 : (fun s => socialSurplus P (fun ω => shiftAt (fun y => v y + ε ω y) x s) A) =
      fun s => lam * (Real.log (K s) + Real.eulerMascheroniConstant) := by
    funext s
    rw [← (h1 s).2]
    simp only [socialSurplus, shiftAt_add]
  rw [h3] at h2
  refine (h2.sub_const (lam * Real.eulerMascheroniConstant)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  dsimp only
  ring

/-! ### Appendix A.3.1 -/

/-- The shocks have the **generalised extreme value distribution** generated by `H` (Strzalecki,
p. 167), for a finite set `X`: the joint distribution function is
`exp(-H(e^{-ε_1}, …, e^{-ε_n}))`. -/
def IsGEV (P : Measure Ω) (ε : Ω → X → ℝ) (H : (X → ℝ) → ℝ) : Prop :=
  ∀ e : X → ℝ, P.real {ω | ∀ x, ε ω x ≤ e x} = Real.exp (-H fun x => Real.exp (-e x))

/-- `H` is **homogeneous of degree `α`** on the positive orthant (Strzalecki, p. 167). -/
def IsHomogeneousOn (H : (X → ℝ) → ℝ) (α : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ t : X → ℝ, (∀ x, 0 < t x) → H (fun x => c * t x) = c ^ α * H t

/-- The highest utility under generalised extreme values has the distribution function
`exp(-H(e^v) e^{-αm})`. -/
theorem IsGEV.real_max_le [Fintype X] [Nonempty X] {P : Measure Ω} {ε : Ω → X → ℝ}
    {H : (X → ℝ) → ℝ} {α : ℝ} (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) (m : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) ≤ m} =
      Real.exp (-(H (fun x => Real.exp (v x)) * Real.exp (-(α * m)))) := by
  have h1 : {ω | Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) ≤ m} =
      {ω | ∀ x, ε ω x ≤ m - v x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_univ, true_imp_iff]
    refine forall_congr' fun x => ?_
    constructor <;> intro h <;> linarith
  have h2 : (fun x => Real.exp (-(m - v x))) = fun x => Real.exp (-m) * Real.exp (v x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, hG, h2, hH _ (Real.exp_pos _) _ fun x => Real.exp_pos _, ← Real.exp_mul, mul_comm]
  congr 4
  ring

/-- The value `H(e^v)` is positive: otherwise the highest utility would be `-∞`. -/
theorem IsGEV.pos [Finite X] [Nonempty X] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → X → ℝ} (hε : ∀ x, Measurable fun ω => ε ω x) {H : (X → ℝ) → ℝ} {α : ℝ}
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) :
    0 < H fun x => Real.exp (v x) := by
  have := Fintype.ofFinite X
  by_contra hn
  have hM := measurable_menuMax (U := fun ω x => v x + ε ω x) (fun x => (hε x).const_add (v x))
    ⟨Finset.univ, Finset.univ_nonempty⟩
  have h1 := tendsto_cdf_atBot (P.map fun ω =>
    Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x))
  have h2 : ∀ m : ℝ, 1 ≤ cdf (P.map fun ω =>
      Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x)) m := fun m => by
    rw [cdf_eq_real, map_measureReal_apply hM measurableSet_Iic]
    refine le_of_le_of_eq (Real.one_le_exp ?_) (hG.real_max_le hH v m).symm
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Real.exp_pos _).le)
  exact absurd (ge_of_tendsto h1 (Eventually.of_forall h2)) (by norm_num)

/-- **The consumer surplus under generalised extreme values** (Strzalecki, p. 168, corrected):
`V(X) = (log H(e^{v_1}, …, e^{v_n}) + γ) / α`. -/
theorem claim_A_3_1_surplus [Fintype X] [Nonempty X] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → X → ℝ} (hε : ∀ x, Measurable fun ω => ε ω x) {H : (X → ℝ) → ℝ} {α : ℝ} (hα : 0 < α)
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      (Real.log (H fun x => Real.exp (v x)) + Real.eulerMascheroniConstant) / α := by
  have h1 := (expectation_of_cdf (measurable_menuMax (U := fun ω x => v x + ε ω x)
    (fun x => (hε x).const_add (v x)) ⟨Finset.univ, Finset.univ_nonempty⟩) (inv_pos.2 hα)
    (hG.pos hε hH v) fun m => by
      rw [hG.real_max_le hH v m, div_inv_eq_mul, mul_comm α m]).2
  rw [div_eq_inv_mul]
  exact h1

/-- **The choice probabilities under generalised extreme values** (Strzalecki, p. 168):
`ρ(x, X) = α⁻¹ ∂/∂v_x log H(e^{v_1}, …, e^{v_n})`. -/
theorem claim_A_3_1_choice [Fintype X] [Nonempty X] {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : RURep P (fun ω x => v x + ε ω x) ρ) {H : (X → ℝ) → ℝ} {α : ℝ} (hα : 0 < α)
    (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (x : X) :
    HasDerivAt (fun s => α⁻¹ * Real.log (H fun y => Real.exp (shiftAt v x s y)))
      (ρ.P Finset.univ x) 0 := by
  have := h.isProb
  have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
    have h1 := (measurable_pi_iff.1 h.measurable x).sub_const (v x)
    simpa using h1
  exact choice_eq_deriv_log h ⟨Finset.univ, Finset.univ_nonempty⟩ (Finset.mem_univ x)
    (inv_pos.2 hα) (fun s => hG.pos hε hH (shiftAt v x s)) fun s m => by
      rw [hG.real_max_le hH (shiftAt v x s) m, div_inv_eq_mul, mul_comm α m]

/-- **The printed surplus `log H(e^v)` does not fit the choice formula** (Strzalecki, p. 168): its
partial derivatives are `α ρ(x, X)`, so for `α ≠ 1` they are not the choice probabilities. -/
theorem claim_A_3_1_printed_gradient [Fintype X] [Nonempty X] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : RURep P (fun ω x => v x + ε ω x) ρ) {H : (X → ℝ) → ℝ} {α : ℝ}
    (hα : 0 < α) (hG : IsGEV P ε H) (hH : IsHomogeneousOn H α) (x : X) :
    HasDerivAt (fun s => Real.log (H fun y => Real.exp (shiftAt v x s y)))
      (α * ρ.P Finset.univ x) 0 := by
  refine ((claim_A_3_1_choice h hα hG hH x).const_mul α).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

end Strzalecki.LogitMixtures
