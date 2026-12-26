import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KrishnaMultiunitPrivate.TwoUnitPayoff
import Mathlib.Data.Matrix.Mul
import KrishnaMultiunitPrivate.TwoBidderUniform
import Mathlib.Analysis.Calculus.MeanValue
import KrishnaFoundations.HazardRates
import KrishnaMultiunitPrivate.UnshadedBids
import KrishnaMultiunitPrivate.UniformPriceProblems
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import KrishnaMultiunitPrivate.MultiunitWelfare
import KrishnaMultiunitPrivate.ZeroPriceExample
import KrishnaMultiunitPrivate.EfficientStrategies
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.OrderStatisticsDensities
import KrishnaMultiunitPrivate.DiscriminatorySingleUnit
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Functions with bounded subgradients

Krishna, *Auction Theory*, §14.1 (pp. 204-206) and the chapter notes (p. 211): the analysis behind
the revenue equivalence principle for value vectors.

* `IsSubgradientOn X U q`: `q(x)` is a subgradient of `U` on the set `X` at every `x ∈ X`.
* `subgradient_convexOn`, `subgradient_lipschitz`: on a convex set `U` is convex, and it is
  Lipschitz continuous if the subgradients are bounded.
* `subgradient_path`: along every Lipschitz path in `X` that is differentiable almost everywhere,
  `U(α(1)) = U(α(0)) + ∫₀¹ p(t) · α'(t) dt` for **every** selection `p(t)` of subgradients at
  `α(t)`.
* `subgradient_ae_unique`: two functions whose subgradient selections agree almost everywhere on
  the value vectors differ by a constant.
* `claim_14_convex_line`: (14.4) for a continuous convex function on `[0, 1]`;
  `claim_14_convex_line_printed_false`: continuity does not follow from convexity.
* `claim_14_normal`: the hyperplane that supports the graph of `U` has the normal vector
  `(q, -1)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory

variable {κ : Type*} [Fintype κ]

/-- `q(x)` is a subgradient of `U` on `X` at every point `x` of `X`: the affine function through
`(x, U(x))` with the slope `q(x)` is nowhere on `X` above `U`. This is the inequality (14.3) of
Krishna, p. 205. -/
def IsSubgradientOn (X : Set (κ → ℝ)) (U : (κ → ℝ) → ℝ) (q : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ z ∈ X, U x + q x ⬝ᵥ (z - x) ≤ U z

/-- A function with subgradients everywhere on a convex set is convex: it is the maximum of its
supporting affine functions. -/
theorem subgradient_convexOn {X : Set (κ → ℝ)} (hX : Convex ℝ X) {U : (κ → ℝ) → ℝ}
    {q : (κ → ℝ) → κ → ℝ} (h : IsSubgradientOn X U q) : ConvexOn ℝ X U := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := hX hx hy ha hb hab
  set z := a • x + b • y with hzdef
  have h1 := mul_le_mul_of_nonneg_left (h z hz x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (h z hz y hy) hb
  have h3 : a * (q z ⬝ᵥ (x - z)) + b * (q z ⬝ᵥ (y - z)) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add]
    have h4 : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← hzdef, ← add_smul, hab, one_smul, sub_self]
    rw [h4, dotProduct_zero]
  have h5 : U z = a * U z + b * U z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith

/-- `|q · v| ≤ C n ‖v‖` if the `n` components of `q` are bounded by `C`. -/
theorem abs_dotProduct_le {q v : κ → ℝ} {C : ℝ} (hq : ∀ k, |q k| ≤ C) :
    |q ⬝ᵥ v| ≤ C * Fintype.card κ * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |q k * v k| ≤ ∑ _k : κ, C * ‖v‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hq k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (hq k))
    _ = C * Fintype.card κ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A function with bounded subgradients is Lipschitz continuous. -/
theorem subgradient_lipschitz {X : Set (κ → ℝ)} {U : (κ → ℝ) → ℝ} {q : (κ → ℝ) → κ → ℝ}
    (h : IsSubgradientOn X U q) {C : ℝ} (hC : 0 ≤ C) (hq : ∀ x ∈ X, ∀ k, |q x k| ≤ C) :
    LipschitzOnWith (Real.toNNReal (C * Fintype.card κ)) U X := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  have h1 := h x hx y hy
  have h2 := h y hy x hx
  have h3 := abs_le.1 (abs_dotProduct_le (v := y - x) (hq x hx))
  have h4 := abs_le.1 (abs_dotProduct_le (v := x - y) (hq y hy))
  rw [norm_sub_rev y x] at h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Path independence** (Krishna, notes to Chapter 14, p. 211), in a general form. Let `U` have
bounded subgradients on `X`, and let `α : [0, 1] → X` be a Lipschitz path with the derivative
`α'(t)` for almost all `t`. Let `p(t)` be *any* subgradient of `U` at `α(t)`, for `0 ≤ t ≤ 1`. Then
`p(t) · α'(t)` is integrable, and `U(α(1)) = U(α(0)) + ∫₀¹ p(t) · α'(t) dt`. Nothing is assumed
on the measurability of `p`. -/
theorem subgradient_path {X : Set (κ → ℝ)} {U : (κ → ℝ) → ℝ} {q : (κ → ℝ) → κ → ℝ}
    (h : IsSubgradientOn X U q) {C : ℝ} (hC : 0 ≤ C) (hq : ∀ x ∈ X, ∀ k, |q x k| ≤ C)
    {α α' : ℝ → κ → ℝ} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ X) {L : NNReal}
    (hL : LipschitzOnWith L α (Set.Icc 0 1))
    (hd : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt α (α' t) t) {p : ℝ → κ → ℝ}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ X, U (α t) + p t ⬝ᵥ (z - α t) ≤ U z) :
    IntervalIntegrable (fun t => p t ⬝ᵥ α' t) volume 0 1 ∧
      U (α 1) = U (α 0) + ∫ t in (0 : ℝ)..1, p t ⬝ᵥ α' t := by
  have hU := subgradient_lipschitz h hC hq
  have hV : AbsolutelyContinuousOnInterval (U ∘ α) 0 1 := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval
      (K := Real.toNNReal (C * Fintype.card κ) * L) ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hU.comp hL hα
  have hae : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → deriv (U ∘ α) t = p t ⬝ᵥ α' t := by
    have h1 : ∀ᵐ t : ℝ, t ≠ 1 := Measure.ae_ne volume 1
    filter_upwards [hV.ae_differentiableAt, hd, h1] with t h2 h3 h4 ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h4⟩
    have h5 := (h2 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)).hasDerivAt
    have h6 := h3 ht'
    have h7 : HasDerivAt (fun s => p t ⬝ᵥ (α s - α t)) (p t ⬝ᵥ α' t) t := by
      have h8 := hasDerivAt_pi.1 h6
      have h9 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((h8 k).sub_const (α t k)).const_mul (p t k)
      exact h9
    have h8 : IsLocalMin (fun s => (U ∘ α) s - p t ⬝ᵥ (α s - α t)) t := by
      change ∀ᶠ s in nhds t, (U ∘ α) t - p t ⬝ᵥ (α t - α t) ≤ (U ∘ α) s - p t ⬝ᵥ (α s - α t)
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      have := hp t ⟨ht'.1.le, ht'.2.le⟩ (α s) (hα s ⟨hs.1.le, hs.2.le⟩)
      simp only [Function.comp_apply, sub_self, dotProduct_zero, sub_zero]
      linarith
    have h9 := IsLocalMin.hasDerivAt_eq_zero h8 (h5.sub h7)
    linarith
  have h1 := hV.intervalIntegrable_deriv
  have h2 := hV.integral_deriv_eq_sub
  refine ⟨h1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae, h2]
  simp

/-- The path along the ray from `0` to `x`. -/
theorem subgradient_ray {X : Set (κ → ℝ)} {U : (κ → ℝ) → ℝ} {q : (κ → ℝ) → κ → ℝ}
    (h : IsSubgradientOn X U q) {C : ℝ} (hC : 0 ≤ C) (hq : ∀ x ∈ X, ∀ k, |q x k| ≤ C)
    {x : κ → ℝ} (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ X) :
    IntervalIntegrable (fun t : ℝ => q (t • x) ⬝ᵥ x) volume 0 1 ∧
      U x = U 0 + ∫ t in (0 : ℝ)..1, q (t • x) ⬝ᵥ x := by
  have hL : LipschitzWith ‖x‖₊ fun t : ℝ => t • x := LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, coe_nnnorm, dist_eq_norm]
  have h1 := subgradient_path h hC hq (α := fun t => t • x) (α' := fun _ => x) hx
    (hL.lipschitzOnWith (s := Set.Icc 0 1)) (Filter.Eventually.of_forall fun t _ => by
      simpa using (hasDerivAt_id t).smul_const x)
    (p := fun t => q (t • x)) fun t ht z hz => h _ (hx t ht) z hz
  simpa using h1

/-! ### Selections that agree almost everywhere -/

/-- Let two functions `U` and `V` have bounded subgradients `q` and `r` on a set `X`
that is star-shaped from `0`, and let every relatively open part of `X` have positive volume. If
`q = r` almost everywhere on `X`, then `U - V` is constant. -/
theorem subgradient_ae_unique {X : Set (κ → ℝ)}
    (hX0 : ∀ x ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ X)
    (hXpos : ∀ O : Set (κ → ℝ), IsOpen O → (O ∩ X).Nonempty → 0 < volume (O ∩ X))
    {U V : (κ → ℝ) → ℝ} {q r : (κ → ℝ) → κ → ℝ} (hU : IsSubgradientOn X U q)
    (hV : IsSubgradientOn X V r) {C : ℝ} (hC : 0 ≤ C) (hq : ∀ x ∈ X, ∀ k, |q x k| ≤ C)
    (hr : ∀ x ∈ X, ∀ k, |r x k| ≤ C) (hqr : ∀ᵐ x, x ∈ X → q x = r x) :
    ∀ x ∈ X, U x - V x = U 0 - V 0 := by
  -- for almost every `x`, the selections agree almost everywhere on the ray through `x`
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hqr
  have hray : ∀ᵐ x : κ → ℝ, ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → t • x ∉ N := by
    have hm : MeasurableSet {z : (κ → ℝ) × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 • z.1 ∈ N} :=
      (measurable_snd measurableSet_Ioc).inter
        ((measurable_snd.smul measurable_fst) hNm)
    have hnull : (volume.prod volume)
        {z : (κ → ℝ) × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 • z.1 ∈ N} = 0 := by
      rw [Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
      refine Filter.Eventually.of_forall fun t => ?_
      change volume ((fun x : κ → ℝ => (x, t)) ⁻¹' {z : (κ → ℝ) × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
        z.2 • z.1 ∈ N}) = 0
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
      · have h1 : (fun x : κ → ℝ => (x, t)) ⁻¹' {z : (κ → ℝ) × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
            z.2 • z.1 ∈ N} = (fun x : κ → ℝ => t • x) ⁻¹' N := by ext x; simp [ht.1, ht.2]
        rw [h1, Measure.addHaar_preimage_smul _ ht.1.ne', hN0, mul_zero]
      · have h1 : (fun x : κ → ℝ => (x, t)) ⁻¹' {z : (κ → ℝ) × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1 ∧
            z.2 • z.1 ∈ N} = ∅ := by
          ext x
          exact ⟨fun h => absurd h.1 ht, fun h => absurd h (Set.notMem_empty x)⟩
        rw [h1, measure_empty]
    have h2 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hnull)
    filter_upwards [h2] with x hx
    filter_upwards [hx] with t ht ht1 ht2 using ht ⟨ht1, ht2⟩
  have hae : ∀ᵐ x, x ∈ X → U x - V x = U 0 - V 0 := by
    filter_upwards [hray] with x hx hxX
    have h1 := (subgradient_ray hU hC hq (hX0 x hxX)).2
    have h2 := (subgradient_ray hV hC hr (hX0 x hxX)).2
    have h3 : ∫ t in (0 : ℝ)..1, q (t • x) ⬝ᵥ x = ∫ t in (0 : ℝ)..1, r (t • x) ⬝ᵥ x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hx] with t ht ht1
      rw [Set.uIoc_of_le zero_le_one] at ht1
      have h4 : q (t • x) = r (t • x) := by
        by_contra h5
        exact ht ht1 (hN fun h6 => h5 (h6 (hX0 x hxX t ⟨ht1.1.le, ht1.2⟩)))
      rw [h4]
    rw [h1, h2, h3]
    ring
  -- continuity
  intro x hx
  by_contra hne
  have hc : ContinuousOn (fun x => U x - V x) X :=
    (subgradient_lipschitz hU hC hq).continuousOn.sub
      (subgradient_lipschitz hV hC hr).continuousOn
  obtain ⟨O, hO, hO1⟩ := continuousOn_iff'.1 hc {U 0 - V 0}ᶜ isOpen_compl_singleton
  have h1 : (O ∩ X).Nonempty := ⟨x, by rw [← hO1]; exact ⟨hne, hx⟩⟩
  refine (hXpos O hO h1).ne' ?_
  rw [← hO1]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae] with y hy h2
  exact h2.1 (hy h2.2)

/-! ### Statements of the text on convex functions -/

/-- **Equation (14.4)** (Krishna, p. 205): a continuous convex function on `[0, 1]` is
differentiable almost everywhere, and `V(1) = V(0) + ∫₀¹ V'(t) dt`. -/
theorem claim_14_convex_line {V : ℝ → ℝ} (hV : ConvexOn ℝ (Set.Icc 0 1) V)
    (hc : ContinuousOn V (Set.Icc 0 1)) :
    (∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ V t) ∧
      IntervalIntegrable (deriv V) volume 0 1 ∧ V 1 = V 0 + ∫ t in (0 : ℝ)..1, deriv V t := by
  set g : ℝ → ℝ := fun t => derivWithin V (Set.Ioi t) t with hg
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt V (g t) (Set.Ioi t) t := fun t ht =>
    hV.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [hint])
  have hmono : MonotoneOn g (Set.Ioo 0 1) := by
    have h := hV.monotoneOn_rightDeriv
    rwa [hint] at h
  have hc2 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set m := g (1 / 2) with hm
  have hlin : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ => m * s) m (Set.Ioi t) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul m).hasDerivWithinAt
  have hi1 : IntervalIntegrable g volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have h1 : IntegrableOn (fun t => m - g t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun t => m * t - V t)
        ((continuousOn_const.mul continuousOn_id).sub
          (hc.mono (Set.Icc_subset_Icc_right (by norm_num))))
        (fun t ht => (hlin t).sub (hd t ⟨ht.1, ht.2.trans (by norm_num)⟩))
        fun t ht => sub_nonneg.2 (hmono ⟨ht.1, ht.2.trans (by norm_num)⟩ hc2 ht.2.le)
    have h2 : IntegrableOn (fun _ : ℝ => m) (Set.Ioc (0 : ℝ) (1 / 2)) :=
      integrableOn_const (by simp)
    exact (h2.sub h1).congr (Filter.Eventually.of_forall fun t => by simp)
  have hi2 : IntervalIntegrable g volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have h1 : IntegrableOn (fun t => g t - m) (Set.Ioc (1 / 2 : ℝ) 1) :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun t => V t - m * t)
        ((hc.mono (Set.Icc_subset_Icc_left (by norm_num))).sub
          (continuousOn_const.mul continuousOn_id))
        (fun t ht => (hd t ⟨lt_trans (by norm_num) ht.1, ht.2⟩).sub (hlin t))
        fun t ht => sub_nonneg.2 (hmono hc2 ⟨lt_trans (by norm_num) ht.1, ht.2⟩ ht.1.le)
    have h2 : IntegrableOn (fun _ : ℝ => m) (Set.Ioc (1 / 2 : ℝ) 1) :=
      integrableOn_const (by simp)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun t => by simp)
  have hi := hi1.trans hi2
  have hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, g t = V x - V 0 := fun x hx =>
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (hc.mono (Set.Icc_subset_Icc_right hx.2)) (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩)
      (hi.mono_set (by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hx.2))
  have hae : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt V (g t) t := by
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht1
    have h1 := ht (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht1.1.le, ht1.2.le⟩) 0 (by simp)
    refine (h1.add_const (V 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht1.1 ht1.2] with s hs
    rw [hF s ⟨hs.1.le, hs.2.le⟩]
    ring
  have hae' : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → g t = deriv V t := by
    filter_upwards [hae, Measure.ae_ne volume (1 : ℝ)] with t ht h1 ht1
    rw [Set.uIoc_of_le zero_le_one] at ht1
    exact (ht ⟨ht1.1, lt_of_le_of_ne ht1.2 h1⟩).deriv.symm
  refine ⟨hae.mono fun t ht ht1 => (ht ht1).differentiableAt,
    hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae'), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae', hF 1 ⟨zero_le_one, le_rfl⟩]
  ring

/-- **p. 205** (Krishna): "a convex function of one variable is absolutely continuous". As printed
this is false on the closed interval `[0, 1]`, and so is (14.4): a convex function can jump at an
end point. The text applies it to a function that is also continuous. -/
theorem claim_14_convex_line_printed_false : ∃ V : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 1) V ∧
    ¬ AbsolutelyContinuousOnInterval V 0 1 ∧ V 1 ≠ V 0 + ∫ t in (0 : ℝ)..1, deriv V t := by
  set V : ℝ → ℝ := fun t => if t < 1 then 0 else 1 with hV
  have h0 : V 0 = 0 := ite_eq_left zero_lt_one
  have h1 : V 1 = 1 := ite_eq_right (lt_irrefl 1)
  have hne : V 1 ≠ V 0 + ∫ t in (0 : ℝ)..1, deriv V t := by
    have h2 : ∫ t in (0 : ℝ)..1, deriv V t = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht ht1
      rw [Set.uIoc_of_le zero_le_one] at ht1
      have h3 : V =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_ne ht1.2 ht)] with s hs
        exact ite_eq_left hs
      rw [h3.deriv_eq, deriv_const]
    rw [h0, h1, h2]
    norm_num
  refine ⟨V, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩, fun h => hne ?_, hne⟩
  · have hnn : ∀ t, 0 ≤ V t := fun t => by simp only [hV]; split_ifs <;> norm_num
    simp only [smul_eq_mul]
    by_cases h : a * x + b * y < 1
    · have h2 : V (a * x + b * y) = 0 := ite_eq_left h
      rw [h2]
      exact add_nonneg (mul_nonneg ha (hnn x)) (mul_nonneg hb (hnn y))
    · have h2 : V (a * x + b * y) = 1 := ite_eq_right h
      have h3 : a * V x = a := by
        rcases ha.eq_or_lt with ha0 | ha0
        · rw [← ha0, zero_mul]
        · have : ¬ x < 1 := fun hx1 => h (by nlinarith [hy.2])
          rw [show V x = 1 from ite_eq_right this, mul_one]
      have h4 : b * V y = b := by
        rcases hb.eq_or_lt with hb0 | hb0
        · rw [← hb0, zero_mul]
        · have : ¬ y < 1 := fun hy1 => h (by nlinarith [hx.2])
          rw [show V y = 1 from ite_eq_right this, mul_one]
      rw [h2, h3, h4, hab]
  · rw [h.integral_deriv_eq_sub]
    ring

/-- **p. 205** (Krishna): "the vector `q(x)` is perpendicular to the hyperplane that supports the
function `U` at `x`". More precisely: the hyperplane `{(z, u) : u = U(x) + q(x) · (z - x)}` contains
the point `(x, U(x))` of the graph, no point of the graph is below it, and the vector orthogonal to
it is `(q(x), -1)`. The vector `q(x)` itself is orthogonal to the level sets of the supporting
affine function. -/
theorem claim_14_normal {X : Set (κ → ℝ)} {U : (κ → ℝ) → ℝ} {q : (κ → ℝ) → κ → ℝ}
    (h : IsSubgradientOn X U q) {x : κ → ℝ} (hx : x ∈ X) :
    let H : Set ((κ → ℝ) × ℝ) := {z | z.2 = U x + q x ⬝ᵥ (z.1 - x)}
    (x, U x) ∈ H ∧ (∀ z ∈ X, ∀ u, (z, u) ∈ H → u ≤ U z) ∧
      (∀ z ∈ H, ∀ z' ∈ H, q x ⬝ᵥ (z.1 - z'.1) + (-1) * (z.2 - z'.2) = 0) ∧
        ∀ z ∈ H, ∀ z' ∈ H, z.2 = z'.2 → q x ⬝ᵥ (z.1 - z'.1) = 0 := by
  intro H
  have key : ∀ z ∈ H, ∀ z' ∈ H, q x ⬝ᵥ (z.1 - z'.1) + (-1) * (z.2 - z'.2) = 0 :=
    fun z hz z' hz' => by
      rw [show z.2 = _ from hz, show z'.2 = _ from hz', dotProduct_sub, dotProduct_sub,
        dotProduct_sub]
      ring
  refine ⟨by simp [H], fun z hz u hu => ?_, key, fun z hz z' hz' he => ?_⟩
  · rw [show u = _ from hu]
    exact h x hx z hz
  · have := key z hz z' hz'
    rw [he, sub_self, mul_zero, add_zero] at this
    exact this

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auction forms for several units

Krishna, *Auction Theory*, §14.1 (p. 204).

* `AuctionForm ι K B`: any auction for `K` identical units. The bidders choose actions `b_j ∈ B_j`;
  these determine a probability distribution over the allocations, given by the numbers of units
  that the bidders get, and an (expected) payment of every bidder.
* `AuctionForm.game`: the auction as a game of incomplete information in which the signal of a
  bidder determines the vector of his marginal values.
* `AuctionForm.winProb b i k`: the probability that bidder `i` wins at least `k + 1` units;
  `footnote_14_1`: differences of these are the probabilities of winning exactly `k` units.
* `AuctionForm.allocProb`, `AuctionForm.expPay`: the book's `q_k^i(z^i)` and `m^i(z^i)`,
  expectations over the signals of the others, who follow their strategies.
* `AuctionForm.interim_eq`: the expected payoff is `q^i(z^i) · x^i - m^i(z^i)` (p. 204).
* `ofFormat A`: the sealed-bid auctions of Chapter 12 are auction forms with the same games
  (`ofFormat_game`).
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- **p. 204** (Krishna): an auction form for allocating `K` identical units among the bidders `ι`.
If the bidders take the actions `b`, the allocation is `n`, with `n j` units for bidder `j`, with
the probability `lottery b n`, and bidder `i`'s expected payment is `pay b i`. -/
structure AuctionForm (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) (B : ι → Type*) where
  lottery : (∀ j, B j) → (ι → Fin (K + 1)) → ℝ
  pay : (∀ j, B j) → ι → ℝ
  nonneg : ∀ b n, 0 ≤ lottery b n
  sum_one : ∀ b, ∑ n, lottery b n = 1
  feasible : ∀ b n, lottery b n ≠ 0 → ∑ j, (n j : ℕ) ≤ K

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {B : ι → Type*}

namespace AuctionForm

variable (A : AuctionForm ι K B)

/-- The probability that bidder `i` wins unit `k` at the actions `b`, that is, at least `k + 1`
units. (Units are numbered from `0`.) -/
noncomputable def winProb (b : ∀ j, B j) (i : ι) (k : Fin K) : ℝ :=
  ∑ n, if (k : ℕ) < n i then A.lottery b n else 0

theorem winProb_mem (b : ∀ j, B j) (i : ι) (k : Fin K) :
    0 ≤ A.winProb b i k ∧ A.winProb b i k ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun n _ => by split_ifs; exacts [A.nonneg b n, le_rfl]
  · rw [← A.sum_one b]
    exact Finset.sum_le_sum fun n _ => by split_ifs; exacts [le_rfl, A.nonneg b n]

/-- The expected payoff of bidder `i` with the marginal values `x` at the actions `b`. -/
noncomputable def payoff (b : ∀ j, B j) (i : ι) (x : Fin K → ℝ) : ℝ :=
  ∑ n, A.lottery b n * totalValue x (n i) - A.pay b i

/-- The payoff in terms of the probabilities of winning the units. -/
theorem payoff_eq (b : ∀ j, B j) (i : ι) (x : Fin K → ℝ) :
    A.payoff b i x = A.winProb b i ⬝ᵥ x - A.pay b i := by
  simp only [payoff, winProb, totalValue, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The auction as a game of incomplete information. Bidder `i`'s signal `t` determines the vector
`val i t` of his marginal values. If the signals are the value vectors themselves, `val i` is the
inclusion. -/
noncomputable def game (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    IncompleteGame B X where
  signals := S
  payoff i b x := A.payoff b i (val i (x i)).1

/-- **Footnote 1, p. 204** (Krishna): the probability of winning exactly `k` units is the
difference of the probabilities of winning the `k`-th and the `(k + 1)`-th unit, and the probability
of winning all `K` units is that of winning the `K`-th one. -/
theorem footnote_14_1 (b : ∀ j, B j) (i : ι) :
    (∀ k l : Fin K, (l : ℕ) = k + 1 → A.winProb b i k - A.winProb b i l =
        ∑ n, if (n i : ℕ) = k + 1 then A.lottery b n else 0) ∧
      ∀ k : Fin K, (k : ℕ) + 1 = K →
        A.winProb b i k = ∑ n, if (n i : ℕ) = K then A.lottery b n else 0 := by
  constructor
  · intro k l hl
    rw [winProb, winProb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases lt_trichotomy ((n i : ℕ)) (k + 1) with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), sub_zero]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), sub_self]
  · intro k hk
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := (n i).2
    by_cases h' : (n i : ℕ) = K
    · rw [ite_eq_left (by omega), ite_eq_left h']
    · rw [ite_eq_right (by omega), ite_eq_right h']

/-! ### Expectations over the signals of the others -/

variable (μ : ∀ i, Measure (X i)) (β : ∀ i, X i → B i)

/-- **p. 204** (Krishna): the probability that bidder `i` wins unit `k` if he takes the action `a`
and the others follow their strategies `β_j`. The book's `q_k^i(z^i)` is the value at the action
`β_i(z^i)`. -/
noncomputable def allocProb (i : ι) (a : B i) (k : Fin K) : ℝ :=
  ∫ x, A.winProb (Function.update (playAt β x) i a) i k ∂(Measure.pi μ)

/-- **p. 204** (Krishna): the expected payment of bidder `i` if he takes the action `a` and the
others follow their strategies. The book's `m^i(z^i)` is the value at the action `β_i(z^i)`. -/
noncomputable def expPay (i : ι) (a : B i) : ℝ :=
  ∫ x, A.pay (Function.update (playAt β x) i a) i ∂(Measure.pi μ)

/-- The expectations of the text exist, for the actions that are used in equilibrium. -/
structure IsRegular : Prop where
  lottery_meas : ∀ i z n, Measurable fun x => A.lottery (Function.update (playAt β x) i (β i z)) n
  pay_meas : ∀ i z, Measurable fun x => A.pay (Function.update (playAt β x) i (β i z)) i
  pay_int : ∀ i z,
    Integrable (fun x => A.pay (Function.update (playAt β x) i (β i z)) i) (Measure.pi μ)

variable {A μ β} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem IsRegular.winProb_meas (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    Measurable fun x => A.winProb (Function.update (playAt β x) i (β i z)) i k :=
  Finset.measurable_sum _ fun n _ => by
    split_ifs
    exacts [h.lottery_meas i z n, measurable_const]

theorem IsRegular.winProb_int (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    Integrable (fun x => A.winProb (Function.update (playAt β x) i (β i z)) i k)
      (Measure.pi μ) :=
  Integrable.of_bound (h.winProb_meas i z k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      have := A.winProb_mem (Function.update (playAt β x) i (β i z)) i k
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, this.2⟩)

theorem allocProb_mem (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    0 ≤ A.allocProb μ β i (β i z) k ∧ A.allocProb μ β i (β i z) k ≤ 1 := by
  constructor
  · exact integral_nonneg fun x => (A.winProb_mem _ i k).1
  · have := integral_mono (h.winProb_int i z k) (integrable_const 1)
      fun x => (A.winProb_mem (Function.update (playAt β x) i (β i z)) i k).2
    rw [integral_const, probReal_univ, one_smul] at this
    exact this

theorem abs_allocProb_le (h : A.IsRegular μ β) (i : ι) (z : X i) (k : Fin K) :
    |A.allocProb μ β i (β i z) k| ≤ 1 :=
  abs_le.2 ⟨by linarith [(allocProb_mem h i z k).1], (allocProb_mem h i z k).2⟩

/-- **p. 204** (Krishna): if the signals are independent, the expected payoff of a bidder with the
value vector `x = val_i(t)` who acts as if his signal were `z` is `q^i(z) · x - m^i(z)`. -/
theorem interim_eq [∀ i, MeasurableSingletonClass (X i)] {val : ∀ i, X i → BidVec K}
    (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β) (i : ι) (t z : X i) :
    (A.game (SignalStructure.indep μ) val).interim β i t (β i z) =
      A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z) := by
  have hm : Measurable fun x : ∀ j, X j => A.payoff (Function.update (playAt β x) i (β i z)) i
      (val i (x i)).1 := by
    simp only [payoff_eq, dotProduct]
    refine (Finset.measurable_fun_sum _ fun k _ => (h.winProb_meas i z k).mul ?_).sub
      (h.pay_meas i z)
    exact (measurable_pi_apply k).comp
      (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
  have h1 := IncompleteGame.interim_indep μ
    (fun i b x => A.payoff b i (val i (x i)).1) β i t (β i z) hm
  refine h1.trans ?_
  simp only [Function.update_self, payoff_eq]
  have h2 : ∀ k ∈ Finset.univ, Integrable (fun x => A.winProb
      (Function.update (playAt β x) i (β i z)) i k * (val i t).1 k) (Measure.pi μ) :=
    fun k _ => (h.winProb_int i z k).mul_const _
  simp only [dotProduct]
  rw [integral_sub (integrable_finsetSum _ h2) (h.pay_int i z), integral_finsetSum _ h2]
  simp only [integral_mul_const]
  rfl

end AuctionForm

/-! ### The sealed-bid auctions of Chapter 12 -/

variable [Nontrivial ι]

/-- A standard auction of Chapter 12, with its tie rule, as an auction form. -/
noncomputable def ofFormat (A : MultiunitFormat ι K) : AuctionForm ι K fun _ => BidVec K where
  lottery b n := tieAverage (fun j => (b j).1) fun S => if ∀ j, units S j = n j then 1 else 0
  pay b i := A.payment (fun j => (b j).1) i
  nonneg b n := mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num)
  sum_one b := by
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S _ => ?_
    have h : ∀ n : ι → Fin (K + 1), (∀ j, units S j = n j) ↔
        n = fun j => ⟨units S j, Nat.lt_succ_of_le (units_le S j)⟩ := fun n =>
      ⟨fun h => funext fun j => Fin.ext (h j).symm, fun h j => by rw [h]⟩
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  feasible b n h := by
    by_contra h1
    refine h (tieAverage_eq fun S hS => ite_eq_right fun h2 => h1 ?_)
    rw [← Finset.sum_congr rfl fun j _ => h2 j, sum_units, hS.card]

/-- Expectations of functions of the allocation in a standard auction. -/
theorem ofFormat_sum (A : MultiunitFormat ι K) (b : ι → BidVec K) (g : (ι → ℕ) → ℝ) :
    ∑ n, (ofFormat A).lottery b n * g (fun j => n j) =
      tieAverage (fun j => (b j).1) fun S => g (units S) := by
  change ∑ n : ι → Fin (K + 1), tieAverage _ (fun S => if ∀ j, units S j = n j then 1 else 0) *
    g (fun j => n j) = _
  simp only [← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => ?_
  have h : ∀ n : ι → Fin (K + 1), (∀ j, units S j = n j) ↔
      n = fun j => ⟨units S j, Nat.lt_succ_of_le (units_le S j)⟩ := fun n =>
    ⟨fun h => funext fun j => Fin.ext (h j).symm, fun h j => by rw [h]⟩
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem ofFormat_winProb (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (k : Fin K) :
    (ofFormat A).winProb b i k =
      tieAverage (fun j => (b j).1) fun S => if (k : ℕ) < units S i then 1 else 0 := by
  rw [← ofFormat_sum A b fun n => if (k : ℕ) < n i then 1 else 0]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp

theorem ofFormat_payoff (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (x : Fin K → ℝ) :
    (ofFormat A).payoff b i x = A.payoff (fun j => (b j).1) i (totalValue x) := by
  rw [MultiunitFormat.payoff_eq_sub, AuctionForm.payoff,
    ofFormat_sum A b fun n => totalValue x (n i)]
  rfl

/-- The auction form `ofFormat A` gives the game of Chapters 12 and 13. -/
theorem ofFormat_game (A : MultiunitFormat ι K) {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    (ofFormat A).game S val = A.privateGame S val := by
  have h : ((ofFormat A).game S val).payoff = (A.privateGame S val).payoff :=
    funext fun i => funext fun b => funext fun x => ofFormat_payoff A b i _
  change IncompleteGame.mk S ((ofFormat A).game S val).payoff = _
  rw [h]
  rfl

/-- Without a tie at unit `k`, it is won if the bid exceeds the bid to be defeated. -/
theorem ofFormat_winProb_eq (A : MultiunitFormat ι K) (b : ι → BidVec K) (i : ι) (k : Fin K)
    (h : competing (fun j => (b j).1) i (Fin.rev k) ≠ (b i).1 k) :
    (ofFormat A).winProb b i k =
      if competing (fun j => (b j).1) i (Fin.rev k) < (b i).1 k then 1 else 0 := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  rw [ofFormat_winProb]
  refine tieAverage_eq fun S hS => ?_
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_left h1, ite_eq_left]
    by_contra h2
    exact absurd (hS.le_competing hb (not_lt.1 h2)) (not_le.2 h1)
  · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right]
    exact fun h2 => absurd (hS.competing_le hb h2) (not_le.2 h1)

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The expectations of the text exist in a standard auction with bounded bids if the payments are
bounded for bounded bids. -/
theorem ofFormat_isRegular {A : MultiunitFormat ι K} (hA : A.IsMeasurable) {C M : ℝ}
    (hM : ∀ b : ι → BidVec K, (∀ j k, (b j).1 k ≤ C) → ∀ i, ∀ n ≤ K,
      |A.pay (fun j => (b j).1) i n| ≤ M)
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {β : ∀ i, X i → BidVec K}
    (hβ : ∀ i, Measurable (β i)) (hC : ∀ i t k, (β i t).1 k ≤ C) :
    (ofFormat A).IsRegular μ β := by
  have hg : ∀ i z, Measurable fun x : ∀ j, X j => fun j =>
      (Function.update (playAt β x) i (β i z) j).1 := fun i z => measurable_bidsWith hβ i (β i z)
  have hm : ∀ i z, Measurable fun x : ∀ j, X j =>
      A.payment (fun j => (Function.update (playAt β x) i (β i z) j).1) i := fun i z =>
    measurable_tieAverage (hg i z) fun S => (hA i _).comp (hg i z)
  refine ⟨fun i z n => measurable_tieAverage (hg i z) fun _ => measurable_const, hm, fun i z => ?_⟩
  refine Integrable.of_bound (hm i z).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => ?_)
  refine abs_tieAverage_le fun S _ => hM _ (fun j k => ?_) i _ (units_le S i)
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hC j z k
  · rw [Function.update_of_ne hj]
    exact hC j (x j) k

/-- In the three auctions of Chapter 12 the payments are bounded if the bids are. -/
theorem pay_bounds {b : ι → BidVec K} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ j k, (b j).1 k ≤ C) (i : ι)
    {n : ℕ} (hn : n ≤ K) : |(discriminatory ι K).pay (fun j => (b j).1) i n| ≤ K * C ∧
      |(uniformPrice ι K).pay (fun j => (b j).1) i n| ≤ K * C ∧
        |(vickrey ι K).pay (fun j => (b j).1) i n| ≤ K * C := by
  have key : ∀ y : Fin K → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ C) → |totalValue y n| ≤ K * C := fun y hy => by
    rw [abs_of_nonneg (totalValue_nonneg (fun k => (hy k).1) n)]
    calc totalValue y n ≤ ∑ _k : Fin K, C := Finset.sum_le_sum fun k _ => by
          split_ifs; exacts [(hy k).2, hC]
      _ = K * C := by simp
  have h0 : ∀ j k, 0 ≤ (b j).1 k := fun j => (b j).2.2
  refine ⟨key _ fun k => ⟨h0 i k, hb i k⟩, ?_, key _ fun k => ⟨competing_nonneg h0 i _, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      obtain rfl : n = 0 := by omega
      simp [uniformPrice]
    · obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
      obtain ⟨-, -, c, -, hc⟩ := hS.clearingPrice_spec hK
      have h1 : 0 ≤ clearingPrice fun j => (b j).1 := hc ▸ h0 _ _
      have h2 : clearingPrice (fun j => (b j).1) ≤ C := hc ▸ hb _ _
      change |(n : ℝ) * clearingPrice fun j => (b j).1| ≤ _
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h1)]
      exact mul_le_mul (by exact_mod_cast hn) h2 h1 (Nat.cast_nonneg K)
  · obtain ⟨c, hc⟩ := exists_orderStat_eq (k := ((Fin.rev k : Fin K) : ℕ) + 1) (by omega)
      ((Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (b c.1).1 c.2
    exact hc.trans_le (hb _ _)

/-- The expectations of the text exist in the three auctions of Chapter 12 if the bids are
bounded. -/
theorem isRegular_of_bounded (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ∀ i, X i → BidVec K} (hβ : ∀ i, Measurable (β i)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i t k, (β i t).1 k ≤ C) : (ofFormat (discriminatory ι K)).IsRegular μ β ∧
      (ofFormat (uniformPrice ι K)).IsRegular μ β ∧ (ofFormat (vickrey ι K)).IsRegular μ β :=
  ⟨ofFormat_isRegular discriminatory_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).1) μ hβ hC,
    ofFormat_isRegular uniformPrice_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).2.1) μ hβ hC,
    ofFormat_isRegular vickrey_isMeasurable
      (fun _ hb i _ hn => (pay_bounds hC0 hb i hn).2.2) μ hβ hC⟩

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence with value vectors

Krishna, *Auction Theory*, §14.1 (pp. 204-206) and the chapter notes (p. 211).

* `maxPayoff`: the function `U^i` of (14.2); `allocVec`: the function `q^i` on the value vectors.
* `equation_14_1`, `equation_14_2`, `equation_14_3`, `claim_14_payoff_convex`, `equation_14_4`,
  `equation_14_5`: the steps of the argument, for the equilibria of an arbitrary auction form.
* `proposition_14_1`: two auctions with the same allocation rule have the same payoff and payment
  functions up to additive constants. `proposition_14_1_zero`: the constants vanish if the type with
  the value vector `0` pays nothing.
* `payoff_equivalence`: a more general form. The signals need not be the value vectors, the
  equilibrium conditions are needed for the types in a set `T` only, and only the expected *values*
  `q^i(x) · x` of the allocations have to agree.
* `proposition_14_1_ae`: it is enough that the allocation probabilities agree for almost all types.
* `claim_14_path_independent`, `claim_14_selection`: the chapter notes.
* `expRevenue_eq`, `claim_14_revenue`: expected revenue is the sum of the expected payments.

No differentiability is assumed: `U^i` has bounded subgradients, so it is Lipschitz continuous.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {B B' : ι → Type*} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- **Equation (14.2)** (Krishna, p. 204): `U^i(v) = max_z q^i(z) · v - m^i(z)`, the highest payoff
that bidder `i` can get with the values `v` by acting like one of the types `z`. -/
noncomputable def maxPayoff (A : AuctionForm ι K B) (μ : ∀ i, Measure (X i))
    (β : ∀ i, X i → B i) (i : ι) (v : Fin K → ℝ) : ℝ :=
  sSup (Set.range fun z : X i => A.allocProb μ β i (β i z) ⬝ᵥ v - A.expPay μ β i (β i z))

/-! ### General signals -/

variable [∀ i, MeasurableSingletonClass (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} {A : AuctionForm ι K B}
  {β : ∀ i, X i → B i} {T : ∀ i, Set (X i)}

/-- (14.1) and (14.2) for general signals: in equilibrium the payoff of a type in `T` is
`U^i(val_i(t))`, the maximum in (14.2). -/
theorem maxPayoff_eq (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β)
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β) {i : ι} {t : X i} (ht : t ∈ T i) :
    IsGreatest (Set.range fun z : X i =>
        A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z))
      (A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t)) ∧
    maxPayoff A μ β i (val i t).1 =
      A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t) := by
  have h1 : IsGreatest (Set.range fun z : X i =>
        A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z))
      (A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t)) := by
    refine ⟨⟨t, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h2 := heq i t ht (β i z)
    rwa [AuctionForm.interim_eq hval h, AuctionForm.interim_eq hval h] at h2
  exact ⟨h1, h1.csSup_eq⟩

/-- The value vectors of the types in `T`. -/
def valueVectors (val : ∀ i, X i → BidVec K) (T : ∀ i, Set (X i)) (i : ι) : Set (Fin K → ℝ) :=
  {v | ∃ t ∈ T i, (val i t).1 = v}

open Classical in
/-- A type in `T` with the value vector `v`. -/
noncomputable def typeOf (val : ∀ i, X i → BidVec K) (T : ∀ i, Set (X i)) (i : ι) (t₀ : X i)
    (v : Fin K → ℝ) : X i :=
  if h : v ∈ valueVectors val T i then h.choose else t₀

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (X i)] in
omit [∀ i, MeasurableSingletonClass (X i)] in
theorem typeOf_spec {i : ι} {t₀ : X i} {v : Fin K → ℝ} (h : v ∈ valueVectors val T i) :
    typeOf val T i t₀ v ∈ T i ∧ (val i (typeOf val T i t₀ v)).1 = v := by
  unfold typeOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- (14.3) for general signals: the allocation probabilities are subgradients of `U^i`. -/
theorem maxPayoff_subgradient (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β)
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β) (i : ι) (t₀ : X i) :
    IsSubgradientOn (valueVectors val T i) (maxPayoff A μ β i)
      fun v => A.allocProb μ β i (β i (typeOf val T i t₀ v)) := by
  intro x hx z hz
  obtain ⟨hx1, hx2⟩ := typeOf_spec (t₀ := t₀) hx
  obtain ⟨hz1, hz2⟩ := typeOf_spec (t₀ := t₀) hz
  have h1 := maxPayoff_eq hval h heq hx1
  have h2 := maxPayoff_eq hval h heq hz1
  have h3 := h2.1.2 ⟨typeOf val T i t₀ x, rfl⟩
  rw [hx2] at h1
  rw [hz2] at h2 h3
  rw [h1.2, h2.2, dotProduct_sub]
  dsimp only at h3 ⊢
  linarith

/-- **Revenue equivalence**, general form. Two auctions `A` and `A'` and equilibria of them are
given, for the same independent signals. The equilibrium conditions may be restricted to the types
in sets `T i` whose value vectors include with `x` also `s x`, for `0 ≤ s ≤ 1`. If for every type
the expected value `q(t) · x` of the units that he wins is the same in both auctions, then the
payoffs differ by the same constant for all types, and so do the payments. The constants are
determined by a type `t₀` with the value vector `0`. -/
theorem payoff_equivalence {A' : AuctionForm ι K B'} {β' : ∀ i, X i → B' i}
    (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β) (h' : A'.IsRegular μ β')
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β)
    (heq' : (A'.game (SignalStructure.indep μ) val).IsBNEOn T β') {i : ι}
    (hray : ∀ t ∈ T i, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ T i, (val i t').1 = s • (val i t).1)
    (hq : ∀ t ∈ T i, A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 =
      A'.allocProb μ β' i (β' i t) ⬝ᵥ (val i t).1) {t₀ : X i} (ht₀ : t₀ ∈ T i)
    (hv₀ : (val i t₀).1 = 0) {t : X i} (ht : t ∈ T i) :
    (A'.game (SignalStructure.indep μ) val).interim β' i t (β' i t) =
        (A.game (SignalStructure.indep μ) val).interim β i t (β i t) +
          (A.expPay μ β i (β i t₀) - A'.expPay μ β' i (β' i t₀)) ∧
      A'.expPay μ β' i (β' i t) = A.expPay μ β i (β i t) -
        (A.expPay μ β i (β i t₀) - A'.expPay μ β' i (β' i t₀)) := by
  have hmem : ∀ t ∈ T i, (val i t).1 ∈ valueVectors val T i := fun t ht => ⟨t, ht, rfl⟩
  have hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • (val i t).1 ∈ valueVectors val T i := fun s hs =>
    hray t ht s hs
  have h1 := (subgradient_ray (maxPayoff_subgradient hval h heq i t₀) zero_le_one
    (fun v _ k => AuctionForm.abs_allocProb_le h i _ k) hs).2
  have h2 := (subgradient_ray (maxPayoff_subgradient hval h' heq' i t₀) zero_le_one
    (fun v _ k => AuctionForm.abs_allocProb_le h' i _ k) hs).2
  have h3 : ∫ s in (0 : ℝ)..1, A.allocProb μ β i (β i (typeOf val T i t₀ (s • (val i t).1))) ⬝ᵥ
      (val i t).1 = ∫ s in (0 : ℝ)..1, A'.allocProb μ β' i (β' i (typeOf val T i t₀
        (s • (val i t).1))) ⬝ᵥ (val i t).1 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs1 => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs1
    obtain ⟨h4, h5⟩ := typeOf_spec (t₀ := t₀) (hs s ⟨hs1.1.le, hs1.2⟩)
    have h6 := hq _ h4
    rw [h5, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h6
    exact mul_left_cancel₀ hs1.1.ne' h6
  have e1 := (maxPayoff_eq hval h heq ht).2
  have e2 := (maxPayoff_eq hval h' heq' ht).2
  have e3 := (maxPayoff_eq hval h heq ht₀).2
  have e4 := (maxPayoff_eq hval h' heq' ht₀).2
  rw [hv₀, dotProduct_zero, zero_sub] at e3 e4
  rw [AuctionForm.interim_eq hval h, AuctionForm.interim_eq hval h', ← e1, ← e2, h1, h2, h3, e3, e4]
  have h7 := hq t ht
  rw [h1, h3, e3] at e1
  rw [h2, e4] at e2
  constructor <;> linarith

/-! ### Value vectors as signals -/

variable {ω : ℝ} {ν : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (ν i)]
  {γ : ∀ i, valueSet ω K → B i}

/-- The set of value vectors contains with `x` also `s x`, for `0 ≤ s ≤ 1`. -/
theorem smul_mem_valueSet {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : s • x ∈ valueSet ω K := by
  refine ⟨fun k l hkl => mul_le_mul_of_nonneg_left (hx.1 hkl) hs.1, fun k => ?_⟩
  have h1 := hx.2 k
  refine ⟨mul_nonneg hs.1 h1.1, ?_⟩
  calc s * x k ≤ 1 * x k := mul_le_mul_of_nonneg_right hs.2 h1.1
    _ ≤ ω := by rw [one_mul]; exact h1.2

theorem convex_valueSet : Convex ℝ (valueSet ω K) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k l hkl => add_le_add (mul_le_mul_of_nonneg_left (hx.1 hkl) ha)
    (mul_le_mul_of_nonneg_left (hy.1 hkl) hb), fun k => ?_⟩
  have h1 := hx.2 k
  have h2 := hy.2 k
  change 0 ≤ a * x k + b * y k ∧ a * x k + b * y k ≤ ω
  constructor
  · exact add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
  · have h3 := mul_le_mul_of_nonneg_left h1.2 ha
    have h4 := mul_le_mul_of_nonneg_left h2.2 hb
    have h5 : a * ω + b * ω = ω := by rw [← add_mul, hab, one_mul]
    linarith

open Classical in
/-- **p. 204** (Krishna): the vector `q^i(z)` of the probabilities of winning the units, as a
function of the value vector `z` that bidder `i` acts on. It is set to `0` outside `𝒳`. -/
noncomputable def allocVec (A : AuctionForm ι K B) (ν : ι → Measure (valueSet ω K))
    (γ : ∀ i, valueSet ω K → B i) (i : ι) (v : Fin K → ℝ) : Fin K → ℝ :=
  if h : v ∈ valueSet ω K then A.allocProb ν γ i (γ i ⟨v, h⟩) else 0

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem allocVec_coe (i : ι) (x : valueSet ω K) :
    allocVec A ν γ i x = A.allocProb ν γ i (γ i x) := by
  simp only [allocVec, x.2, ↓reduceDIte]

theorem abs_allocVec_le (h : A.IsRegular ν γ) (i : ι) (v : Fin K → ℝ) (k : Fin K) :
    |allocVec A ν γ i v k| ≤ 1 := by
  unfold allocVec
  split_ifs with hv
  · exact AuctionForm.abs_allocProb_le h i ⟨v, hv⟩ k
  · simp

/-- **Equation (14.1)** (Krishna, p. 204): in equilibrium no type gains by acting like another
type. -/
theorem equation_14_1 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x z : valueSet ω K) :
    allocVec A ν γ i z ⬝ᵥ x.1 - A.expPay ν γ i (γ i z) ≤
      allocVec A ν γ i x ⬝ᵥ x.1 - A.expPay ν γ i (γ i x) := by
  rw [allocVec_coe, allocVec_coe]
  exact (maxPayoff_eq (fun _ => measurable_valueBid) h
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq) (Set.mem_univ x)).1.2 ⟨z, rfl⟩

/-- **Equation (14.2)** (Krishna, p. 204): the equilibrium payoff is the maximum of
`q^i(z) · x - m^i(z)` over all `z`. -/
theorem equation_14_2 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    IsGreatest (Set.range fun z : valueSet ω K =>
        allocVec A ν γ i z ⬝ᵥ x.1 - A.expPay ν γ i (γ i z)) (maxPayoff A ν γ i x) ∧
      maxPayoff A ν γ i x =
        (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) ∧
      maxPayoff A ν γ i x = allocVec A ν γ i x ⬝ᵥ x.1 - A.expPay ν γ i (γ i x) := by
  have h1 := maxPayoff_eq (i := i) (fun _ => measurable_valueBid) h
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq) (Set.mem_univ x)
  simp only [allocVec_coe]
  have h2 : maxPayoff A ν γ i x = _ := h1.2
  rw [AuctionForm.interim_eq (fun _ => measurable_valueBid) h, h2]
  exact ⟨h1.1, rfl, rfl⟩

/-- **Equation (14.3)** (Krishna, p. 205): `U^i(z) ≥ U^i(x) + q^i(x) · (z - x)` for all `x` and
`z`; the vector `q^i(x)` is a subgradient of `U^i` at `x`. -/
theorem equation_14_3 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι) :
    IsSubgradientOn (valueSet ω K) (maxPayoff A ν γ i) (allocVec A ν γ i) := by
  intro x hx z hz
  have h1 := (equation_14_2 h heq i ⟨x, hx⟩).2.2
  have h2 := (equation_14_2 h heq i ⟨z, hz⟩).2.2
  have h3 := equation_14_1 h heq i ⟨z, hz⟩ ⟨x, hx⟩
  dsimp only at h1 h2 h3
  rw [h1, h2, dotProduct_sub]
  linarith

/-- **p. 205** (Krishna): the function `U^i` is convex on `𝒳`, and it is (Lipschitz) continuous. -/
theorem claim_14_payoff_convex (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι) :
    ConvexOn ℝ (valueSet ω K) (maxPayoff A ν γ i) ∧
      LipschitzOnWith (Real.toNNReal K) (maxPayoff A ν γ i) (valueSet ω K) := by
  refine ⟨subgradient_convexOn convex_valueSet (equation_14_3 h heq i), ?_⟩
  have h1 := subgradient_lipschitz (equation_14_3 h heq i) zero_le_one
    fun v _ k => abs_allocVec_le h i v k
  simpa using h1

/-- **Equation (14.4)** and the text on pp. 205-206 (Krishna): the function `V(t) = U^i(t x)` is
convex and continuous on `[0, 1]`, it is differentiable almost everywhere, and
`V(1) = V(0) + ∫₀¹ V'(t) dt`. At every `t ∈ (0, 1)` at which `V` is differentiable,
`V'(t) = q^i(t x) · x`. -/
theorem equation_14_4 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    let V := fun t : ℝ => maxPayoff A ν γ i (t • x.1)
    ConvexOn ℝ (Set.Icc 0 1) V ∧ ContinuousOn V (Set.Icc 0 1) ∧
      (∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ V t) ∧
        V 1 = V 0 + ∫ t in (0 : ℝ)..1, deriv V t ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ d, HasDerivAt V d t →
            d = allocVec A ν γ i (t • x.1) ⬝ᵥ x.1 := by
  intro V
  obtain ⟨h1, h2⟩ := claim_14_payoff_convex h heq i
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x.1 ∈ valueSet ω K := fun t ht => smul_mem_valueSet x.2 ht
  have hconv : ConvexOn ℝ (Set.Icc 0 1) V := by
    refine ⟨convex_Icc 0 1, fun s hs1 t ht a b ha hb hab => ?_⟩
    have h3 := h1.2 (hs s hs1) (hs t ht) ha hb hab
    have h4 : (a • s + b • t) • x.1 = a • s • x.1 + b • t • x.1 := by
      rw [add_smul, smul_assoc, smul_assoc]
    change maxPayoff A ν γ i ((a • s + b • t) • x.1) ≤ _
    rw [h4]
    exact h3
  have hcont : ContinuousOn V (Set.Icc 0 1) :=
    h2.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hs
  obtain ⟨h3, -, h4⟩ := claim_14_convex_line hconv hcont
  refine ⟨hconv, hcont, h3, h4, fun t ht d hd => ?_⟩
  have h5 : HasDerivAt (fun s : ℝ => s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1))
      (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) t := by
    simpa using (hasDerivAt_id t).mul_const (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)
  have h6 : IsLocalMin (fun s => V s - s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)) t := by
    change ∀ᶠ s in nhds t, V t - t * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) ≤
      V s - s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs1
    have h7 := equation_14_3 h heq i _ (hs t ⟨ht.1.le, ht.2.le⟩) _ (hs s ⟨hs1.1.le, hs1.2.le⟩)
    rw [← sub_smul, dotProduct_smul, smul_eq_mul, sub_mul] at h7
    change V t + _ ≤ V s at h7
    linarith
  have h8 := IsLocalMin.hasDerivAt_eq_zero h6 (hd.sub h5)
  linarith

/-- **Equation (14.5)** (Krishna, p. 206): `U^i(x) = U^i(0) + ∫₀¹ q^i(t x) · x dt` for every
`x ∈ 𝒳`, in every equilibrium of every auction. The integral exists. -/
theorem equation_14_5 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    IntervalIntegrable (fun t : ℝ => allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) volume 0 1 ∧
      maxPayoff A ν γ i x = maxPayoff A ν γ i 0 +
        ∫ t in (0 : ℝ)..1, allocVec A ν γ i (t • x.1) ⬝ᵥ x.1 :=
  subgradient_ray (equation_14_3 h heq i) zero_le_one (fun v _ k => abs_allocVec_le h i v k)
    fun _ hs => smul_mem_valueSet x.2 hs

/-- **Notes to Chapter 14** (Krishna, p. 211): the calculation of the payoff does not depend on the
path. For every continuously differentiable path `α : [0, 1] → 𝒳` from `0` to `x`,
`U^i(x) = U^i(0) + ∫₀¹ q^i(α(t)) · α'(t) dt`. -/
theorem claim_14_path_independent (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    {α α' : ℝ → Fin K → ℝ} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ valueSet ω K)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (α' t) (Set.Icc 0 1) t)
    (hc : ContinuousOn α' (Set.Icc 0 1)) (h0 : α 0 = 0) :
    IntervalIntegrable (fun t => allocVec A ν γ i (α t) ⬝ᵥ α' t) volume 0 1 ∧
      maxPayoff A ν γ i (α 1) = maxPayoff A ν γ i 0 +
        ∫ t in (0 : ℝ)..1, allocVec A ν γ i (α t) ⬝ᵥ α' t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hL : LipschitzOnWith (Real.toNNReal C) α (Set.Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C)
  rw [← h0]
  exact subgradient_path (equation_14_3 h heq i) zero_le_one
    (fun v _ k => abs_allocVec_le h i v k) hα hL (Filter.Eventually.of_forall fun t ht =>
      (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    fun t ht z hz => equation_14_3 h heq i _ (hα t ht) z hz

/-- **Notes to Chapter 14** (Krishna, p. 211): the integral does not depend on the selection from
the subgradient mapping. If `p(t)` is any subgradient of `U^i` at `α(t)`, the integral of
`p(t) · α'(t)` is equal to that of `q^i(α(t)) · α'(t)`. -/
theorem claim_14_selection (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    {α α' : ℝ → Fin K → ℝ} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ valueSet ω K)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (α' t) (Set.Icc 0 1) t)
    (hc : ContinuousOn α' (Set.Icc 0 1)) (h0 : α 0 = 0) {p : ℝ → Fin K → ℝ}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ valueSet ω K,
      maxPayoff A ν γ i (α t) + p t ⬝ᵥ (z - α t) ≤ maxPayoff A ν γ i z) :
    IntervalIntegrable (fun t => p t ⬝ᵥ α' t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, p t ⬝ᵥ α' t = ∫ t in (0 : ℝ)..1, allocVec A ν γ i (α t) ⬝ᵥ α' t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hL : LipschitzOnWith (Real.toNNReal C) α (Set.Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have h1 := subgradient_path (equation_14_3 h heq i) zero_le_one
    (fun v _ k => abs_allocVec_le h i v k) hα hL (Filter.Eventually.of_forall fun t ht =>
      (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hp
  have h2 := (claim_14_path_independent h heq i hα hd hc h0).2
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h0] at h2
  linarith

variable {A' : AuctionForm ι K B'} {γ' : ∀ i, valueSet ω K → B' i}

/-- **Proposition 14.1** (Krishna, p. 206), **revenue equivalence for multiunit auctions**. The
value vectors of the bidders are independent, with arbitrary distributions on `𝒳`. Consider
equilibria of two auctions with the same allocation rule, that is, with the same probabilities
`q_k^i(z^i)` that bidder `i` wins his `k`-th unit. Then the equilibrium payoff functions of bidder
`i` differ by an additive constant, and so do his expected payment functions. -/
theorem proposition_14_1 (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hq : ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z)) :
    ∃ c : ℝ, ∀ x : valueSet ω K,
      (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
          (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) + c ∧
        A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) - c := by
  by_cases hne : Nonempty (valueSet ω K)
  · obtain ⟨x₀⟩ := hne
    have h0 : (0 : Fin K → ℝ) ∈ valueSet ω K := by
      simpa using smul_mem_valueSet x₀.2 (s := 0) ⟨le_rfl, zero_le_one⟩
    refine ⟨_, fun x => payoff_equivalence (T := fun _ => Set.univ)
      (fun _ => measurable_valueBid) h h' ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq)
      ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq') (fun t _ s hs =>
        ⟨⟨_, smul_mem_valueSet t.2 hs⟩, Set.mem_univ _, rfl⟩) (fun t _ => by rw [hq t])
      (t₀ := ⟨0, h0⟩) (Set.mem_univ _) rfl (Set.mem_univ x)⟩
  · exact ⟨0, fun x => absurd ⟨x⟩ hne⟩

/-- **p. 206** (Krishna): if moreover the type with the value vector `0` pays nothing in both
auctions, the expected payments (and payoffs) are the same. -/
theorem proposition_14_1_zero (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hq : ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z))
    (hm : ∀ z : valueSet ω K, z.1 = 0 → A.expPay ν γ i (γ i z) = 0)
    (hm' : ∀ z : valueSet ω K, z.1 = 0 → A'.expPay ν γ' i (γ' i z) = 0) (x : valueSet ω K) :
    (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
        (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) ∧
      A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) := by
  obtain ⟨c, hc⟩ := proposition_14_1 h h' heq heq' i hq
  have h0 : (0 : Fin K → ℝ) ∈ valueSet ω K := by
    simpa using smul_mem_valueSet x.2 (s := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := (hc ⟨0, h0⟩).2
  rw [hm _ rfl, hm' _ rfl] at h1
  have h2 : c = 0 := by linarith
  have h3 := hc x
  rwa [h2, add_zero, sub_zero] at h3

/-- Every relatively open part of `𝒳` has positive volume. -/
theorem valueSet_volume_pos (hω : 0 < ω) {O : Set (Fin K → ℝ)} (hO : IsOpen O)
    (hne : (O ∩ valueSet ω K).Nonempty) : 0 < volume (O ∩ valueSet ω K) := by
  obtain ⟨x, hxO, hx⟩ := hne
  exact ((hO.inter isOpen_openValueSet).measure_pos volume
    (openValueSet_dense hω hx hO hxO)).trans_le
      (measure_mono (Set.inter_subset_inter_right _ openValueSet_subset))

/-- Proposition 14.1 if the allocation probabilities agree only **almost everywhere** on `𝒳`. If the
value vector of bidder `i` has a density that is positive almost everywhere on `𝒳`, this means: for
almost all types. The conclusion for the payoffs holds for all types, and that for the payments for
all types at which the allocation probabilities agree. -/
theorem proposition_14_1_ae (hω : 0 < ω) (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hν : volume.restrict (valueSet ω K) ≪ (ν i).map ((↑) : valueSet ω K → Fin K → ℝ))
    (hq : ∀ᵐ z ∂(ν i), A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z)) :
    ∃ c : ℝ, ∀ x : valueSet ω K,
      (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
          (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) + c ∧
        (A.allocProb ν γ i (γ i x) = A'.allocProb ν γ' i (γ' i x) →
          A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) - c) := by
  have hem : MeasurableEmbedding ((↑) : valueSet ω K → Fin K → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_valueSet ω K)
  have h1 : ∀ᵐ v : Fin K → ℝ, v ∈ valueSet ω K → allocVec A' ν γ' i v = allocVec A ν γ i v := by
    rw [← ae_restrict_iff' (measurableSet_valueSet ω K)]
    refine hν.ae_le ?_
    refine (hem.ae_map_iff).2 ?_
    filter_upwards [hq] with z hz
    rw [allocVec_coe, allocVec_coe, hz]
  have h2 := subgradient_ae_unique (fun x hx t ht => smul_mem_valueSet hx ht)
    (fun O hO hne => valueSet_volume_pos hω hO hne) (equation_14_3 h' heq' i)
    (equation_14_3 h heq i) zero_le_one (fun v _ k => abs_allocVec_le h' i v k)
    (fun v _ k => abs_allocVec_le h i v k) h1
  refine ⟨maxPayoff A' ν γ' i 0 - maxPayoff A ν γ i 0, fun x => ?_⟩
  have h3 := h2 x x.2
  have h4 := equation_14_2 h heq i x
  have h5 := equation_14_2 h' heq' i x
  constructor
  · rw [← h4.2.1, ← h5.2.1]
    linarith
  · intro h6
    have h7 := h4.2.2
    have h8 := h5.2.2
    rw [allocVec_coe] at h7 h8
    rw [← h6] at h8
    linarith

/-! ### Expected revenue -/

/-- The expected revenue of the seller. -/
noncomputable def expRevenue (A : AuctionForm ι K B) (μ : ∀ i, Measure (X i))
    (β : ∀ i, X i → B i) : ℝ :=
  ∫ x, ∑ i, A.pay (playAt β x) i ∂(Measure.pi μ)

/-- The expected revenue is the sum of the expected payments of the bidders. -/
theorem expRevenue_eq
    (hi : ∀ i, Integrable (fun x => A.pay (playAt β x) i) (Measure.pi μ))
    (h : A.IsRegular μ β) :
    (∀ i, Integrable (fun t => A.expPay μ β i (β i t)) (μ i)) ∧
      expRevenue A μ β = ∑ i, ∫ t, A.expPay μ β i (β i t) ∂(μ i) := by
  have key : ∀ i, Integrable (fun t => A.expPay μ β i (β i t)) (μ i) ∧
      ∫ x, A.pay (playAt β x) i ∂(Measure.pi μ) = ∫ t, A.expPay μ β i (β i t) ∂(μ i) := fun i => by
    let G : IncompleteGame B X := ⟨SignalStructure.indep μ, fun i b _ => A.pay b i⟩
    have h1 := G.exAnte_update_eq β i (β i) (by rw [Function.update_eq_self]; exact hi i)
    rw [Function.update_eq_self] at h1
    have h2 : (G.prior.map fun x => x i) = μ i := (measurePreserving_eval μ i).map_eq
    have h3 : ∀ t, G.interim β i t (β i t) = A.expPay μ β i (β i t) := fun t =>
      IncompleteGame.interim_indep μ (fun i b _ => A.pay b i) β i t (β i t) (h.pay_meas i t)
    simp only [h2, h3] at h1
    exact h1
  refine ⟨fun i => (key i).1, ?_⟩
  rw [expRevenue, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => (key i).2

/-- **p. 206** (Krishna): if two auctions have the same allocation rule in equilibrium and the type
with the value vector `0` pays nothing, the expected revenue is the same. -/
theorem claim_14_revenue {A' : AuctionForm ι K B'} {γ' : ∀ i, valueSet ω K → B' i}
    (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (hi : ∀ i, Integrable (fun x => A.pay (playAt γ x) i) (Measure.pi ν))
    (hi' : ∀ i, Integrable (fun x => A'.pay (playAt γ' x) i) (Measure.pi ν))
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ')
    (hq : ∀ i, ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z))
    (h0 : ∀ i, ∀ z : valueSet ω K, z.1 = 0 → A.expPay ν γ i (γ i z) = 0)
    (h0' : ∀ i, ∀ z : valueSet ω K, z.1 = 0 → A'.expPay ν γ' i (γ' i z) = 0) :
    expRevenue A ν γ = expRevenue A' ν γ' := by
  rw [(expRevenue_eq hi h).2, (expRevenue_eq hi' h').2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (proposition_14_1_zero h h' heq heq' i (hq i) (h0 i) (h0' i) x).2.symm

/-- **p. 204** (Krishna): the direct mechanisms are the auction forms in which the actions are the
value vectors; that such a mechanism is incentive compatible means that truth-telling is an
equilibrium. Proposition 14.1 contains the case of two incentive compatible mechanisms with the same
allocation rule `q`. -/
theorem claim_14_direct {M M' : AuctionForm ι K fun _ => valueSet ω K}
    (h : M.IsRegular ν fun _ z => z) (h' : M'.IsRegular ν fun _ z => z)
    (heq : (M.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE fun _ z => z)
    (heq' : (M'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE fun _ z => z) (i : ι)
    (hq : ∀ z, M.allocProb ν (fun _ z => z) i z = M'.allocProb ν (fun _ z => z) i z) :
    ∃ c : ℝ, ∀ x, M'.expPay ν (fun _ z => z) i x = M.expPay ν (fun _ z => z) i x - c := by
  obtain ⟨c, hc⟩ := proposition_14_1 h h' heq heq' i hq
  exact ⟨c, fun x => (hc x).2⟩

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bid function for the second unit in the uniform-price auction

Krishna, *Auction Theory*, §14.2 (pp. 208-209): the solution of the differential equation (14.9).
`D` is the distribution `F_2` of the value of the second unit, on `[0, ω]` with `ω` finite.

* `uniformBid D`: `β(z) = z - (1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))`, which also makes sense at
  `z = ω`, where the hazard rate does not exist.
* `uniformBid_strictMonoOn`, `uniformBid_continuousOn`, `uniformBid_mem`: `β` is strictly increasing
  and continuous on `[0, ω]`, `β(0) = 0`, `β(ω) = ω`, and `0 ≤ β(z) ≤ z`.
* `uniformBid_equation`: the integral equation on p. 208 on all of `[0, ω]`.
* `equation_14_9`: the differential equation; `equation_14_9_unique`, `equation_integral_unique`:
  `β` is the only solution of the differential equation and of the integral equation.
* `equation_14_10`: `β(z) = ∫₀ᶻ y λ_2(y) L(y|z) dy`, which is `∫₀ᶻ y dL(y|z)`. The formula (14.10)
  as printed has a further factor `λ_2(y)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations

/-- **pp. 208-209** (Krishna): the bid for the second unit in the uniform-price auction,
`β(z) = z - (1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))`. See `equation_14_10` for the formula of the
text. -/
noncomputable def uniformBid (D : ValueDist) (z : ℝ) : ℝ :=
  z - (1 - D.F z) * ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹

variable {D : ValueDist} {ω : ℝ} (hω : D.ω = (ω : EReal))

include hω

theorem omega_pos : 0 < ω := by
  have h := D.ω_pos
  rw [hω] at h
  exact_mod_cast h

/-- Below `ω` the probability of a higher value is positive. -/
theorem tail_pos {z : ℝ} (hz : z < ω) : 0 < 1 - D.F z :=
  D.one_sub_F_pos (by rw [hω]; exact_mod_cast hz)

theorem tail_zero {z : ℝ} (hz : ω ≤ z) : 1 - D.F z = 0 := by
  rw [D.F_eq_one (by rw [hω]; exact_mod_cast hz), sub_self]

theorem mem_openSupport_iff {z : ℝ} : z ∈ openSupport D.ω ↔ z ∈ Set.Ioo 0 ω := by
  rw [hω, openSupport_coe]

theorem tailInv_continuousOn : ContinuousOn (fun y => (1 - D.F y)⁻¹) (Set.Iio ω) :=
  (continuous_const.sub D.F_continuous).continuousOn.inv₀ fun _ hy => (tail_pos hω hy).ne'

theorem tailInv_integrable {a b : ℝ} (ha : a < ω) (hb : b < ω) :
    IntervalIntegrable (fun y => (1 - D.F y)⁻¹) volume a b :=
  ((tailInv_continuousOn hω).mono fun _ hy => hy.2.trans_lt (max_lt ha hb)).intervalIntegrable

omit hω in
theorem uniformBid_of_nonpos {z : ℝ} (hz : z ≤ 0) : uniformBid D z = 0 := by
  have h : ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ = ∫ _y in (0 : ℝ)..z, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_ge hz] at hy
    simp [D.F_eq_zero hy.2]
  rw [uniformBid, h, D.F_eq_zero hz]
  simp

omit hω in
/-- `β(0) = 0`. -/
theorem uniformBid_zero : uniformBid D 0 = 0 := uniformBid_of_nonpos le_rfl

/-- `β(ω) = ω`: at the highest value the bid is truthful. -/
theorem uniformBid_of_ge {z : ℝ} (hz : ω ≤ z) : uniformBid D z = z := by
  rw [uniformBid, tail_zero hω hz, zero_mul, sub_zero]

/-- `β` is strictly increasing on `[0, ω]`. No differentiability is used. -/
theorem uniformBid_lt {z z' : ℝ} (hz : 0 ≤ z) (hzz : z < z') (hz' : z' ≤ ω) :
    uniformBid D z < uniformBid D z' := by
  have hH : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ := fun hz =>
    intervalIntegral.integral_nonneg hz fun y _ => inv_nonneg.2 (sub_nonneg.2 (D.F_le_one y))
  rcases hz'.eq_or_lt with h | h
  · rw [uniformBid_of_ge hω h.ge, uniformBid]
    have := mul_nonneg (sub_nonneg.2 (D.F_le_one z)) (hH hz)
    linarith
  · have hS := tail_pos hω h
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (tailInv_integrable hω (omega_pos hω) (hzz.trans h)) (tailInv_integrable hω (hzz.trans h) h)
    have h2 : ∫ y in z..z', (1 - D.F y)⁻¹ < ∫ _y in z..z', (1 - D.F z')⁻¹ := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hzz
        ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt h) continuousOn_const
        (fun y hy => ?_) ⟨z, ⟨le_rfl, hzz.le⟩, ?_⟩
      · exact inv_anti₀ hS (sub_le_sub_left (D.F_mono hy.2) 1)
      · refine inv_strictAnti₀ hS (sub_lt_sub_left ?_ 1)
        exact D.F_strictMonoOn_of_lt hz ((mem_openSupport_iff hω).2 ⟨hz.trans_lt hzz, h⟩) hzz
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 := mul_lt_mul_of_pos_left h2 hS
    have h4 : (1 - D.F z') * ((z' - z) * (1 - D.F z')⁻¹) = z' - z := by field_simp
    have h5 := mul_nonneg (sub_nonneg.2 (D.F_mono hzz.le)) (hH hz)
    rw [h4] at h3
    rw [uniformBid, uniformBid, ← h1]
    nlinarith

theorem uniformBid_strictMonoOn : StrictMonoOn (uniformBid D) (Set.Icc 0 ω) :=
  fun _ hz _ hz' h => uniformBid_lt hω hz.1 h hz'.2

theorem uniformBid_monotone : Monotone (uniformBid D) := by
  intro z z' h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h0 := omega_pos hω
  rcases le_or_gt z' 0 with h1 | h1
  · rw [uniformBid_of_nonpos h1, uniformBid_of_nonpos (h.le.trans h1)]
  have h2 : 0 ≤ uniformBid D z' := by
    rcases le_or_gt z' ω with h3 | h3
    · rw [← uniformBid_zero (D := D)]
      exact (uniformBid_lt hω le_rfl h1 h3).le
    · rw [uniformBid_of_ge hω h3.le]
      exact h1.le
  rcases le_or_gt z 0 with h3 | h3
  · rw [uniformBid_of_nonpos h3]
    exact h2
  rcases le_or_gt z' ω with h4 | h4
  · exact (uniformBid_lt hω h3.le h h4).le
  · rw [uniformBid_of_ge hω h4.le]
    rcases le_or_gt z ω with h5 | h5
    · refine le_trans ?_ h4.le
      rw [← uniformBid_of_ge hω le_rfl]
      rcases h5.eq_or_lt with h6 | h6
      · rw [h6]
      · exact (uniformBid_lt hω h3.le h6 le_rfl).le
    · rw [uniformBid_of_ge hω h5.le]
      exact h.le

theorem uniformBid_measurable : Measurable (uniformBid D) := (uniformBid_monotone hω).measurable

omit hω in
theorem uniformBid_le {z : ℝ} (hz : 0 ≤ z) : uniformBid D z ≤ z :=
  sub_le_self _ (mul_nonneg (sub_nonneg.2 (D.F_le_one z))
    (intervalIntegral.integral_nonneg hz fun y _ => inv_nonneg.2 (sub_nonneg.2 (D.F_le_one y))))

theorem uniformBid_nonneg (z : ℝ) : 0 ≤ uniformBid D z := by
  rcases le_or_gt z 0 with h | h
  · rw [uniformBid_of_nonpos h]
  · rw [← uniformBid_zero (D := D)]
    exact uniformBid_monotone hω h.le

/-- `0 ≤ β(z) ≤ z` on `[0, ω]`: bids are shaded. -/
theorem uniformBid_mem {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    uniformBid D z ∈ Set.Icc 0 ω ∧ uniformBid D z ≤ z :=
  ⟨⟨uniformBid_nonneg hω z, (uniformBid_le hz.1).trans hz.2⟩, uniformBid_le hz.1⟩

/-- `β(z) < z` for `0 < z < ω`: there is demand reduction for all types except the extreme ones. -/
theorem uniformBid_lt_self {z : ℝ} (hz : z ∈ Set.Ioo 0 ω) : uniformBid D z < z := by
  have h1 : 0 < ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (tailInv_integrable hω (omega_pos hω) hz.2)
      (fun y hy => inv_pos.2 (tail_pos hω (hy.2.trans hz.2))) hz.1
  exact sub_lt_self _ (mul_pos (tail_pos hω hz.2) h1)

/-! ### The differential equation -/

theorem uniformBid_hasDerivAt {z : ℝ} (hz : z ∈ Set.Ioo 0 ω) :
    HasDerivAt (uniformBid D) (D.f z * ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹) z := by
  have hS := tail_pos hω hz.2
  have h1 : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹) (1 - D.F z)⁻¹ z :=
    intervalIntegral.integral_hasDerivAt_right (tailInv_integrable hω (omega_pos hω) hz.2)
      ((tailInv_continuousOn hω).stronglyMeasurableAtFilter isOpen_Iio z hz.2)
      ((tailInv_continuousOn hω).continuousAt (Iio_mem_nhds hz.2))
  have h2 := (D.hasDerivAt_F ((mem_openSupport_iff hω).2 hz)).const_sub 1
  refine ((hasDerivAt_id z).sub (h2.mul h1)).congr_deriv ?_
  rw [mul_inv_cancel₀ hS.ne']
  ring

/-- **Equation (14.9)** (Krishna, p. 208): `β'(z) = (z - β(z)) λ_2(z)` for `0 < z < ω`, and
`β(0) = 0`. -/
theorem equation_14_9 : uniformBid D 0 = 0 ∧ ∀ z ∈ Set.Ioo 0 ω,
    HasDerivAt (uniformBid D) ((z - uniformBid D z) * D.hazardRate z) z := by
  refine ⟨uniformBid_zero, fun z hz => (uniformBid_hasDerivAt hω hz).congr_deriv ?_⟩
  have hS := (tail_pos hω hz.2).ne'
  rw [uniformBid, ValueDist.hazardRate]
  field_simp
  ring

/-- The product `(1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))` tends to `0` as `z → ω`. -/
theorem uniformBid_tendsto :
    Filter.Tendsto (uniformBid D) (nhdsWithin ω (Set.Iio ω)) (nhds ω) := by
  have h0 := omega_pos hω
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- choose `c < ω` with `c > a`
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt ha h0)
    have hc0 : 0 < c := (le_max_right _ _).trans_lt hc1
    have hca : a < c := (le_max_left _ _).trans_lt hc1
    set H := ∫ y in (0 : ℝ)..c, (1 - D.F y)⁻¹ with hH
    have h1 : Filter.Tendsto (fun z => c - (1 - D.F z) * H) (nhdsWithin ω (Set.Iio ω))
        (nhds c) := by
      have h2 : Continuous fun z => c - (1 - D.F z) * H :=
        continuous_const.sub ((continuous_const.sub D.F_continuous).mul continuous_const)
      have h3 := (h2.tendsto ω).mono_left (nhdsWithin_le_nhds (s := Set.Iio ω))
      rwa [tail_zero hω le_rfl, zero_mul, sub_zero] at h3
    filter_upwards [h1.eventually (lt_mem_nhds hca), Ioo_mem_nhdsLT hc2] with z hz hz1
    refine hz.trans_le ?_
    have hS := tail_pos hω hz1.2
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (tailInv_integrable hω h0 hc2) (tailInv_integrable hω hc2 hz1.2)
    have h5 : ∫ y in c..z, (1 - D.F y)⁻¹ ≤ ∫ _y in c..z, (1 - D.F z)⁻¹ :=
      intervalIntegral.integral_mono_on hz1.1.le (tailInv_integrable hω hc2 hz1.2)
        intervalIntegrable_const fun y hy => inv_anti₀ hS (sub_le_sub_left (D.F_mono hy.2) 1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hS.le
    have h7 : (1 - D.F z) * ((z - c) * (1 - D.F z)⁻¹) = z - c := by field_simp
    rw [uniformBid, ← h4, ← hH]
    nlinarith
  · filter_upwards [Ioo_mem_nhdsLT h0] with z hz
    exact ((uniformBid_le hz.1.le).trans_lt hz.2).trans ha

/-- `β` is continuous on `[0, ω]`, also at `ω`, where the formulas of the text have no meaning. -/
theorem uniformBid_continuousOn : ContinuousOn (uniformBid D) (Set.Icc 0 ω) := by
  intro z hz
  rcases hz.2.eq_or_lt with h | h
  · subst h
    have h1 := uniformBid_tendsto hω
    have h2 : ContinuousWithinAt (uniformBid D) (Set.Iio z) z := by
      unfold ContinuousWithinAt
      rwa [uniformBid_of_ge hω le_rfl]
    refine (continuousWithinAt_insert_self.2 h2).mono fun y hy => ?_
    rcases hy.2.eq_or_lt with h3 | h3
    exacts [Or.inl h3, Or.inr h3]
  · rcases hz.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : ContinuousWithinAt (fun z => ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹)
          (Set.Icc 0 ω) 0 := by
        have h2 := intervalIntegral.continuousOn_primitive_interval' (b₁ := 0) (b₂ := ω / 2)
          (a := 0) (tailInv_integrable hω h (half_lt_self h)) Set.left_mem_uIcc
        rw [Set.uIcc_of_le (half_pos h).le] at h2
        refine (h2 0 ⟨le_rfl, (half_pos h).le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (half_pos h))] with y hy hy1
        exact ⟨hy.1, le_of_lt hy1⟩
      exact continuousWithinAt_id.sub
        ((continuous_const.sub D.F_continuous).continuousWithinAt.mul h1)
    · exact (uniformBid_hasDerivAt hω ⟨h0, h⟩).continuousAt.continuousWithinAt

/-- Every bid between `0` and `ω` is made by some type. -/
theorem uniformBid_surjOn : Set.SurjOn (uniformBid D) (Set.Icc 0 ω) (Set.Icc 0 ω) := by
  have h := intermediate_value_Icc (omega_pos hω).le (uniformBid_continuousOn hω)
  rwa [uniformBid_zero, uniformBid_of_ge hω le_rfl] at h

/-! ### The integral equation -/

omit hω in
/-- For a bounded measurable function `g` on `[0, z]`, `g f_2` is integrable. -/
theorem integrable_mul_density {g : ℝ → ℝ} (hg : Measurable g) {a b C : ℝ}
    (hC : ∀ y ∈ Set.uIoc a b, |g y| ≤ C) :
    IntervalIntegrable (fun y => g y * D.f y) volume a b := by
  rw [intervalIntegrable_iff]
  refine (Integrable.bdd_mul D.f_int.integrableOn hg.aestronglyMeasurable.restrict (c := C) ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [Real.norm_eq_abs]
  exact hC y hy

theorem integrable_uniformBid {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    IntervalIntegrable (fun y => uniformBid D y * D.f y) volume 0 z ∧
      IntervalIntegrable (fun y => y * D.f y) volume 0 z := by
  constructor
  · refine integrable_mul_density (uniformBid_measurable hω) (C := ω) fun y hy => ?_
    rw [Set.uIoc_of_le hz.1] at hy
    have h1 := uniformBid_mem hω ⟨hy.1.le, hy.2.trans hz.2⟩
    exact abs_le.2 ⟨by linarith [h1.1.1, omega_pos hω], h1.1.2⟩
  · refine integrable_mul_density measurable_id (C := ω) fun y hy => ?_
    rw [Set.uIoc_of_le hz.1] at hy
    exact abs_le.2 ⟨by linarith [hy.1, omega_pos hω, id_def y], hy.2.trans hz.2⟩

/-- **p. 208** (Krishna): the integral equation
`∫₀ᶻ y f_2(y) dy = ∫₀ᶻ 2 β(y) f_2(y) dy + (1 - F_2(z)) β(z)` for all `z ∈ [0, ω]`. -/
theorem uniformBid_equation {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * uniformBid D y * D.f y) + (1 - D.F z) * uniformBid D z := by
  obtain ⟨h1, h2⟩ := integrable_uniformBid hω hz
  have h3 : IntervalIntegrable (fun y => 2 * uniformBid D y * D.f y) volume 0 z := by
    simpa only [mul_assoc] using h1.const_mul 2
  have h4 : ∫ y in (0 : ℝ)..z, (y * D.f y - 2 * uniformBid D y * D.f y) =
      (1 - D.F z) * uniformBid D z - (1 - D.F 0) * uniformBid D 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      ((continuous_const.sub D.F_continuous).continuousOn.mul
        ((uniformBid_continuousOn hω).mono (Set.Icc_subset_Icc_right hz.2))) (fun y hy => ?_)
      (h2.sub h3)
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans_le hz.2⟩
    have hS := (tail_pos hω hy'.2).ne'
    refine (((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).mul
      ((equation_14_9 hω).2 y hy')).congr_deriv ?_
    rw [ValueDist.hazardRate]
    field_simp
    ring
  rw [intervalIntegral.integral_sub h2 h3, uniformBid_zero, mul_zero, sub_zero] at h4
  linarith

/-- The function `β` is the only solution of the differential equation (14.9) with `β(0) = 0`. -/
theorem equation_14_9_unique {γ : ℝ → ℝ} (h0 : γ 0 = 0) (hc : ContinuousWithinAt γ (Set.Ici 0) 0)
    (hd : ∀ z ∈ Set.Ioo 0 ω, HasDerivAt γ ((z - γ z) * D.hazardRate z) z) {z : ℝ}
    (hz : z ∈ Set.Ico 0 ω) : γ z = uniformBid D z := by
  have hS := (tail_pos hω hz.2).ne'
  have h1 : ∀ y ∈ Set.Icc 0 z, y ∈ Set.Icc 0 ω := fun y hy => ⟨hy.1, hy.2.trans hz.2.le⟩
  have hcγ : ContinuousOn γ (Set.Icc 0 z) := fun y hy => by
    rcases hy.1.eq_or_lt with h | h
    · subst h
      exact hc.mono fun y hy => hy.1
    · exact (hd y ⟨h, hy.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
  have h2 : ∫ _y in (0 : ℝ)..z, (0 : ℝ) = (γ z - uniformBid D z) * (1 - D.F z)⁻¹ -
      (γ 0 - uniformBid D 0) * (1 - D.F 0)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => (γ y - uniformBid D y) * (1 - D.F y)⁻¹) hz.1
      ((hcγ.sub ((uniformBid_continuousOn hω).mono h1)).mul
        ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2)) (fun y hy => ?_)
      intervalIntegrable_const
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    refine (((hd y hy').sub ((equation_14_9 hω).2 y hy')).mul
      (((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv hSy)).congr_deriv ?_
    rw [ValueDist.hazardRate]
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [h0, uniformBid_zero, intervalIntegral.integral_zero, sub_zero, zero_mul, sub_zero] at h2
  have := (mul_eq_zero.1 h2.symm).resolve_right (inv_ne_zero hS)
  linarith

/-- The function `β` is the only solution of the integral equation on p. 208 on `[0, ω)`. The
solution is not assumed to be differentiable, continuous or monotone. At `z = ω` the equation does
not determine `β(ω)`, since `F_2(ω) = 1`. -/
theorem equation_integral_unique {γ : ℝ → ℝ}
    (hi : ∀ z ∈ Set.Ico 0 ω, IntervalIntegrable (fun y => γ y * D.f y) volume 0 z)
    (he : ∀ z ∈ Set.Ico 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * γ y * D.f y) + (1 - D.F z) * γ z) {z : ℝ}
    (hz : z ∈ Set.Ico 0 ω) : γ z = uniformBid D z := by
  set I : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, 2 * (γ y - uniformBid D y) * D.f y with hI
  have hg : ∀ x ∈ Set.Ico 0 ω, IntervalIntegrable
      (fun y => 2 * (γ y - uniformBid D y) * D.f y) volume 0 x := fun x hx => by
    refine (((hi x hx).sub (integrable_uniformBid hω ⟨hx.1, hx.2.le⟩).1).const_mul 2).congr
      fun y _ => ?_
    ring
  -- the difference in terms of `I`
  have h1 : ∀ x ∈ Set.Ico 0 ω, (1 - D.F x) * (γ x - uniformBid D x) = -I x := fun x hx => by
    have h2 := he x hx
    have h3 := uniformBid_equation hω ⟨hx.1, hx.2.le⟩
    have h4 : I x = (∫ y in (0 : ℝ)..x, 2 * γ y * D.f y) -
        ∫ y in (0 : ℝ)..x, 2 * uniformBid D y * D.f y := by
      rw [hI, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun y _ => by ring
      · simpa only [mul_assoc] using (hi x hx).const_mul 2
      · simpa only [mul_assoc] using
          (integrable_uniformBid hω ⟨hx.1, hx.2.le⟩).1.const_mul 2
    rw [h4]
    linarith
  have h1' : ∀ x ∈ Set.Ico 0 ω, γ x - uniformBid D x = -I x * (1 - D.F x)⁻¹ := fun x hx => by
    rw [← h1 x hx]
    field_simp [(tail_pos hω hx.2).ne']
  have hIc : ∀ x ∈ Set.Ico 0 ω, ContinuousOn I (Set.Icc 0 x) := fun x hx => by
    have h2 := intervalIntegral.continuousOn_primitive_interval' (a := 0) (hg x hx)
      Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hx.1] at h2
  have h2 : ∫ _y in (0 : ℝ)..z, (0 : ℝ) =
      I z * ((1 - D.F z)⁻¹) ^ 2 - I 0 * ((1 - D.F 0)⁻¹) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => I y * ((1 - D.F y)⁻¹) ^ 2) hz.1
      ((hIc z hz).mul (((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2).pow 2))
      (fun y hy => ?_) intervalIntegrable_const
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    have hcont : ContinuousOn (fun y => 2 * (γ y - uniformBid D y) * D.f y) (Set.Ioo 0 z) := by
      have h3 : ContinuousOn (fun y => 2 * (-I y * (1 - D.F y)⁻¹) * D.f y) (Set.Ioo 0 z) :=
        (continuousOn_const.mul (((hIc z hz).mono Set.Ioo_subset_Icc_self).neg.mul
          ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans hz.2))).mul
            (D.f_continuousOn.mono fun y hy =>
              (mem_openSupport_iff hω).2 ⟨hy.1, hy.2.trans hz.2⟩)
      refine h3.congr fun y hy => ?_
      simp only [h1' y ⟨hy.1.le, hy.2.trans hz.2⟩]
    have h4 : HasDerivAt I (2 * (γ y - uniformBid D y) * D.f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hg y ⟨hy.1.le, hy'.2⟩)
        (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
        (hcont.continuousAt (Ioo_mem_nhds hy.1 hy.2))
    refine (h4.mul ((((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv
      hSy).pow 2)).congr_deriv ?_
    rw [h1' y ⟨hy.1.le, hy'.2⟩]
    simp only [Pi.pow_apply]
    push_cast
    rw [pow_one]
    generalize 1 - D.F y = S at hSy ⊢
    field_simp
    ring
  have h3 : I 0 = 0 := intervalIntegral.integral_same
  rw [h3, intervalIntegral.integral_zero, zero_mul, sub_zero] at h2
  have h4 := (mul_eq_zero.1 h2.symm).resolve_right
    (pow_ne_zero 2 (inv_ne_zero (tail_pos hω hz.2).ne'))
  have h5 := h1' z hz
  rw [h4, neg_zero, zero_mul] at h5
  linarith

/-! ### The solution (14.10) -/

/-- **p. 209** (Krishna): the integrating factor `L(y|z) = exp(-∫_y^z λ_2(t) dt)` is equal to
`(1 - F_2(z)) / (1 - F_2(y))`. For fixed `z` it is a distribution function on `[0, z]` with the
density `λ_2(y) L(y|z)` and an atom `L(0|z)` at `0`. -/
theorem claim_14_integrating_factor {z : ℝ} (hz : z ∈ Set.Ico 0 ω) :
    (∀ y ∈ Set.Icc 0 z, Real.exp (-∫ t in y..z, D.hazardRate t) =
        (1 - D.F z) * (1 - D.F y)⁻¹) ∧
      ∀ y ∈ Set.Ioo 0 z, HasDerivAt (fun y => (1 - D.F z) * (1 - D.F y)⁻¹)
        (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹)) y := by
  constructor
  · intro y hy
    have hyω := hy.2.trans_lt hz.2
    have h1 := D.integral_hazardRate hy.1 (by rw [hω]; exact_mod_cast hyω)
    have h2 := D.integral_hazardRate hz.1 (by rw [hω]; exact_mod_cast hz.2)
    have h3 := intervalIntegral.integral_interval_sub_left h2.1 h1.1
    rw [← h3, h1.2, h2.2, show -(-Real.log (1 - D.F z) - -Real.log (1 - D.F y)) =
      Real.log (1 - D.F z) - Real.log (1 - D.F y) by ring, Real.exp_sub,
      Real.exp_log (tail_pos hω hz.2), Real.exp_log (tail_pos hω hyω), div_eq_mul_inv]
  · intro y hy
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    refine ((((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv
      hSy).const_mul (1 - D.F z)).congr_deriv ?_
    rw [ValueDist.hazardRate]
    field_simp

/-- **Equation (14.10)** (Krishna, p. 208), corrected: for `0 ≤ z < ω` the solution of (14.9) is
`β(z) = ∫₀ᶻ y λ_2(y) L(y|z) dy`, that is `∫₀ᶻ y dL(y|z)`. The formula as printed,
`∫₀ᶻ y λ_2(y) dL(y|z)`, counts the hazard rate twice, see `equation_14_10_printed_false`. -/
theorem equation_14_10 {z : ℝ} (hz : z ∈ Set.Ico 0 ω) :
    uniformBid D z = ∫ y in (0 : ℝ)..z,
      y * (D.hazardRate y * Real.exp (-∫ t in y..z, D.hazardRate t)) := by
  obtain ⟨h1, h2⟩ := claim_14_integrating_factor hω hz
  have hsub : ∀ y ∈ Set.uIoc 0 z, y ∈ Set.Icc 0 z := fun y hy => by
    rw [Set.uIoc_of_le hz.1] at hy
    exact ⟨hy.1.le, hy.2⟩
  have hSc : ContinuousOn (fun y => (1 - D.F y)⁻¹) (Set.Icc 0 z) :=
    (tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2
  have h3 : ∫ y in (0 : ℝ)..z, y * (D.hazardRate y * Real.exp (-∫ t in y..z, D.hazardRate t)) =
      ∫ y in (0 : ℝ)..z, y * (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹)) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hz.1] at hy
      simp only [h1 y hy]
  have hl := (D.integral_hazardRate hz.1 (by rw [hω]; exact_mod_cast hz.2)).1
  have hLc : ContinuousOn (fun y => (1 - D.F z) * (1 - D.F y)⁻¹) (Set.Icc 0 z) :=
    continuousOn_const.mul hSc
  have hint : IntervalIntegrable (fun y => y * (D.hazardRate y *
      ((1 - D.F z) * (1 - D.F y)⁻¹))) volume 0 z := by
    refine (hl.mul_continuousOn (g := fun y => y * ((1 - D.F z) * (1 - D.F y)⁻¹)) ?_).congr
      fun y _ => ?_
    · rw [Set.uIcc_of_le hz.1]
      exact continuousOn_id.mul hLc
    · ring
  have hint2 : IntervalIntegrable (fun y => (1 - D.F z) * (1 - D.F y)⁻¹) volume 0 z :=
    (tailInv_integrable hω (omega_pos hω) hz.2).const_mul _
  have h4 : ∫ y in (0 : ℝ)..z, ((1 - D.F z) * (1 - D.F y)⁻¹ +
      y * (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹))) =
        z * ((1 - D.F z) * (1 - D.F z)⁻¹) - 0 * ((1 - D.F z) * (1 - D.F 0)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => y * ((1 - D.F z) * (1 - D.F y)⁻¹)) hz.1 (continuousOn_id.mul hLc)
      (fun y hy => ?_) (hint2.add hint)
    exact ((hasDerivAt_id y).mul (h2 y hy)).congr_deriv (by simp only [id]; ring)
  rw [intervalIntegral.integral_add hint2 hint, mul_inv_cancel₀ (tail_pos hω hz.2).ne',
    intervalIntegral.integral_const_mul] at h4
  rw [h3, uniformBid]
  linarith

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three units and two bidders with values for two units

Krishna, *Auction Theory*, §14.2 (pp. 206-207): the environment.

* `threeValue`: a value vector `(x_1, x_2)` as the vector `(x_1, x_2, 0)` of marginal values for the
  three units.
* `IsSecondUnitLaw μ D`: `μ` is a distribution of `(X_1, X_2)` on `{x ∈ [0, ω]² : x_1 ≥ x_2}` under
  which `X_2` has the distribution `F_2` given by `D`. Only this marginal distribution matters. The
  assumption that `D` is a `ValueDist` means that `F_2` has a density that is positive and
  continuous on `(0, ω)`.
* `lowMean D z`: `∫₀ᶻ y f_2(y) dy`, the right side of (14.6), which is
  `Prob[X_2 < z] E[X_2 | X_2 < z]` (`lowMean_eq`).
* `secondUnit_integral`: expectations of functions of `X_2`.
* `lowMean_optimal`: `F_2(z) x - ∫₀ᶻ y f_2(y) dy` is maximal at `z = x`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- **p. 206** (Krishna): a bidder with the value vector `(x_1, x_2)` has the marginal values
`(x_1, x_2, 0)` for the three units. -/
def threeValue {ω : ℝ} (t : valueSet ω 2) : BidVec 3 :=
  ⟨![t.1 0, t.1 1, 0], by
    have h0 := t.2.2 0
    have h1 := t.2.2 1
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    exact ⟨Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨h2, h1.1⟩),
      Fin.forall_fin_succ.2 ⟨h0.1, Fin.forall_fin_two.2 ⟨h1.1, le_rfl⟩⟩⟩⟩

variable {ω : ℝ}

/-- This is the limited demand model of §13.1 with `K = 3` and `L = 2`. -/
theorem threeValue_eq (t : valueSet ω 2) : (threeValue t).1 = padUnits 3 t.1 := by
  funext k
  fin_cases k <;> simp [threeValue, padUnits]

theorem measurable_firstValue : Measurable fun t : valueSet ω 2 => t.1 0 :=
  (measurable_pi_apply 0).comp measurable_subtype_coe

theorem measurable_secondValue : Measurable fun t : valueSet ω 2 => t.1 1 :=
  (measurable_pi_apply 1).comp measurable_subtype_coe

theorem measurable_threeValue : Measurable (threeValue (ω := ω)) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [measurable_firstValue, measurable_secondValue, measurable_const]

/-- **pp. 206-207** (Krishna): `μ` is the distribution of a value vector `(X_1, X_2)`, and the value
`X_2` of the second unit has the distribution `F_2` given by `D`, on `[0, ω]`. (The book takes
`ω = 1`.) -/
structure IsSecondUnitLaw (μ : Measure (valueSet ω 2)) (D : ValueDist) : Prop where
  prob : IsProbabilityMeasure μ
  top : D.ω = (ω : EReal)
  cdf : ∀ y, μ.real {t | t.1 1 ≤ y} = D.F y

variable {μ : Measure (valueSet ω 2)} {D : ValueDist}

theorem IsSecondUnitLaw.map_eq (h : IsSecondUnitLaw μ D) :
    μ.map (fun t : valueSet ω 2 => t.1 1) = D.law := by
  have := h.prob
  have := D.isProbabilityMeasure_law
  have hm : IsProbabilityMeasure (μ.map fun t : valueSet ω 2 => t.1 1) :=
    (Measure.isProbabilityMeasure_map_iff measurable_secondValue.aemeasurable).2 h.prob
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply measurable_secondValue measurableSet_Iic, D.law_Iic, ← h.cdf,
    ofReal_measureReal]
  rfl

/-- Almost surely `0 < X_2 < ω`, and `X_2` has no atoms. -/
theorem IsSecondUnitLaw.ae_mem (h : IsSecondUnitLaw μ D) (y : ℝ) :
    ∀ᵐ t ∂μ, (0 < t.1 1 ∧ t.1 1 < ω) ∧ t.1 1 ≠ y := by
  have h1 : ∀ᵐ z ∂(μ.map fun t : valueSet ω 2 => t.1 1), (0 < z ∧ z < ω) ∧ z ≠ y := by
    rw [h.map_eq]
    have := D.noAtoms_law
    filter_upwards [D.ae_mem_openSupport, D.law_absolutelyContinuous.ae_le
      (Measure.ae_ne volume y)] with z hz hz1
    rw [h.top, openSupport_coe] at hz
    exact ⟨hz, hz1⟩
  exact ae_of_ae_map measurable_secondValue.aemeasurable h1

theorem IsSecondUnitLaw.pos (h : IsSecondUnitLaw μ D) : 0 < ω := by
  have h1 := D.ω_pos
  rw [h.top] at h1
  exact_mod_cast h1

/-- A function on `[0, ω]` that is monotone is measurable for the distribution of `X_2`. -/
theorem aestronglyMeasurable_of_monotoneOn (hω : D.ω = (ω : EReal)) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc 0 ω)) : AEStronglyMeasurable g D.law := by
  have h1 : D.law.restrict (Set.Icc 0 ω) = D.law := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    rw [hω, openSupport_coe] at hy
    exact ⟨hy.1.le, hy.2.le⟩
  rw [← h1]
  exact (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg).aestronglyMeasurable

/-- The expectation of a function that is `h(X_2)` for `X_2 < z` and the constant `c` otherwise. -/
theorem secondUnit_integral (h : IsSecondUnitLaw μ D) {z : ℝ} (hz : z ∈ Set.Icc 0 ω) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g D.law) {C : ℝ} (hC : ∀ y ∈ Set.Icc 0 ω, |g y| ≤ C) (c : ℝ) :
    ∫ t, (if t.1 1 < z then g (t.1 1) else c) ∂μ =
      (∫ y in (0 : ℝ)..z, g y * D.f y) + (1 - D.F z) * c := by
  have := D.isProbabilityMeasure_law
  have hgi : Integrable g D.law := Integrable.of_bound hg C (by
    filter_upwards [D.ae_mem_openSupport] with y hy
    rw [h.top, openSupport_coe] at hy
    exact hC y ⟨hy.1.le, hy.2.le⟩)
  have h1 : (fun y => if y < z then g y else c) = fun y =>
      (Set.Iio z).indicator g y + (Set.Ici z).indicator (fun _ => c) y := by
    funext y
    by_cases hy : y < z
    · simp [hy, not_le.2 hy]
    · simp [hy, not_lt.1 hy]
  have hi1 := hgi.indicator (measurableSet_Iio (a := z))
  have hi2 := (integrable_const (μ := D.law) c).indicator (measurableSet_Ici (a := z))
  have h2 : ∫ t, (if t.1 1 < z then g (t.1 1) else c) ∂μ =
      ∫ y, (if y < z then g y else c) ∂D.law := by
    rw [← h.map_eq, integral_map measurable_secondValue.aemeasurable]
    rw [h.map_eq, h1]
    exact (hi1.add hi2).aestronglyMeasurable
  rw [h2, h1, integral_add hi1 hi2, integral_indicator measurableSet_Iio,
    D.setIntegral_law_Iio g hz.1, integral_indicator_const _ measurableSet_Ici, D.law_real_Ici,
    smul_eq_mul]

/-- The probability that the rival has a lower value for the second unit. -/
theorem secondUnit_prob (h : IsSecondUnitLaw μ D) {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    ∫ t, (if t.1 1 < z then (1 : ℝ) else 0) ∂μ = D.F z := by
  rw [secondUnit_integral h hz (g := fun _ => 1) aestronglyMeasurable_const (C := 1)
    (fun _ _ => by simp) 0]
  simp only [one_mul, mul_zero, add_zero]
  exact (D.F_eq_integral z).symm

/-! ### The expected value of low values -/

/-- `∫₀ᶻ y f_2(y) dy`. -/
noncomputable def lowMean (D : ValueDist) (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, y * D.f y

/-- **Equation (14.6)** (Krishna, p. 207), second equality:
`Prob[X_2 < z] E[X_2 | X_2 < z] = ∫₀ᶻ y f_2(y) dy`. -/
theorem lowMean_eq (D : ValueDist) {z : ℝ} (hz : 0 < z) :
    lowMean D z = D.law.real (Set.Iio z) *
      ∫ y, y ∂(ProbabilityTheory.cond D.law (Set.Iio z)) := by
  rw [D.law_real_Iio, ← D.condMeanBelow_eq_cond hz.le, D.F_mul_condMeanBelow hz, lowMean]

theorem lowMean_nonneg (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ lowMean D z :=
  intervalIntegral.integral_nonneg hz fun y hy => mul_nonneg hy.1 (D.f_nonneg y)

/-- `∫₀ᶻ y f_2(y) dy ≤ z F_2(z)`. -/
theorem lowMean_le (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) : lowMean D z ≤ z * D.F z := by
  rw [lowMean, D.integral_id_mul_f hz]
  exact sub_le_self _ (intervalIntegral.integral_nonneg hz fun y _ => D.F_nonneg y)

/-- `∫_z^w y f_2(y) dy ≥ z (F_2(w) - F_2(z))`. -/
theorem lowMean_sub_ge (D : ValueDist) {z w : ℝ} (hzw : z ≤ w) :
    z * (D.F w - D.F z) ≤ lowMean D w - lowMean D z := by
  rw [lowMean, lowMean, intervalIntegral.integral_interval_sub_left
    (D.intervalIntegrable_id_mul_f _ _) (D.intervalIntegrable_id_mul_f _ _), D.F_sub_F,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hzw (D.f_int.intervalIntegrable.const_mul z)
    (D.intervalIntegrable_id_mul_f _ _) fun y hy => mul_le_mul_of_nonneg_right hy.1 (D.f_nonneg y)

/-- `∫_z^w y f_2(y) dy ≤ w (F_2(w) - F_2(z))`. -/
theorem lowMean_sub_le (D : ValueDist) {z w : ℝ} (hzw : z ≤ w) :
    lowMean D w - lowMean D z ≤ w * (D.F w - D.F z) := by
  rw [lowMean, lowMean, intervalIntegral.integral_interval_sub_left
    (D.intervalIntegrable_id_mul_f _ _) (D.intervalIntegrable_id_mul_f _ _), D.F_sub_F,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hzw (D.intervalIntegrable_id_mul_f _ _)
    (D.f_int.intervalIntegrable.const_mul w) fun y hy =>
      mul_le_mul_of_nonneg_right hy.2 (D.f_nonneg y)

/-- The payoff `F_2(z) x - ∫₀ᶻ y f_2(y) dy` from acting like a bidder with the value `z` for the
second unit is highest at the true value `z = x`. -/
theorem lowMean_optimal (D : ValueDist) (x z : ℝ) :
    D.F z * x - lowMean D z ≤ D.F x * x - lowMean D x := by
  rcases le_total z x with h | h
  · have := lowMean_sub_le D h
    linarith
  · have := lowMean_sub_ge D h
    linarith

/-! ### An instance -/

/-- `x (2 - x)`, the distribution function of the lower of two uniform draws, as a `ValueDist`. -/
noncomputable def lowerUniform : ValueDist :=
  ValueDist.ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) (fun x => 2 * x - x ^ 2)
    (fun x => 2 * (1 - x))
    (fun x _ => (((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_pow 2 x)).congr_deriv
      (by push_cast; ring))
    (fun x hx => by
      rw [openSupport_coe] at hx
      linarith [hx.2])
    (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 2 * x - x ^ 2 := by fun_prop
      have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1)
    (by
      have h : Continuous fun x : ℝ => 2 * x - x ^ 2 := by fun_prop
      have h1 := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      rw [upperEnd_coe]
      norm_num at h1
      exact h1)

theorem lowerUniform_top : lowerUniform.ω = ((1 : ℝ) : EReal) := rfl

/-- The density of the lower of two uniform draws is `f_2(y) = 2 (1 - y)`. -/
theorem lowerUniform_f {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : lowerUniform.f y = 2 * (1 - y) :=
  ValueDist.ofCDF_f _ _ _ _ _ (by rwa [openSupport_coe])

/-- The distribution function of the lower of two uniform draws is `F_2(y) = 2 y - y²`. -/
theorem lowerUniform_F {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : lowerUniform.F y = 2 * y - y ^ 2 := by
  rcases hy.1.eq_or_lt with h | h
  · rw [← h, ValueDist.F_zero]
    norm_num
  rcases hy.2.eq_or_lt with h1 | h1
  · rw [h1, ValueDist.F_eq_one _ (le_of_eq lowerUniform_top)]
    norm_num
  · exact ValueDist.ofCDF_F _ _ _ _ _ (by rw [openSupport_coe]; exact ⟨h, h1⟩)

/-- **Example 14.1** (Krishna, p. 207): if `(X_1, X_2)` are the order statistics of two independent
uniform draws, `X_2` has the distribution function `2 y - y²`. So the model of §14.2 is not
empty. -/
theorem lowerUniform_isSecondUnitLaw : IsSecondUnitLaw (uniformValues 2) lowerUniform := by
  have hp := (uniformValues_isValueLaw 2).2
  refine ⟨hp, lowerUniform_top, fun y => ?_⟩
  rcases lt_or_ge y 0 with h | h
  · rw [ValueDist.F_eq_zero _ h.le]
    have : {t : valueSet 1 2 | t.1 1 ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => absurd ((t.2.2 1).1.trans ht) (not_le.2 h)
    rw [this, measureReal_empty]
  rcases le_or_gt y 1 with h1 | h1
  · rw [lowerUniform_F ⟨h, h1⟩, uniformValues_cdf 1 ⟨h, h1⟩]
    have : (((1 : Fin 2) : ℕ) + 1) = 2 := rfl
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring
  · rw [ValueDist.F_eq_one _ (by rw [lowerUniform_top]; exact_mod_cast h1.le)]
    have : {t : valueSet 1 2 | t.1 1 ≤ y} = Set.univ :=
      Set.eq_univ_of_forall fun t => (t.2.2 1).2.trans h1.le
    rw [this, probReal_univ]

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions of three units in which each of two bidders submits two bids

Krishna, *Auction Theory*, §14.2 (pp. 206-210). Each of the two bidders wants two units, and submits
two bids `b_1 ≥ b_2`. Three units are sold, so of the four bids only the lowest one loses, and each
bidder is sure to win at least one unit.

* `extraUnit s c`: the probability of winning a second unit with the second bid `s` against the
  rival's second bid `c`. Ties are broken by a fair coin.
* `twoBidForm p`: the auction form with the payment `p a c`, where `a` are the own bids and `c` is
  the rival's second bid; `vickreyPay`, `uniformPay`, `discriminatoryPay`: the three auctions.
* `twoBid_interim`: expected payoffs; `twoBid_isBNE`: a condition for equilibrium;
  `twoBid_allocProb`, `twoBid_expPay`, `twoBid_revenue`: the allocation probabilities, expected
  payments and the expected revenue.
* `twoBid_interim_at`, `exists_cutoff`: with rival bids that are increasing in `x_2`, every second
  bid wins against the values below some `z`.
* `twoBid_equivalence`: revenue equivalence in this environment, from the general result: if in two
  symmetric equilibria the second bids are strictly increasing in `x_2`, the expected payments are
  the same up to a constant.
* `twoBid_eq_format`: with positive first bids and different second bids, the outcomes are those of
  the auctions of Chapter 12 for three units, with the bid vectors `(b_1, b_2, 0)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- The probability of winning the second unit with the second bid `s` if the second bid of the
rival is `c`: the lowest of the four bids loses, and ties are broken by a fair coin. -/
noncomputable def extraUnit (s c : ℝ) : ℝ := if c < s then 1 else if c = s then 1 / 2 else 0

theorem extraUnit_mem (s c : ℝ) : 0 ≤ extraUnit s c ∧ extraUnit s c ≤ 1 := by
  unfold extraUnit
  split_ifs <;> norm_num

theorem extraUnit_add (s c : ℝ) : extraUnit s c + extraUnit c s = 1 := by
  unfold extraUnit
  rcases lt_trichotomy c s with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · subst h
    norm_num
  · simp [h, h.ne', not_lt.2 h.le]

theorem extraUnit_of_ne {s c : ℝ} (h : c ≠ s) : extraUnit s c = if c < s then 1 else 0 := by
  simp [extraUnit, h]

theorem measurable_extraUnit (s : ℝ) : Measurable (extraUnit s) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_singleton s) measurable_const measurable_const)

/-- The allocation in which bidder `i` gets two units and the other bidder one unit. -/
def extraAlloc (i : Fin 2) : Fin 2 → Fin (3 + 1) := fun j => if j = i then 2 else 1

/-- The auction form with two bids per bidder. A bidder with the bids `a` pays `p a c` if the second
bid of his rival is `c`. -/
noncomputable def twoBidForm (p : BidVec 2 → ℝ → ℝ) : AuctionForm (Fin 2) 3 fun _ => BidVec 2 where
  lottery b n := ∑ i, if n = extraAlloc i then extraUnit ((b i).1 1) ((b (i + 1)).1 1) else 0
  pay b i := p (b i) ((b (i + 1)).1 1)
  nonneg b n := Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [(extraUnit_mem _ _).1, le_rfl]
  sum_one b := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_two]
    exact extraUnit_add _ _
  feasible b n h := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : n = extraAlloc i := by
      by_contra h2
      exact hi (ite_eq_right h2)
    rw [h1]
    exact (by decide : ∀ i, ∑ j, (extraAlloc i j : ℕ) ≤ 3) i

/-- Payments that exist and are bounded, whatever the bid of the rival. -/
structure IsPricing (p : BidVec 2 → ℝ → ℝ) : Prop where
  meas : ∀ a, Measurable (p a)
  bound : ∀ a c, 0 ≤ c → 0 ≤ p a c ∧ p a c ≤ 2 * a.1 0

/-- **p. 207** (Krishna), the Vickrey auction: the first unit is free, since the third-highest
competing bid is `0`; the price of a second unit is the second bid of the rival. -/
noncomputable def vickreyPay (a : BidVec 2) (c : ℝ) : ℝ := extraUnit (a.1 1) c * c

/-- **p. 208** (Krishna), the uniform-price auction: the price of every unit is the lowest of the
four bids, which is the highest losing bid. -/
noncomputable def uniformPay (a : BidVec 2) (c : ℝ) : ℝ := (1 + extraUnit (a.1 1) c) * min (a.1 1) c

/-- **p. 210** (Krishna), the discriminatory auction: a bidder pays his own winning bids. -/
noncomputable def discriminatoryPay (a : BidVec 2) (c : ℝ) : ℝ :=
  a.1 0 + extraUnit (a.1 1) c * a.1 1

theorem isPricing_vickrey : IsPricing vickreyPay := by
  refine ⟨fun a => (measurable_extraUnit _).mul measurable_id, fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  unfold vickreyPay extraUnit
  split_ifs <;> constructor <;> linarith

theorem isPricing_uniform : IsPricing uniformPay := by
  refine ⟨fun a => ((measurable_extraUnit _).const_add 1).mul (measurable_const.min measurable_id),
    fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have h3 := extraUnit_mem (a.1 1) c
  have h4 : 0 ≤ min (a.1 1) c := le_min h1 hc
  have h5 : min (a.1 1) c ≤ a.1 0 := (min_le_left _ _).trans h2
  constructor
  · exact mul_nonneg (by linarith) h4
  · exact mul_le_mul (by linarith) h5 h4 (by norm_num)

theorem isPricing_discriminatory : IsPricing discriminatoryPay := by
  refine ⟨fun a => ((measurable_extraUnit _).mul_const _).const_add _, fun a c hc => ?_⟩
  have h1 := a.2.2 1
  have h2 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have h3 := extraUnit_mem (a.1 1) c
  unfold discriminatoryPay
  constructor
  · exact add_nonneg (a.2.2 0) (mul_nonneg h3.1 h1)
  · nlinarith

/-! ### Allocation and payoffs -/

variable {p : BidVec 2 → ℝ → ℝ}

/-- **p. 206** (Krishna): every bidder is sure to win the first unit; the second one is won with the
probability `extraUnit`, and nobody wins three units. -/
theorem twoBid_winProb (b : Fin 2 → BidVec 2) (i : Fin 2) : (twoBidForm p).winProb b i =
    ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0] := by
  have h1 : ∀ k : Fin 3, (twoBidForm p).winProb b i k =
      ∑ j : Fin 2, if (k : ℕ) < extraAlloc j i then
        extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0 := fun k => by
    change ∑ n : Fin 2 → Fin (3 + 1), (if (k : ℕ) < n i then ∑ j, (if n = extraAlloc j then
      extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0) = _
    have h2 : ∀ n : Fin 2 → Fin (3 + 1), (if (k : ℕ) < n i then ∑ j, (if n = extraAlloc j then
        extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0) =
          ∑ j, if n = extraAlloc j then (if (k : ℕ) < n i then
            extraUnit ((b j).1 1) ((b (j + 1)).1 1) else 0) else 0 := fun n => by
      by_cases h : (k : ℕ) < n i <;> simp [h]
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 := extraUnit_add ((b 0).1 1) ((b 1).1 1)
  funext k
  rw [h1, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp only [extraAlloc, Fin.isValue] <;> norm_num [h2]

theorem twoBid_payoff (b : Fin 2 → BidVec 2) (i : Fin 2) {ω : ℝ} (t : valueSet ω 2) :
    (twoBidForm p).payoff b i (threeValue t).1 =
      t.1 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * t.1 1 - p (b i) ((b (i + 1)).1 1) := by
  rw [AuctionForm.payoff_eq, twoBid_winProb]
  change _ - p (b i) ((b (i + 1)).1 1) = _
  simp [threeValue, dotProduct, Fin.sum_univ_three]

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]
  {β : valueSet ω 2 → BidVec 2}

/-- The auction as a game: the signals are the value vectors, independent draws from `μ`. -/
noncomputable abbrev twoBidGame (p : BidVec 2 → ℝ → ℝ) (μ : Measure (valueSet ω 2))
    [IsProbabilityMeasure μ] : IncompleteGame (fun _ : Fin 2 => BidVec 2) fun _ => valueSet ω 2 :=
  (twoBidForm p).game (SignalStructure.indep fun _ => μ) fun _ => threeValue

/-- The expectation of a function of the second bid of the rival, over the signals of both
bidders. -/
theorem twoBid_integral (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x, g ((Function.update (playAt (fun _ : Fin 2 => β) x) i a (i + 1)).1 1)
      ∂(Measure.pi fun _ : Fin 2 => μ) = ∫ y, g ((β y).1 1) ∂μ := by
  have hi : i + 1 ≠ i := by revert i; decide
  have h1 := measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)
  have h2 : Measurable fun y => g ((β y).1 1) :=
    hg.comp ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp hβ))
  have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => μ) h1.measurable.aemeasurable
    (f := fun y => g ((β y).1 1)) h2.aestronglyMeasurable
  rw [h1.map_eq] at h3
  simp only [Function.update_of_ne hi]
  exact h3.symm

theorem measurable_rivalSecond (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    Measurable fun x : Fin 2 → valueSet ω 2 =>
      (Function.update (playAt (fun _ : Fin 2 => β) x) i a (i + 1)).1 1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  simp only [Function.update_of_ne hi]
  exact (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
    (hβ.comp (measurable_pi_apply (i + 1))))

/-- The expected payoff from the bids `a` for a bidder with the values `(x_1, x_2)`. -/
theorem twoBid_interim (hp : IsPricing p) (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 2) : (twoBidGame p μ).interim (fun _ => β) i t a =
      ∫ y, (t.1 0 + extraUnit (a.1 1) ((β y).1 1) * t.1 1 - p a ((β y).1 1)) ∂μ := by
  have hm : Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm p).payoff
      (Function.update (playAt (fun _ : Fin 2 => β) x) i a) i (threeValue (x i)).1 := by
    simp only [twoBid_payoff, Function.update_self]
    have h1 := measurable_rivalSecond hβ i a
    exact ((measurable_firstValue.comp (measurable_pi_apply i)).add
      (((measurable_extraUnit _).comp h1).mul
        (measurable_secondValue.comp (measurable_pi_apply i)))).sub ((hp.meas a).comp h1)
  refine (IncompleteGame.interim_indep (fun _ : Fin 2 => μ)
    (fun i b x => (twoBidForm p).payoff b i (threeValue (x i)).1) (fun _ => β) i t a hm).trans ?_
  simp only [twoBid_payoff, Function.update_self]
  have hg : Measurable fun c => t.1 0 + extraUnit (a.1 1) c * t.1 1 - p a c :=
    (((measurable_extraUnit _).mul_const _).const_add _).sub (hp.meas a)
  exact twoBid_integral hβ i a hg

theorem twoBid_integrable (hp : IsPricing p) (hβ : Measurable β) (a : BidVec 2) :
    Integrable (fun y => extraUnit (a.1 1) ((β y).1 1)) μ ∧
      Integrable (fun y => p a ((β y).1 1)) μ := by
  have h1 : Measurable fun y => (β y).1 1 :=
    (measurable_pi_apply 1).comp (measurable_subtype_coe.comp hβ)
  constructor
  · refine Integrable.of_bound ((measurable_extraUnit _).comp h1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    have := extraUnit_mem (a.1 1) ((β y).1 1)
    exact abs_le.2 ⟨by linarith, this.2⟩
  · refine Integrable.of_bound ((hp.meas a).comp h1).aestronglyMeasurable (2 * a.1 0)
      (Filter.Eventually.of_forall fun y => ?_)
    have := hp.bound a _ ((β y).2.2 1)
    exact abs_le.2 ⟨by linarith, this.2⟩

/-- The expectations of §14.1 exist. -/
theorem twoBid_isRegular (hp : IsPricing p) (hβ : Measurable β) :
    (twoBidForm p).IsRegular (fun _ => μ) fun _ => β := by
  have hm : ∀ i : Fin 2, ∀ z, Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm p).pay
      (Function.update (playAt (fun _ => β) x) i (β z)) i := fun i z => by
    change Measurable fun x : Fin 2 → valueSet ω 2 => p (Function.update
      (playAt (fun _ : Fin 2 => β) x) i (β z) i) _
    simp only [Function.update_self]
    exact (hp.meas _).comp (measurable_rivalSecond hβ i (β z))
  refine ⟨fun i z n => ?_, hm, fun i z => ?_⟩
  · change Measurable fun x : Fin 2 → valueSet ω 2 => ∑ j, if n = extraAlloc j then
      extraUnit ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) j).1 1)
        ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) (j + 1)).1 1) else 0
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    by_cases hn : n = extraAlloc j
    · simp only [hn, ↓reduceIte]
      have h1 : ∀ j, Measurable fun x : Fin 2 → valueSet ω 2 =>
          (Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) j).1 1 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          exact measurable_const
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
            (hβ.comp (measurable_pi_apply j)))
      exact Measurable.ite (measurableSet_lt (h1 (j + 1)) (h1 j)) measurable_const
        (Measurable.ite (measurableSet_eq_fun (h1 (j + 1)) (h1 j)) measurable_const
          measurable_const)
    · simp only [hn, ↓reduceIte]
      exact measurable_const
  · refine Integrable.of_bound (hm i z).aestronglyMeasurable (2 * (β z).1 0)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := hp.bound (β z) _ ((Function.update (playAt (fun _ : Fin 2 => β) x) i (β z)
      (i + 1)).2.2 1)
    change ‖p (Function.update (playAt (fun _ : Fin 2 => β) x) i (β z) i) _‖ ≤ _
    rw [Function.update_self, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, h1.2⟩

/-- The probabilities `q_k^i(z^i)` of p. 204. -/
theorem twoBid_allocProb (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    (twoBidForm p).allocProb (fun _ => μ) (fun _ => β) i a =
      ![1, ∫ y, extraUnit (a.1 1) ((β y).1 1) ∂μ, 0] := by
  funext k
  unfold AuctionForm.allocProb
  simp only [twoBid_winProb, Function.update_self]
  fin_cases k
  · simp
  · exact twoBid_integral hβ i a (measurable_extraUnit _)
  · simp

/-- The expected payments `m^i(z^i)` of p. 204. -/
theorem twoBid_expPay (hp : IsPricing p) (hβ : Measurable β) (i : Fin 2) (a : BidVec 2) :
    (twoBidForm p).expPay (fun _ => μ) (fun _ => β) i a = ∫ y, p a ((β y).1 1) ∂μ := by
  unfold AuctionForm.expPay
  change ∫ x, p (Function.update (playAt (fun _ : Fin 2 => β) x) i a i) _ ∂_ = _
  simp only [Function.update_self]
  exact twoBid_integral hβ i a (hp.meas a)

/-! ### Revenue equivalence -/

omit [IsProbabilityMeasure μ] in
/-- If the second bids are given by a function `g` that is strictly increasing on `[0, ω]`, the
second unit goes almost surely to the bidder with the higher value for it: the allocation is
efficient, whatever the first bids are. -/
theorem twoBid_efficient {D : ValueDist} (h : IsSecondUnitLaw μ D) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (t : valueSet ω 2) :
    (∀ᵐ y ∂μ, extraUnit ((β t).1 1) ((β y).1 1) = if y.1 1 < t.1 1 then 1 else 0) ∧
      ∫ y, extraUnit ((β t).1 1) ((β y).1 1) ∂μ = D.F (t.1 1) := by
  have h1 : ∀ᵐ y ∂μ, extraUnit ((β t).1 1) ((β y).1 1) = if y.1 1 < t.1 1 then 1 else 0 := by
    filter_upwards [h.ae_mem (t.1 1)] with y hy
    rw [hβg, hβg, extraUnit_of_ne fun he => hy.2 (hg.injOn (y.2.2 1) (t.2.2 1) he)]
    simp only [hg.lt_iff_lt (y.2.2 1) (t.2.2 1)]
  exact ⟨h1, (integral_congr_ae h1).trans (secondUnit_prob h (t.2.2 1))⟩

/-- **Revenue equivalence** (Krishna, pp. 208 and 210), as an application of Proposition 14.1. Take
symmetric equilibria of two auctions in which the second bids are strictly increasing functions of
`x_2`. Both allocate efficiently, so the expected payments of a type `t` differ by the difference
of the payments of the type `(0, 0)`. -/
theorem twoBid_equivalence {D : ValueDist} (h : IsSecondUnitLaw μ D) {p' : BidVec 2 → ℝ → ℝ}
    {β' : valueSet ω 2 → BidVec 2} (hp : IsPricing p) (hp' : IsPricing p') (hβ : Measurable β)
    (hβ' : Measurable β') {g g' : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hg' : StrictMonoOn g' (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (hβg' : ∀ t, (β' t).1 1 = g' (t.1 1)) (heq : (twoBidGame p μ).IsBNE fun _ => β)
    (heq' : (twoBidGame p' μ).IsBNE fun _ => β') {t₀ : valueSet ω 2} (h0 : t₀.1 = 0)
    (t : valueSet ω 2) :
    ∫ y, p' (β' t) ((β' y).1 1) ∂μ - ∫ y, p' (β' t₀) ((β' y).1 1) ∂μ =
      ∫ y, p (β t) ((β y).1 1) ∂μ - ∫ y, p (β t₀) ((β y).1 1) ∂μ := by
  have h1 := payoff_equivalence (i := (0 : Fin 2)) (T := fun _ => Set.univ)
    (fun _ => measurable_threeValue) (twoBid_isRegular hp hβ) (twoBid_isRegular hp' hβ')
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq') (fun t _ s hs => by
      refine ⟨⟨_, smul_mem_valueSet t.2 hs⟩, Set.mem_univ _, ?_⟩
      funext k
      fin_cases k <;> simp [threeValue]) (fun t _ => by
        rw [twoBid_allocProb hβ, twoBid_allocProb hβ', (twoBid_efficient h hg hβg t).2,
          (twoBid_efficient h hg' hβg' t).2]) (t₀ := t₀) (Set.mem_univ _) (by
        funext k
        fin_cases k <;> simp [threeValue, h0]) (Set.mem_univ t)
  have h2 := h1.2
  rw [twoBid_expPay hp hβ, twoBid_expPay hp hβ, twoBid_expPay hp' hβ', twoBid_expPay hp' hβ'] at h2
  linarith

/-- The expected revenue is twice the average expected payment of a bidder. -/
theorem twoBid_revenue (hp : IsPricing p) (hβ : Measurable β) {C : ℝ}
    (hC : ∀ t, (β t).1 0 ≤ C) (hpm : Measurable fun z : valueSet ω 2 × ℝ => p (β z.1) z.2) :
    expRevenue (twoBidForm p) (fun _ => μ) (fun _ => β) =
      2 * ∫ t, ∫ y, p (β t) ((β y).1 1) ∂μ ∂μ := by
  have hi : ∀ i : Fin 2, Integrable (fun x : Fin 2 → valueSet ω 2 =>
      (twoBidForm p).pay (playAt (fun _ => β) x) i) (Measure.pi fun _ => μ) := fun i => by
    have h1 : Measurable fun x : Fin 2 → valueSet ω 2 =>
        (twoBidForm p).pay (playAt (fun _ => β) x) i := by
      have h2 : Measurable fun x : Fin 2 → valueSet ω 2 => (x i, (β (x (i + 1))).1 1) :=
        (measurable_pi_apply i).prodMk ((measurable_pi_apply 1).comp
          (measurable_subtype_coe.comp (hβ.comp (measurable_pi_apply (i + 1)))))
      exact hpm.comp h2
    refine Integrable.of_bound h1.aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun x => ?_)
    have h2 := hp.bound (β (x i)) _ ((β (x (i + 1))).2.2 1)
    have h3 : 0 ≤ (twoBidForm p).pay (playAt (fun _ => β) x) i := h2.1
    exact abs_le.2 ⟨by linarith [h2.1, h2.2, hC (x i)], h2.2.trans (by linarith [hC (x i)])⟩
  rw [(expRevenue_eq hi (twoBid_isRegular hp hβ)).2]
  simp only [twoBid_expPay hp hβ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### Equilibrium -/

/-- **A condition for equilibrium.** Suppose that the payoff of every type `t` from any bids is at
most `x_1 + F_2(z) x_2 - ∫₀ᶻ y f_2(y) dy` for some `z`, and that he gets this with `z = x_2` in
equilibrium. Then the strategies form an equilibrium. The bids of a type `z` are as good as a report
of the value `z` for the second unit. -/
theorem twoBid_isBNE {D : ValueDist}
    (h1 : ∀ (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2), ∃ z,
      (twoBidGame p μ).interim (fun _ => β) i t a ≤ t.1 0 + (D.F z * t.1 1 - lowMean D z))
    (h2 : ∀ (i : Fin 2) (t : valueSet ω 2), (twoBidGame p μ).interim (fun _ => β) i t (β t) =
      t.1 0 + (D.F (t.1 1) * t.1 1 - lowMean D (t.1 1))) :
    (twoBidGame p μ).IsBNE fun _ => β := by
  intro i t a
  obtain ⟨z, hz⟩ := h1 i t a
  have := lowMean_optimal D (t.1 1) z
  rw [h2]
  linarith

/-- Payoffs and payments from bids `a` that win a second unit exactly against the rivals with
`y_2 < z`, if the payment is `q(y_2)` against these rivals and `c` against the others. -/
theorem twoBid_interim_at {D : ValueDist} (h : IsSecondUnitLaw μ D) (hp : IsPricing p)
    (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2) {z : ℝ}
    (hz : z ∈ Set.Icc 0 ω) {q : ℝ → ℝ} (hq : AEStronglyMeasurable q D.law) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 ω, |q y| ≤ C) {c : ℝ}
    (he : ∀ᵐ y ∂μ, extraUnit (a.1 1) ((β y).1 1) = if y.1 1 < z then 1 else 0)
    (hpay : ∀ᵐ y ∂μ, p a ((β y).1 1) = if y.1 1 < z then q (y.1 1) else c) :
    ∫ y, p a ((β y).1 1) ∂μ = (∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c ∧
      (twoBidGame p μ).interim (fun _ => β) i t a =
        t.1 0 + (D.F z * t.1 1 - ((∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c)) := by
  have h1 : ∫ y, p a ((β y).1 1) ∂μ = (∫ y in (0 : ℝ)..z, q y * D.f y) + (1 - D.F z) * c :=
    (integral_congr_ae hpay).trans (secondUnit_integral h hz hq hC c)
  have h2 : ∫ y, extraUnit (a.1 1) ((β y).1 1) ∂μ = D.F z :=
    (integral_congr_ae he).trans (secondUnit_prob h hz)
  obtain ⟨h3, h4⟩ := twoBid_integrable (μ := μ) hp hβ a
  refine ⟨h1, ?_⟩
  have h5 : Integrable (fun y => t.1 0 + extraUnit (a.1 1) ((β y).1 1) * t.1 1) μ :=
    (integrable_const _).add (h3.mul_const _)
  rw [twoBid_interim hp hβ, integral_sub h5 h4,
    integral_add (integrable_const _) (h3.mul_const _), integral_mul_const, h1, h2,
    integral_const, probReal_univ, one_smul]
  ring

omit [IsProbabilityMeasure μ] in
/-- If the second bid of the rival is `g(y_2)` with a continuous and strictly increasing function
`g`, `g(0) = 0`, every second bid `s ≥ 0` wins exactly against the values `y_2` below some `z`.
Here `z` satisfies `g(z) = s`, or `z = ω` if `s` is higher than all bids `g(y_2)`. -/
theorem exists_cutoff {D : ValueDist} (h : IsSecondUnitLaw μ D) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 ω)) (hc : ContinuousOn g (Set.Icc 0 ω)) (h0 : g 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) : ∃ z ∈ Set.Icc 0 ω, (g z = s ∨ z = ω) ∧ g z ≤ s ∧
      ∀ᵐ y ∂μ, (g (y.1 1) < s ↔ y.1 1 < z) ∧ g (y.1 1) ≠ s := by
  have hω := h.pos
  rcases le_or_gt s (g ω) with h1 | h1
  · obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc hω.le hc ⟨h0.trans_le hs, h1⟩
    refine ⟨z, hz, Or.inl hzs, hzs.le, ?_⟩
    filter_upwards [h.ae_mem z] with y hy
    rw [← hzs]
    exact ⟨hg.lt_iff_lt (y.2.2 1) hz, fun he => hy.2 (hg.injOn (y.2.2 1) hz he)⟩
  · refine ⟨ω, ⟨hω.le, le_rfl⟩, Or.inr rfl, h1.le, ?_⟩
    filter_upwards [h.ae_mem ω] with y hy
    have h2 : g (y.1 1) < s :=
      (hg.monotoneOn (y.2.2 1) ⟨hω.le, le_rfl⟩ (y.2.2 1).2).trans_lt h1
    exact ⟨⟨fun _ => hy.1.2, fun _ => h2⟩, h2.ne⟩

/-! ### The auctions of Chapter 12 -/

/-- The bid vector `(a_1, a_2, 0)` for three units. -/
def padBid (a : BidVec 2) : BidVec 3 :=
  ⟨![a.1 0, a.1 1, 0], Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2
      ⟨a.2.1 (by decide), a.2.2 1⟩),
    Fin.forall_fin_succ.2 ⟨a.2.2 0, Fin.forall_fin_two.2 ⟨a.2.2 1, le_rfl⟩⟩⟩

/-- An average of `z_1 + ⋯ + z_n` over the ways to break ties, where `n` is the number of units
won. -/
theorem tieAverage_totalValue (A : MultiunitFormat (Fin 2) 3) (b : Fin 2 → BidVec 3) (i : Fin 2)
    (z : Fin 3 → ℝ) : tieAverage (fun j => (b j).1) (fun S => totalValue z (units S i)) =
      ∑ k, (ofFormat A).winProb b i k * z k := by
  simp only [ofFormat_winProb, ← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **p. 206** (Krishna): "in any standard auction each bidder is assured of winning at least one
unit". If the first bids are positive and the second bids are different, the auctions of Chapter 12
for three units with the bid vectors `(b_1, b_2, 0)` have the same allocation probabilities and the
same payments as the auction forms of this module. The first bids must be positive because otherwise
they can be tied with the bid `0` for the third unit. -/
theorem twoBid_eq_format {b : Fin 2 → BidVec 2} (h0 : ∀ i, 0 < (b i).1 0)
    (h1 : (b 0).1 1 ≠ (b 1).1 1) (i : Fin 2) :
    (∀ A : MultiunitFormat (Fin 2) 3, (ofFormat A).winProb (fun j => padBid (b j)) i =
        ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0]) ∧
      (ofFormat (vickrey (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        vickreyPay (b i) ((b (i + 1)).1 1) ∧
      (ofFormat (uniformPrice (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        uniformPay (b i) ((b (i + 1)).1 1) ∧
      (ofFormat (discriminatory (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        discriminatoryPay (b i) ((b (i + 1)).1 1) := by
  have hi : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hne : (b (i + 1)).1 1 ≠ (b i).1 1 := by
    fin_cases i
    exacts [h1.symm, h1]
  have hB : ∀ j, Antitone (padBid (b j)).1 := fun j => (padBid (b j)).2.1
  have hc : ∀ k, competing (fun j => (padBid (b j)).1) i k = (padBid (b (i + 1))).1 k :=
    competing_of_two hB (hi i).1 (hi i).2
  have hties : ∀ k, competing (fun j => (padBid (b j)).1) i (Fin.rev k) ≠ (padBid (b i)).1 k :=
    fun k => by
      rw [hc]
      fin_cases k
      exacts [(h0 i).ne, hne, (h0 (i + 1)).ne']
  have hw : ∀ A : MultiunitFormat (Fin 2) 3, (ofFormat A).winProb (fun j => padBid (b j)) i =
      ![1, extraUnit ((b i).1 1) ((b (i + 1)).1 1), 0] := fun A => by
    funext k
    rw [ofFormat_winProb_eq A _ i k (hties k), hc]
    fin_cases k
    · exact ite_eq_left (h0 i)
    · exact (extraUnit_of_ne hne).symm
    · exact ite_eq_right (not_lt.2 (h0 (i + 1)).le)
  refine ⟨hw, ?_, ?_, ?_⟩
  · refine (tieAverage_totalValue (vickrey (Fin 2) 3) (fun j => padBid (b j)) i
      fun k => competing (fun j => (padBid (b j)).1) i (Fin.rev k)).trans ?_
    rw [hw]
    simp only [hc, Fin.sum_univ_three]
    change 1 * 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * (b (i + 1)).1 1 + 0 * _ = _
    rw [vickreyPay]
    ring
  · have h2 := uniformPrice_payoff_eq_units hB i (fun _ => 0) hties
    have h3 := ofFormat_payoff (uniformPrice (Fin 2) 3) (fun j => padBid (b j)) i fun _ => 0
    rw [AuctionForm.payoff_eq, h2, Fin.sum_univ_three] at h3
    simp only [hc, prevBid, Fin.val_zero, Fin.val_one, ↓reduceIte] at h3
    have h4 : unitSurplus 0 0 ((padBid (b i)).1 0) ((padBid (b (i + 1))).1 (Fin.rev 0)) 0 = 0 := by
      change unitSurplus 0 0 ((b i).1 0) 0 0 = 0
      simp [unitSurplus]
    have h5 : unitSurplus 2 0 ((padBid (b i)).1 2) ((padBid (b (i + 1))).1 (Fin.rev 2))
        ((padBid (b (i + 1))).1 1) = 0 :=
      unitSurplus_zero ((padBid (b (i + 1))).2.2 _) ((padBid (b (i + 1))).2.2 _)
    have h6 : unitSurplus 1 0 ((padBid (b i)).1 1) ((padBid (b (i + 1))).1 (Fin.rev 1))
        ((padBid (b (i + 1))).1 2) = -uniformPay (b i) ((b (i + 1)).1 1) := by
      change unitSurplus 1 0 ((b i).1 1) ((b (i + 1)).1 1) 0 = _
      have h7 := (b i).2.2 1
      rw [unitSurplus, uniformPay, extraUnit_of_ne hne, sub_zero, max_eq_left h7]
      rcases lt_or_gt_of_ne hne with h8 | h8
      · simp only [h8, ↓reduceIte, min_eq_right h8.le]
        push_cast
        ring
      · simp only [not_lt.2 h8.le, ↓reduceIte, min_eq_left h8.le]
        push_cast
        ring
    have h7 : (0 : ℝ) - (ofFormat (uniformPrice (Fin 2) 3)).pay (fun j => padBid (b j)) i =
        unitSurplus 0 0 ((padBid (b i)).1 0) ((padBid (b (i + 1))).1 (Fin.rev 0)) 0 +
          unitSurplus 1 0 ((padBid (b i)).1 1) ((padBid (b (i + 1))).1 (Fin.rev 1))
            ((padBid (b (i + 1))).1 2) +
          unitSurplus 2 0 ((padBid (b i)).1 2) ((padBid (b (i + 1))).1 (Fin.rev 2))
            ((padBid (b (i + 1))).1 1) := by
      refine Eq.trans ?_ h3
      simp [dotProduct]
    rw [h4, h5, h6] at h7
    linarith
  · refine (tieAverage_totalValue (discriminatory (Fin 2) 3) (fun j => padBid (b j)) i
      (padBid (b i)).1).trans ?_
    rw [hw, Fin.sum_univ_three]
    change 1 * (b i).1 0 + extraUnit ((b i).1 1) ((b (i + 1)).1 1) * (b i).1 1 + 0 * _ = _
    rw [discriminatoryPay]
    ring

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Vickrey and the uniform-price auction for three units and two bidders

Krishna, *Auction Theory*, §14.2 (pp. 207-209). Each bidder submits two bids.

* `claim_14_vickrey_dominant`, `claim_14_vickrey_equilibrium`: truthful bidding.
* `equation_14_6`: the expected payment in the Vickrey auction, `∫₀^{x_2} y f_2(y) dy`.
* `claim_14_uniform_equilibrium`: bidding `(x_1, β(x_2))` is an equilibrium of the uniform-price
  auction, for all types and against all bid vectors.
* `equation_14_8`: the expected payment in the uniform-price auction if the second bids are `g(x_2)`
  with any strictly increasing `g`; `equation_14_7`: in equilibrium it is that of the Vickrey
  auction, by revenue equivalence.
* `claim_14_uniform_unique`: hence `g = β` in every symmetric equilibrium with strictly increasing
  second bids `g(x_2)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ] {D : ValueDist}

/-! ### The Vickrey auction -/

omit [IsProbabilityMeasure μ] in
/-- **p. 207** (Krishna): in the Vickrey auction truthful bidding is optimal whatever the rival
does. -/
theorem claim_14_vickrey_dominant (b : Fin 2 → BidVec 2) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 2) : (twoBidForm vickreyPay).payoff (Function.update b i a) i (threeValue t).1 ≤
      (twoBidForm vickreyPay).payoff (Function.update b i (valueBid t)) i (threeValue t).1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  rw [twoBid_payoff, twoBid_payoff]
  simp only [Function.update_self, Function.update_of_ne hi, vickreyPay]
  set c := (b (i + 1)).1 1
  change _ ≤ t.1 0 + extraUnit (t.1 1) c * t.1 1 - extraUnit (t.1 1) c * c
  have h1 := extraUnit_mem (a.1 1) c
  have h2 : extraUnit (t.1 1) c * (t.1 1 - c) = max (t.1 1 - c) 0 := by
    rcases lt_trichotomy c (t.1 1) with h | h | h
    · rw [extraUnit_of_ne h.ne, ite_eq_left h, one_mul, max_eq_left (by linarith)]
    · rw [h, sub_self, mul_zero, max_self]
    · rw [extraUnit_of_ne h.ne', ite_eq_right (not_lt.2 h.le), zero_mul,
        max_eq_right (by linarith)]
  have h3 : extraUnit (a.1 1) c * (t.1 1 - c) ≤ max (t.1 1 - c) 0 := by
    rcases le_total 0 (t.1 1 - c) with h | h
    · rw [max_eq_left h]
      exact mul_le_of_le_one_left h h1.2
    · rw [max_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos h1.1 h
  linarith

theorem claim_14_vickrey_equilibrium : (twoBidGame vickreyPay μ).IsBNE fun _ => valueBid := by
  intro i t a
  rw [twoBid_interim isPricing_vickrey measurable_valueBid,
    twoBid_interim isPricing_vickrey measurable_valueBid]
  have h1 := fun a : BidVec 2 => twoBid_integrable (μ := μ) isPricing_vickrey
    (measurable_valueBid (ω := ω) (K := 2)) a
  refine integral_mono
    (((integrable_const _).add ((h1 a).1.mul_const _)).sub (h1 a).2)
    (((integrable_const _).add ((h1 (valueBid t)).1.mul_const _)).sub (h1 (valueBid t)).2)
    fun y => ?_
  have hi : i + 1 ≠ i := by revert i; decide
  have h2 := claim_14_vickrey_dominant (fun _ => valueBid y) i t a
  rw [twoBid_payoff, twoBid_payoff] at h2
  simpa only [Function.update_self, Function.update_of_ne hi] using h2

/-- **Equation (14.6)** (Krishna, p. 207): the expected payment of a bidder with the values
`(x_1, x_2)` in the Vickrey auction is `∫₀^{x_2} y f_2(y) dy`. It is equal to
`Prob[X_2 < x_2] E[X_2 | X_2 < x_2]` by `lowMean_eq`, and does not depend on `x_1`. -/
theorem equation_14_6 (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm vickreyPay).expPay (fun _ => μ) (fun _ => valueBid) i (valueBid t) =
      lowMean D (t.1 1) := by
  rw [twoBid_expPay isPricing_vickrey measurable_valueBid]
  have h1 := (twoBid_interim_at h isPricing_vickrey measurable_valueBid i t (valueBid t)
    (t.2.2 1) (q := fun y => y) (c := 0) aestronglyMeasurable_id
    (C := ω) (fun y hy => abs_le.2 ⟨by linarith [hy.1, hy.2], hy.2⟩)
    (twoBid_efficient h (g := fun y => y) (fun _ _ _ _ h => h) (fun _ => rfl) t).1 (by
      filter_upwards [(twoBid_efficient h (g := fun y => y) (β := valueBid)
        (fun _ _ _ _ h => h) (fun _ => rfl) t).1] with y hy
      rw [vickreyPay, hy]
      change _ * y.1 1 = _
      split_ifs <;> simp)).1
  rw [h1, mul_zero, add_zero, lowMean]

/-! ### The uniform-price auction -/

/-- The strategy `(x_1, β(x_2))` in the uniform-price auction, with `β = uniformBid D`. -/
noncomputable def uniformStrategy (hω : D.ω = (ω : EReal)) (t : valueSet ω 2) : BidVec 2 :=
  ⟨![t.1 0, uniformBid D (t.1 1)], by
    have h0 := t.2.2 0
    have h1 := uniformBid_mem hω (t.2.2 1)
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    exact ⟨Fin.antitone_iff_succ_le.2 fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact h1.2.trans h2, Fin.forall_fin_two.2 ⟨h0.1, h1.1.1⟩⟩⟩

theorem measurable_uniformStrategy (hω : D.ω = (ω : EReal)) :
    Measurable (uniformStrategy (ω := ω) hω) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [measurable_firstValue, (uniformBid_measurable hω).comp measurable_secondValue]

/-- The payment in the uniform-price auction without a tie. -/
theorem uniformPay_of_ne (a : BidVec 2) {c : ℝ} (h : c ≠ a.1 1) :
    uniformPay a c = if c < a.1 1 then 2 * c else a.1 1 := by
  rw [uniformPay, extraUnit_of_ne h]
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp only [h1, ↓reduceIte, min_eq_right h1.le]
    ring
  · simp only [not_lt.2 h1.le, ↓reduceIte, min_eq_left h1.le]
    ring

/-- **p. 209** (Krishna): "the argument that this constitutes an equilibrium is straightforward."
Bidding `(x_1, β(x_2))` is a symmetric equilibrium of the uniform-price auction. Every type may
deviate to every bid vector. -/
theorem claim_14_uniform_equilibrium (h : IsSecondUnitLaw μ D) :
    (twoBidGame uniformPay μ).IsBNE fun _ => uniformStrategy h.top := by
  have hω := h.top
  have hm := aestronglyMeasurable_of_monotoneOn hω
    (g := fun y => 2 * uniformBid D y) fun x hx y hy hxy =>
      mul_le_mul_of_nonneg_left (uniformBid_monotone hω hxy) (by norm_num)
  have hC : ∀ y ∈ Set.Icc 0 ω, |2 * uniformBid D y| ≤ 2 * ω := fun y hy => by
    have h1 := (uniformBid_mem hω hy).1
    exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.2]⟩
  -- the payoff from any bids
  have key : ∀ (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2), ∀ z ∈ Set.Icc 0 ω,
      (uniformBid D z = a.1 1 ∨ z = ω) →
      (∀ᵐ y : valueSet ω 2 ∂μ, (uniformBid D (y.1 1) < a.1 1 ↔ y.1 1 < z) ∧
        uniformBid D (y.1 1) ≠ a.1 1) →
      (twoBidGame uniformPay μ).interim (fun _ => uniformStrategy hω) i t a =
        t.1 0 + (D.F z * t.1 1 - lowMean D z) := fun i t a z hz hza hae => by
    have h1 := (twoBid_interim_at h isPricing_uniform (measurable_uniformStrategy hω) i t a hz
      (c := a.1 1) hm hC (by
        filter_upwards [hae] with y hy
        change extraUnit (a.1 1) (uniformBid D (y.1 1)) = _
        rw [extraUnit_of_ne hy.2]
        simp only [hy.1]) (by
        filter_upwards [hae] with y hy
        change uniformPay a (uniformBid D (y.1 1)) = _
        rw [uniformPay_of_ne a hy.2]
        simp only [hy.1])).2
    have h2 : (1 - D.F z) * a.1 1 = (1 - D.F z) * uniformBid D z := by
      rcases hza with h3 | h3
      · rw [h3]
      · rw [h3, tail_zero hω le_rfl, zero_mul, zero_mul]
    rw [h1, h2, ← uniformBid_equation hω hz, lowMean]
  refine twoBid_isBNE (D := D) (fun i t a => ?_) fun i t => ?_
  · obtain ⟨z, hz, hza, -, hae⟩ := exists_cutoff h (uniformBid_strictMonoOn hω)
      (uniformBid_continuousOn hω) uniformBid_zero (a.2.2 1)
    exact ⟨z, (key i t a z hz hza hae).le⟩
  · refine key i t _ (t.1 1) (t.2.2 1) (Or.inl rfl) ?_
    filter_upwards [h.ae_mem (t.1 1)] with y hy
    exact ⟨(uniformBid_strictMonoOn hω).lt_iff_lt (y.2.2 1) (t.2.2 1),
      fun he => hy.2 ((uniformBid_strictMonoOn hω).injOn (y.2.2 1) (t.2.2 1) he)⟩

/-- **Equation (14.8)** (Krishna, p. 208): if the second bids are `g(x_2)`, with a strictly
increasing function `g`, the expected payment of a bidder with the values `(x_1, x_2)` in the
uniform-price auction is `∫₀^{x_2} 2 g(y) f_2(y) dy + (1 - F_2(x_2)) g(x_2)`. The first bids do not
matter. -/
theorem equation_14_8 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (i : Fin 2)
    (t : valueSet ω 2) : (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      (∫ y in (0 : ℝ)..t.1 1, 2 * g y * D.f y) + (1 - D.F (t.1 1)) * g (t.1 1) := by
  have hω := h.pos
  have hg0 : ∀ y ∈ Set.Icc 0 ω, 0 ≤ g y := fun y hy => by
    have h1 := (β ⟨fun _ => y, fun _ _ _ => le_rfl, fun _ => hy⟩).2.2 1
    rwa [hβg] at h1
  rw [twoBid_expPay isPricing_uniform hβ]
  refine (twoBid_interim_at h isPricing_uniform hβ i t (β t) (t.2.2 1) (c := g (t.1 1))
    (aestronglyMeasurable_of_monotoneOn h.top (g := fun y => 2 * g y) fun x hx y hy hxy =>
      mul_le_mul_of_nonneg_left (hg.monotoneOn hx hy hxy) (by norm_num)) (C := 2 * g ω)
    (fun y hy => ?_) (twoBid_efficient h hg hβg t).1 ?_).1
  · have h1 := hg0 y hy
    have h2 := hg.monotoneOn hy ⟨hω.le, le_rfl⟩ hy.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [h.ae_mem (t.1 1)] with y hy
    have h1 : g (y.1 1) ≠ g (t.1 1) := fun he => hy.2 (hg.injOn (y.2.2 1) (t.2.2 1) he)
    rw [uniformPay_of_ne _ (by rw [hβg, hβg]; exact h1), hβg, hβg]
    simp only [hg.lt_iff_lt (y.2.2 1) (t.2.2 1)]

/-- The bids `(0, 0)`. -/
def zeroBid : BidVec 2 := ⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The type with the value vector `(0, 0)`. -/
def zeroType (hω : 0 ≤ ω) : valueSet ω 2 := ⟨0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hω⟩⟩

/-- **Equation (14.7)** (Krishna, p. 208): in every symmetric equilibrium of the uniform-price
auction in which the second bids are given by a strictly increasing function of `x_2`, the expected
payment is that in the Vickrey auction, by revenue equivalence. -/
theorem equation_14_7 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame uniformPay μ).IsBNE fun _ => β) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β t) = lowMean D (t.1 1) := by
  have hω := h.pos
  have h1 := twoBid_equivalence h isPricing_vickrey isPricing_uniform measurable_valueBid hβ
    (g := fun y => y) (fun _ _ _ _ h => h) hg (fun _ => rfl) hβg claim_14_vickrey_equilibrium heq
    (t₀ := zeroType hω.le) rfl t
  rw [← twoBid_expPay isPricing_uniform hβ i, ← twoBid_expPay isPricing_uniform hβ i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i, equation_14_6 h, equation_14_6 h] at h1
  -- the type `(0, 0)` pays nothing
  have h2 : (twoBidForm uniformPay).expPay (fun _ => μ) (fun _ => β) i (β (zeroType hω.le)) =
      0 := by
    refine le_antisymm ?_ ?_
    · have h3 := heq i (zeroType hω.le) zeroBid
      rw [twoBid_interim isPricing_uniform hβ, twoBid_interim isPricing_uniform hβ] at h3
      have h4 : ∀ y, (zeroType hω.le).1 0 + extraUnit (zeroBid.1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - uniformPay zeroBid
            ((β y).1 1) = 0 := fun y => by
        have h5 : min (zeroBid.1 1) ((β y).1 1) = 0 := min_eq_left ((β y).2.2 1)
        simp only [uniformPay, h5]
        simp [zeroType]
      simp only [h4, integral_zero] at h3
      have h5 : ∀ y, (zeroType hω.le).1 0 + extraUnit ((β (zeroType hω.le)).1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - uniformPay (β (zeroType hω.le)) ((β y).1 1) =
            -uniformPay (β (zeroType hω.le)) ((β y).1 1) := fun y => by simp [zeroType]
      simp only [h5, integral_neg] at h3
      rw [twoBid_expPay isPricing_uniform hβ]
      linarith
    · rw [twoBid_expPay isPricing_uniform hβ]
      exact integral_nonneg fun y => (isPricing_uniform.bound _ _ ((β y).2.2 1)).1
  have h3 : lowMean D ((zeroType hω.le).1 1) = 0 := intervalIntegral.integral_same
  rw [h2, h3] at h1
  linarith

/-- **p. 208** (Krishna): "if `β` is the equilibrium bidding strategy for the second unit, then it
must satisfy" the integral equation; hence it is the solution of (14.9). In every symmetric
equilibrium of the uniform-price auction in which the second bids are given by a strictly increasing
function `g` of `x_2`, we have `g = β` on `[0, ω)`. (The bid of the type `x_2 = ω`, which has
probability zero, is not determined.) No differentiability or continuity of `g` is assumed. -/
theorem claim_14_uniform_unique (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2}
    (hβ : Measurable β) {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hβg : ∀ t, (β t).1 1 = g (t.1 1)) (heq : (twoBidGame uniformPay μ).IsBNE fun _ => β) :
    (∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
        (∫ y in (0 : ℝ)..z, 2 * g y * D.f y) + (1 - D.F z) * g z) ∧
      ∀ z ∈ Set.Ico 0 ω, g z = uniformBid D z := by
  have h1 : ∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * g y * D.f y) + (1 - D.F z) * g z := fun z hz => by
    set t : valueSet ω 2 := ⟨fun _ => z, fun _ _ _ => le_rfl, fun _ => hz⟩
    exact (equation_14_7 h hβ hg hβg heq 0 t).symm.trans (equation_14_8 h hβ hg hβg 0 t)
  have hω := h.pos
  refine ⟨h1, fun z hz => equation_integral_unique h.top (fun x hx => ?_)
    (fun x hx => h1 x ⟨hx.1, hx.2.le⟩) hz⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  have hsub : Set.Ioc 0 x ⊆ Set.Icc 0 ω := fun y hy => ⟨hy.1.le, hy.2.trans hx.2.le⟩
  refine Integrable.bdd_mul D.f_int.integrableOn (c := |g 0| + |g ω|)
    ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg.monotoneOn).mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : y ∈ Set.Icc 0 ω := ⟨hy.1.le, hy.2.trans hx.2.le⟩
  have h2 := hg.monotoneOn ⟨le_rfl, hω.le⟩ hy' hy'.1
  have h3 := hg.monotoneOn hy' ⟨hω.le, le_rfl⟩ hy'.2
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [neg_abs_le (g 0), abs_nonneg (g ω)],
    by linarith [le_abs_self (g ω), abs_nonneg (g 0)]⟩

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The discriminatory auction for three units and two bidders

Krishna, *Auction Theory*, §14.2 (pp. 209-210). Each bidder submits two bids.

* `discriminatoryBid D`: `β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`, the function of (14.13), with
  its properties: it is continuous and strictly increasing, and
  `0 ≤ β(z) ≤ z F_2(z) / (1 + F_2(z))`.
* `claim_14_flat_demand`: it is never optimal to bid `b_1 > b_2`.
* `claim_14_discriminatory_equilibrium`: bidding `(β(x_2), β(x_2))` is an equilibrium, for all types
  and against all bid vectors.
* `equation_14_12`, `equation_14_11`: the expected payment, directly and by revenue equivalence.
* `equation_14_13`: in every symmetric equilibrium with strictly increasing second bids `g(x_2)`,
  all types bid `(β(x_2), β(x_2))`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### The bid function -/

/-- **Equation (14.13)** (Krishna, p. 210): the bid for each unit in the discriminatory auction,
`β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`. -/
noncomputable def discriminatoryBid (D : ValueDist) (z : ℝ) : ℝ := 1 / (1 + D.F z) * lowMean D z

variable {D : ValueDist} {ω : ℝ}

theorem one_add_F_pos (D : ValueDist) (z : ℝ) : 0 < 1 + D.F z := by linarith [D.F_nonneg z]

/-- `(1 + F_2(z)) β(z) = ∫₀ᶻ y f_2(y) dy`. -/
theorem discriminatoryBid_mul (D : ValueDist) (z : ℝ) :
    (1 + D.F z) * discriminatoryBid D z = lowMean D z := by
  rw [discriminatoryBid, ← mul_assoc, mul_one_div_cancel (one_add_F_pos D z).ne', one_mul]

theorem discriminatoryBid_zero (D : ValueDist) : discriminatoryBid D 0 = 0 := by
  rw [discriminatoryBid, lowMean, intervalIntegral.integral_same, mul_zero]

theorem lowMean_continuous (D : ValueDist) : Continuous (lowMean D) :=
  intervalIntegral.continuous_primitive (fun _ _ => D.intervalIntegrable_id_mul_f _ _) 0

theorem discriminatoryBid_continuous (D : ValueDist) : Continuous (discriminatoryBid D) :=
  (continuous_const.div (continuous_const.add D.F_continuous) fun z => (one_add_F_pos D z).ne').mul
    (lowMean_continuous D)

/-- `0 ≤ β(z) ≤ z`; more precisely `β(z) ≤ z F_2(z) / (1 + F_2(z)) ≤ z / 2`. -/
theorem discriminatoryBid_mem (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ discriminatoryBid D z ∧ discriminatoryBid D z ≤ z * D.F z / (1 + D.F z) ∧
      discriminatoryBid D z ≤ z / 2 := by
  have h1 := one_add_F_pos D z
  have h2 := lowMean_le D hz
  have h3 : discriminatoryBid D z = lowMean D z / (1 + D.F z) := by
    rw [discriminatoryBid]; ring
  have h4 := D.F_le_one z
  have h5 := D.F_nonneg z
  refine ⟨?_, ?_, ?_⟩
  · rw [h3]
    exact div_nonneg (lowMean_nonneg D hz) h1.le
  · rw [h3]
    exact div_le_div_of_nonneg_right h2 h1.le
  · rw [h3, div_le_div_iff₀ h1 two_pos]
    nlinarith

/-- **p. 210** (Krishna): "the function `β` is increasing"; it is strictly increasing on
`[0, ω]`. -/
theorem discriminatoryBid_strictMonoOn (hω : D.ω = (ω : EReal)) :
    StrictMonoOn (discriminatoryBid D) (Set.Icc 0 ω) := by
  have hF : ∀ {z w : ℝ}, 0 ≤ z → z < w → w ≤ ω → D.F z < D.F w := fun hz hzw hw =>
    D.F_strictMonoOn (by rw [hω, closedSupport_coe]; exact ⟨hz, hzw.le.trans hw⟩)
      (by rw [hω, closedSupport_coe]; exact ⟨hz.trans hzw.le, hw⟩) hzw
  intro z hz w hw hzw
  have h1 := one_add_F_pos D z
  have h2 := one_add_F_pos D w
  have h3 := lowMean_sub_ge D hzw.le
  have h4 := lowMean_le D hz.1
  have h5 := hF hz.1 hzw hw.2
  rw [discriminatoryBid, discriminatoryBid, one_div_mul_eq_div, one_div_mul_eq_div,
    div_lt_div_iff₀ h1 h2]
  rcases hz.1.eq_or_lt with h | h
  · -- from the value `0`
    rw [← h] at hzw ⊢
    have h6 := lowMean_sub_ge D (z := w / 2) (w := w) (by linarith)
    have h7 := hF (half_pos hzw).le (half_lt_self hzw) hw.2
    have h8 := lowMean_nonneg D (half_pos hzw).le
    have h9 : lowMean D 0 = 0 := intervalIntegral.integral_same
    rw [h9, zero_mul, D.F_zero, add_zero, mul_one]
    nlinarith [mul_pos (half_pos hzw) (sub_pos.2 h7)]
  · nlinarith [mul_pos h (sub_pos.2 h5), mul_nonneg (sub_nonneg.2 h3) h1.le,
      mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 h5).le]

/-! ### Equilibrium -/

/-- The strategy `(β(x_2), β(x_2))` in the discriminatory auction, with
`β = discriminatoryBid D`. -/
noncomputable def discriminatoryStrategy (D : ValueDist) (t : valueSet ω 2) : BidVec 2 :=
  ⟨fun _ => discriminatoryBid D (t.1 1), fun _ _ _ => le_rfl, fun _ =>
    (discriminatoryBid_mem D (t.2.2 1).1).1⟩

theorem measurable_discriminatoryStrategy (D : ValueDist) :
    Measurable (discriminatoryStrategy (ω := ω) D) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ =>
    (discriminatoryBid_continuous D).measurable.comp measurable_secondValue)

variable {μ : Measure (valueSet ω 2)} [IsProbabilityMeasure μ]

/-- The payoff in the discriminatory auction from any bids `a` that win a second unit exactly
against the rivals with `y_2 < z`: `x_1 - a_1 + F_2(z) (x_2 - a_2)`. -/
theorem discriminatory_interim (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2}
    (hβ : Measurable β) (i : Fin 2) (t : valueSet ω 2) (a : BidVec 2) {z : ℝ}
    (hz : z ∈ Set.Icc 0 ω)
    (he : ∀ᵐ y ∂μ, extraUnit (a.1 1) ((β y).1 1) = if y.1 1 < z then 1 else 0) :
    ∫ y, discriminatoryPay a ((β y).1 1) ∂μ = a.1 0 + D.F z * a.1 1 ∧
      (twoBidGame discriminatoryPay μ).interim (fun _ => β) i t a =
        t.1 0 - a.1 0 + D.F z * (t.1 1 - a.1 1) := by
  obtain ⟨h1, h2⟩ := twoBid_interim_at h isPricing_discriminatory hβ i t a hz
    (q := fun _ => a.1 0 + a.1 1) (c := a.1 0) aestronglyMeasurable_const
    (C := |a.1 0 + a.1 1|) (fun _ _ => le_rfl) he (by
      filter_upwards [he] with y hy
      rw [discriminatoryPay, hy]
      split_ifs <;> ring)
  rw [intervalIntegral.integral_const_mul, ← D.F_eq_integral] at h1 h2
  constructor
  · rw [h1]
    ring
  · rw [h2]
    ring

omit [IsProbabilityMeasure μ] in
/-- **p. 209** (Krishna): "it cannot be optimal to bid in a way that `b_1 > b_2`". Whatever the bids
of the rival, lowering the first bid `b_1 > b_2` to any number in `[b_2, b_1)` raises the payoff by
the difference; in particular to `b_1 - ε`, and flat demand `(b_2, b_2)` is best. -/
theorem claim_14_flat_demand (b : Fin 2 → BidVec 2) (i : Fin 2) (t : valueSet ω 2) {a a' : BidVec 2}
    (h : a'.1 1 = a.1 1) :
    (twoBidForm discriminatoryPay).payoff (Function.update b i a') i (threeValue t).1 =
      (twoBidForm discriminatoryPay).payoff (Function.update b i a) i (threeValue t).1 +
        (a.1 0 - a'.1 0) := by
  have hi : i + 1 ≠ i := by revert i; decide
  rw [twoBid_payoff, twoBid_payoff]
  simp only [Function.update_self, Function.update_of_ne hi, discriminatoryPay, h]
  ring

/-- **p. 209** (Krishna): "in any equilibrium of the discriminatory auction bidders always submit
flat demand functions"; this holds for every equilibrium, symmetric or not, and every type. -/
theorem claim_14_flat_equilibrium {β : Fin 2 → valueSet ω 2 → BidVec 2}
    (hβ : ∀ i, Measurable (β i)) (heq : (twoBidGame discriminatoryPay μ).IsBNE β) (i : Fin 2)
    (t : valueSet ω 2) : (β i t).1 0 = (β i t).1 1 := by
  have hi : i + 1 ≠ i := by revert i; decide
  set a : BidVec 2 := β i t with ha
  set a' : BidVec 2 := ⟨fun _ => a.1 1, fun _ _ _ => le_rfl, fun _ => a.2.2 1⟩ with ha'
  refine le_antisymm ?_ (a.2.1 (by decide))
  have h1 := heq i t a'
  have hpm : ∀ a : BidVec 2, (twoBidGame discriminatoryPay μ).interim β i t a =
      ∫ x, (t.1 0 + extraUnit (a.1 1) ((β (i + 1) (x (i + 1))).1 1) * t.1 1 -
        discriminatoryPay a ((β (i + 1) (x (i + 1))).1 1)) ∂(Measure.pi fun _ : Fin 2 => μ) ∧
      Integrable (fun x : Fin 2 → valueSet ω 2 =>
        t.1 0 + extraUnit (a.1 1) ((β (i + 1) (x (i + 1))).1 1) * t.1 1 -
        discriminatoryPay a ((β (i + 1) (x (i + 1))).1 1)) (Measure.pi fun _ : Fin 2 => μ) :=
    fun a => by
      have hc : Measurable fun x : Fin 2 → valueSet ω 2 => (β (i + 1) (x (i + 1))).1 1 :=
        (measurable_pi_apply 1).comp (measurable_subtype_coe.comp
          ((hβ (i + 1)).comp (measurable_pi_apply (i + 1))))
      have hm : Measurable fun x : Fin 2 → valueSet ω 2 => (twoBidForm discriminatoryPay).payoff
          (Function.update (playAt β x) i a) i (threeValue (x i)).1 := by
        simp only [twoBid_payoff, Function.update_self, Function.update_of_ne hi]
        exact ((measurable_firstValue.comp (measurable_pi_apply i)).add
          (((measurable_extraUnit _).comp hc).mul
            (measurable_secondValue.comp (measurable_pi_apply i)))).sub
              ((isPricing_discriminatory.meas a).comp hc)
      constructor
      · refine (IncompleteGame.interim_indep (fun _ : Fin 2 => μ)
          (fun i b x => (twoBidForm discriminatoryPay).payoff b i (threeValue (x i)).1) β i t a
            hm).trans ?_
        simp only [twoBid_payoff, Function.update_self, Function.update_of_ne hi]
        rfl
      · refine Integrable.of_bound ((((measurable_extraUnit _).comp hc).mul_const _).const_add _
          |>.sub ((isPricing_discriminatory.meas a).comp hc)).aestronglyMeasurable
            (t.1 0 + t.1 1 + 2 * a.1 0) (Filter.Eventually.of_forall fun x => ?_)
        have h2 := extraUnit_mem (a.1 1) ((β (i + 1) (x (i + 1))).1 1)
        have h3 := isPricing_discriminatory.bound a _ ((β (i + 1) (x (i + 1))).2.2 1)
        have h4 := (t.2.2 0).1
        have h5 := (t.2.2 1).1
        have h6 := mul_nonneg h2.1 h5
        have h7 := mul_le_of_le_one_left h5 h2.2
        exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [(hpm a').1, (hpm a).1] at h1
  have h2 : ∀ c, t.1 0 + extraUnit (a'.1 1) c * t.1 1 - discriminatoryPay a' c =
      (t.1 0 + extraUnit (a.1 1) c * t.1 1 - discriminatoryPay a c) + (a.1 0 - a.1 1) := fun c => by
    simp only [discriminatoryPay, ha']
    ring
  simp only [h2] at h1
  rw [integral_add (hpm a).2 (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  linarith

/-- **p. 210** (Krishna): "the argument that this constitutes an equilibrium is straightforward."
Bidding `(β(x_2), β(x_2))` is a symmetric equilibrium of the discriminatory auction. Every type may
deviate to every bid vector. -/
theorem claim_14_discriminatory_equilibrium (h : IsSecondUnitLaw μ D) :
    (twoBidGame discriminatoryPay μ).IsBNE fun _ => discriminatoryStrategy D := by
  have hω := h.top
  have hm := measurable_discriminatoryStrategy (ω := ω) D
  refine twoBid_isBNE (D := D) (fun i t a => ?_) fun i t => ?_
  · obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h (discriminatoryBid_strictMonoOn hω)
      (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
    refine ⟨z, ?_⟩
    rw [(discriminatory_interim h hm i t a hz (by
      filter_upwards [hae] with y hy
      change extraUnit (a.1 1) (discriminatoryBid D (y.1 1)) = _
      rw [extraUnit_of_ne hy.2]
      simp only [hy.1])).2, ← discriminatoryBid_mul]
    have h1 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    have h2 := mul_le_mul_of_nonneg_left hza (D.F_nonneg z)
    linarith
  · rw [(discriminatory_interim h hm i t _ (t.2.2 1) (twoBid_efficient h
      (discriminatoryBid_strictMonoOn hω) (fun _ => rfl) t).1).2, ← discriminatoryBid_mul]
    change t.1 0 - discriminatoryBid D (t.1 1) + D.F (t.1 1) *
      (t.1 1 - discriminatoryBid D (t.1 1)) = _
    ring

/-! ### Payments and uniqueness -/

/-- **Equation (14.12)** (Krishna, p. 210): if all types bid `(g(x_2), g(x_2))`, with a strictly
increasing function `g`, the expected payment of a bidder with the values `(x_1, x_2)` in the
discriminatory auction is `g(x_2) + F_2(x_2) g(x_2)`. -/
theorem equation_14_12 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω))
    (hβg : ∀ t, (β t).1 0 = g (t.1 1) ∧ (β t).1 1 = g (t.1 1)) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      g (t.1 1) + D.F (t.1 1) * g (t.1 1) := by
  rw [twoBid_expPay isPricing_discriminatory hβ, (discriminatory_interim h hβ i t (β t) (t.2.2 1)
    (twoBid_efficient h hg (fun t => (hβg t).2) t).1).1, (hβg t).1, (hβg t).2]

/-- **Equation (14.11)** (Krishna, p. 210): in every symmetric equilibrium of the discriminatory
auction in which the second bids are given by a strictly increasing function of `x_2`, the expected
payment is that in the Vickrey auction, by revenue equivalence. -/
theorem equation_14_11 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame discriminatoryPay μ).IsBNE fun _ => β) (i : Fin 2) (t : valueSet ω 2) :
    (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i (β t) =
      lowMean D (t.1 1) := by
  have hω := h.pos
  have h1 := twoBid_equivalence h isPricing_vickrey isPricing_discriminatory measurable_valueBid hβ
    (g := fun y => y) (fun _ _ _ _ h => h) hg (fun _ => rfl) hβg claim_14_vickrey_equilibrium heq
    (t₀ := zeroType hω.le) rfl t
  rw [← twoBid_expPay isPricing_discriminatory hβ i, ← twoBid_expPay isPricing_discriminatory hβ i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i,
    ← twoBid_expPay isPricing_vickrey measurable_valueBid i, equation_14_6 h, equation_14_6 h] at h1
  -- the type `(0, 0)` pays nothing
  have h2 : (twoBidForm discriminatoryPay).expPay (fun _ => μ) (fun _ => β) i
      (β (zeroType hω.le)) = 0 := by
    refine le_antisymm ?_ ?_
    · have h3 := heq i (zeroType hω.le) zeroBid
      rw [twoBid_interim isPricing_discriminatory hβ,
        twoBid_interim isPricing_discriminatory hβ] at h3
      have h4 : ∀ y, (zeroType hω.le).1 0 + extraUnit (zeroBid.1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - discriminatoryPay zeroBid ((β y).1 1) = 0 := fun y => by
        simp [zeroType, discriminatoryPay, zeroBid]
      simp only [h4, integral_zero] at h3
      have h5 : ∀ y, (zeroType hω.le).1 0 + extraUnit ((β (zeroType hω.le)).1 1) ((β y).1 1) *
          (zeroType hω.le).1 1 - discriminatoryPay (β (zeroType hω.le)) ((β y).1 1) =
            -discriminatoryPay (β (zeroType hω.le)) ((β y).1 1) := fun y => by simp [zeroType]
      simp only [h5, integral_neg] at h3
      rw [twoBid_expPay isPricing_discriminatory hβ]
      linarith
    · rw [twoBid_expPay isPricing_discriminatory hβ]
      exact integral_nonneg fun y => (isPricing_discriminatory.bound _ _ ((β y).2.2 1)).1
  have h3 : lowMean D ((zeroType hω.le).1 1) = 0 := intervalIntegral.integral_same
  rw [h2, h3] at h1
  linarith

/-- **Equation (14.13)** (Krishna, p. 210): in every symmetric equilibrium of the discriminatory
auction in which the second bids are given by a strictly increasing function `g` of `x_2`, all types
bid `(β(x_2), β(x_2))` with `β(z) = (1 / (1 + F_2(z))) ∫₀ᶻ y f_2(y) dy`. No regularity of `g` is
assumed. -/
theorem equation_14_13 (h : IsSecondUnitLaw μ D) {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 ω)) (hβg : ∀ t, (β t).1 1 = g (t.1 1))
    (heq : (twoBidGame discriminatoryPay μ).IsBNE fun _ => β) :
    (∀ z ∈ Set.Icc 0 ω, g z = 1 / (1 + D.F z) * ∫ y in (0 : ℝ)..z, y * D.f y) ∧
      β = discriminatoryStrategy D := by
  have h0 : ∀ t, (β t).1 0 = g (t.1 1) := fun t =>
    (claim_14_flat_equilibrium (fun _ => hβ) heq 0 t).trans (hβg t)
  have h1 : ∀ z ∈ Set.Icc 0 ω, g z = discriminatoryBid D z := fun z hz => by
    set t : valueSet ω 2 := ⟨fun _ => z, fun _ _ _ => le_rfl, fun _ => hz⟩
    have h2 := equation_14_11 h hβ hg hβg heq 0 t
    rw [equation_14_12 h hβ hg (fun t => ⟨h0 t, hβg t⟩) 0 t, ← discriminatoryBid_mul] at h2
    have h3 : (1 + D.F z) * g z = (1 + D.F z) * discriminatoryBid D z := by
      linarith [show g z + D.F z * g z = _ from h2]
    exact mul_left_cancel₀ (one_add_F_pos D z).ne' h3
  refine ⟨h1, funext fun t => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
  · rw [h0, h1 _ (t.2.2 1)]
    rfl
  · rw [hβg, h1 _ (t.2.2 1)]
    rfl

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The equilibria in the auctions of Chapter 12

Krishna, *Auction Theory*, §14.2 (pp. 206-210), in the sealed-bid auctions of Chapter 12 for `K = 3`
units, in which bid vectors have three components. A bidder may now bid a positive amount for the
third unit, and a first bid of `0` can be tied with the rival's bid `0` for the third unit.

* `claim_14_efficient`: giving the second unit to the bidder with the higher value for it is
  efficient.
* `claim_14_uniform_threeBids`: `(x_1, β(x_2), 0)` is an equilibrium in undominated strategies of
  the uniform-price auction, for all types and against all bid vectors.
* `claim_14_vickrey_threeBids`: truthful bidding is an equilibrium in dominant strategies.
* `claim_14_discriminatory_threeBids`: `(β(x_2), β(x_2), 0)` is optimal in the discriminatory
  auction for all types with `x_2 > 0`, against all bid vectors.
* `claim_14_discriminatory_threeBids_printed_false`: a type `(x_1, 0)` with `x_1 > 0` has no best
  reply there. So the claim of p. 206 that each bidder is assured of a unit needs positive bids, or
  auctions in which only two bids are submitted.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ω : ℝ}

/-- `x_1 + ⋯ + x_n` for the marginal values `(x_1, x_2, 0)`. -/
theorem totalValue_three (t : valueSet ω 2) : totalValue (threeValue t).1 0 = 0 ∧
    totalValue (threeValue t).1 1 = t.1 0 ∧ totalValue (threeValue t).1 2 = t.1 0 + t.1 1 ∧
      totalValue (threeValue t).1 3 = t.1 0 + t.1 1 := by
  simp [totalValue, threeValue, Fin.sum_univ_three]

/-- **pp. 206-208** (Krishna): if every bidder gets one unit, it is efficient to give the third
unit to the bidder with the higher value for a second unit. -/
theorem claim_14_efficient (t : Fin 2 → valueSet ω 2) (i : Fin 2)
    (h : (t (i + 1)).1 1 ≤ (t i).1 1) :
    IsEfficientAlloc (fun j => (threeValue (t j)).1) fun j => (extraAlloc i j : ℕ) := by
  have h0 := totalValue_three (t 0)
  have h1 := totalValue_three (t 1)
  have a0 := (t 0).2.2 0
  have a1 := (t 0).2.2 1
  have b0 := (t 1).2.2 0
  have b1 := (t 1).2.2 1
  have a2 : (t 0).1 1 ≤ (t 0).1 0 := (t 0).2.1 (by decide)
  have b2 : (t 1).1 1 ≤ (t 1).1 0 := (t 1).2.1 (by decide)
  refine ⟨(by decide : ∀ i, ∑ j, (extraAlloc i j : ℕ) = 3) i, fun q hq => ?_⟩
  rw [Fin.sum_univ_two] at hq
  rw [allocWelfare, allocWelfare, Fin.sum_univ_two, Fin.sum_univ_two]
  have hi : totalValue (threeValue (t 0)).1 (extraAlloc i 0) +
      totalValue (threeValue (t 1)).1 (extraAlloc i 1) = (t 0).1 0 + (t 1).1 0 + (t i).1 1 := by
    fin_cases i
    · change totalValue _ 2 + totalValue _ 1 = _
      rw [h0.2.2.1, h1.2.1]
      change _ = _ + _ + (t 0).1 1
      ring
    · change totalValue _ 1 + totalValue _ 2 = _
      rw [h0.2.1, h1.2.2.1]
      change _ = _ + _ + (t 1).1 1
      ring
  rw [hi]
  have hmax : (t 0).1 1 ≤ (t i).1 1 ∧ (t 1).1 1 ≤ (t i).1 1 := by
    fin_cases i
    exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]
  have hq0 : q 0 ≤ 3 := by omega
  have hq1 : q 1 ≤ 3 := by omega
  generalize q 0 = m at *
  generalize q 1 = n at *
  interval_cases m <;> interval_cases n <;>
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2] <;>
    linarith

/-! ### The uniform-price auction -/

variable {D : ValueDist} {μ : Measure (valueSet ω 2)}

/-- The strategy `(x_1, β(x_2), 0)`. -/
noncomputable def uniformThree (hω : D.ω = (ω : EReal)) (t : valueSet ω 2) : BidVec 3 :=
  padBid (uniformStrategy hω t)

theorem measurable_padBid : Measurable padBid := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  have h : ∀ k : Fin 2, Measurable fun a : BidVec 2 => a.1 k := fun k =>
    (measurable_pi_apply k).comp measurable_subtype_coe
  fin_cases k
  exacts [h 0, h 1, measurable_const]

/-- **p. 209** (Krishna): "a symmetric equilibrium bidding strategy in the uniform-price auction is
`β^U(x_1, x_2) = (x_1, β(x_2))`". In the uniform-price auction of Chapter 12 for three units, the
strategy `(x_1, β(x_2), 0)` is a symmetric equilibrium, for all types and against all vectors of
three bids, and it is undominated. -/
theorem claim_14_uniform_threeBids (h : IsSecondUnitLaw μ D) :
    ((uniformPrice (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsUndominatedEq fun _ => uniformThree h.top := by
  have := h.prob
  have hω := h.top
  have hω0 := h.pos
  have hne : Nonempty (valueSet ω 2) := nonempty_of_isProbabilityMeasure μ
  have hle : ∀ t k, (uniformThree hω t).1 k ≤ (threeValue t).1 k := fun t =>
    Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2
      ⟨(uniformBid_mem hω (t.2.2 1)).2, le_rfl⟩⟩
  have hvω : ∀ t k, (threeValue (ω := ω) t).1 k ≤ ω := fun t =>
    Fin.forall_fin_succ.2 ⟨(t.2.2 0).2, Fin.forall_fin_two.2 ⟨(t.2.2 1).2, hω0.le⟩⟩
  have hm : Measurable (uniformThree (ω := ω) hω) :=
    measurable_padBid.comp (measurable_uniformStrategy hω)
  have hmr : ∀ l : Fin 3, Measurable fun y => (uniformThree (ω := ω) hω y).1 (Fin.rev l) :=
    fun l => (measurable_pi_apply _).comp (measurable_subtype_coe.comp hm)
  have hmp := fun l => measurable_prevRival hm l
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn μ
    measurable_threeValue hm (fun t k => (hle t k).trans (hvω t k)) Set.univ (fun t _ => hle t)
      fun t _ l b hb => ?_), fun i => ?_⟩
  · fin_cases l
    · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (uniformThree hω y).2.2 _)
        (prevRival_nonneg _ _) (t.2.2 0).1 hb
    · -- the second unit
      have hmono := uniformBid_strictMonoOn hω
      have hq := aestronglyMeasurable_of_monotoneOn hω
        (g := fun y => 2 * uniformBid D y) fun x hx y hy hxy =>
          mul_le_mul_of_nonneg_left (uniformBid_monotone hω hxy) (by norm_num)
      have hq' : AEStronglyMeasurable (fun y => t.1 1 - 2 * uniformBid D y) D.law :=
        aestronglyMeasurable_const.sub hq
      have hC : ∀ y ∈ Set.Icc 0 ω, |t.1 1 - 2 * uniformBid D y| ≤ 3 * ω := fun y hy => by
        have h1 := (uniformBid_mem hω hy).1
        have h2 := t.2.2 1
        exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1], by linarith [h1.1, h1.2, h2.2]⟩
      have hF : ∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, (t.1 1 - 2 * uniformBid D y) * D.f y =
          D.F z * t.1 1 - ∫ y in (0 : ℝ)..z, 2 * uniformBid D y * D.f y := fun z hz => by
        have h1 : IntervalIntegrable (fun y => 2 * uniformBid D y * D.f y) volume 0 z := by
          simpa only [mul_assoc] using (integrable_uniformBid hω hz).1.const_mul 2
        have h2 : IntervalIntegrable (fun y => t.1 1 * D.f y) volume 0 z :=
          D.f_int.intervalIntegrable.const_mul _
        rw [D.F_eq_integral, mul_comm, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub h2 h1]
        exact intervalIntegral.integral_congr fun y _ => by ring
      -- the contribution of a bid that defeats the values below `z`
      have key : ∀ b, 0 ≤ b → ∀ z ∈ Set.Icc 0 ω, (uniformBid D z = b ∨ z = ω) →
          (∀ᵐ y : valueSet ω 2 ∂μ, (uniformBid D (y.1 1) < b ↔ y.1 1 < z) ∧
            uniformBid D (y.1 1) ≠ b) →
          ∫ y, unitSurplus 1 (t.1 1) b (uniformBid D (y.1 1)) 0 ∂μ =
            D.F z * t.1 1 - lowMean D z := fun b hb z hz hza hae => by
        have h1 : ∀ᵐ y : valueSet ω 2 ∂μ, unitSurplus 1 (t.1 1) b (uniformBid D (y.1 1)) 0 =
            if y.1 1 < z then t.1 1 - 2 * uniformBid D (y.1 1) else -b := by
          filter_upwards [hae] with y hy
          rw [unitSurplus, sub_zero, max_eq_left hb]
          simp only [hy.1]
          split_ifs <;> push_cast <;> ring
        have h2 : (1 - D.F z) * -b = -((1 - D.F z) * uniformBid D z) := by
          rcases hza with h3 | h3
          · rw [h3]; ring
          · rw [h3, tail_zero hω le_rfl]; ring
        rw [integral_congr_ae h1, secondUnit_integral h hz
          (g := fun y => t.1 1 - 2 * uniformBid D y) hq' hC, hF z hz, h2, lowMean,
          uniformBid_equation hω hz]
        ring
      have hown := key (uniformBid D (t.1 1)) (uniformBid_nonneg hω _) (t.1 1) (t.2.2 1)
        (Or.inl rfl) (by
          filter_upwards [h.ae_mem (t.1 1)] with y hy
          exact ⟨hmono.lt_iff_lt (y.2.2 1) (t.2.2 1),
            fun he => hy.2 (hmono.injOn (y.2.2 1) (t.2.2 1) he)⟩)
      obtain ⟨z, hz, hza, -, hae⟩ := exists_cutoff h hmono
        (uniformBid_continuousOn hω) uniformBid_zero hb
      have h1 : μ.real {y | uniformBid D (y.1 1) = b} = 0 := by
        have h2 : μ {y | uniformBid D (y.1 1) = b} = 0 :=
          measure_eq_zero_iff_ae_notMem.2 (hae.mono fun y hy he => hy.2 he)
        rw [measureReal_def, h2, ENNReal.toReal_zero]
      have h2 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1)
        (fun y => (uniformThree hω y).2.2 _) (prevRival_nonneg _ _) ((1 : Fin 3) : ℕ)
          (t.1 1) hb h1
      refine le_of_eq_of_le (h2.trans (key b hb z hz hza hae)) ?_
      refine le_of_le_of_eq (lowMean_optimal D (t.1 1) z) hown.symm
    · -- the third unit
      have h3 : ∫ y, unitSurplus ((2 : Fin 3) : ℕ) ((threeValue t).1 2) ((uniformThree hω t).1 2)
          ((uniformThree hω y).1 (Fin.rev 2)) (prevRival (uniformThree hω) 2 y) ∂μ = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        exact unitSurplus_zero ((uniformThree hω y).2.2 _) (prevRival_nonneg _ _ _)
      refine le_of_le_of_eq ?_ h3.symm
      change μ.real {y | y.1 0 < b} * (0 - b) + μ.real {y | y.1 0 = b} * max (0 - b) 0 +
        (((2 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z}) -
          ((2 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, μ.real {y | uniformBid D (y.1 1) ≤ z}) ≤ 0
      have hG : ∀ Y : valueSet ω 2 → ℝ, Monotone fun z => μ.real {y | Y y ≤ z} := fun Y z z' hz =>
        measureReal_mono fun w hw => le_trans hw hz
      have h4 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤ b * μ.real {y | y.1 0 < b} := by
        have h5 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤
            ∫ _z in (0 : ℝ)..b, μ.real {y | y.1 0 < b} := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hb (hG _).intervalIntegrable
            intervalIntegrable_const fun z hz => ?_
          exact measureReal_mono fun w hw => lt_of_le_of_lt hw hz.2
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h5
      have h5 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤
          ∫ z in (0 : ℝ)..b, μ.real {y | uniformBid D (y.1 1) ≤ z} := by
        refine intervalIntegral.integral_mono_on hb (hG _).intervalIntegrable
          (hG _).intervalIntegrable fun z _ => measureReal_mono fun y hy => ?_
        exact ((uniformBid_mem hω (y.2.2 1)).2.trans (y.2.1 (by decide : (0 : Fin 2) ≤ 1))).trans hy
      rw [max_eq_right (by linarith : 0 - b ≤ 0)]
      push_cast
      linarith
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact claim_13_undominated_of_le i (threeValue t) (uniformThree hω t) (fun k hk => by
      obtain rfl : k = 0 := Fin.ext hk
      rfl) (hle t)

/-- **p. 207** (Krishna): in the Vickrey auction of Chapter 12 for three units, truthful bidding is
an equilibrium in weakly dominant strategies. -/
theorem claim_14_vickrey_threeBids (h : IsSecondUnitLaw μ D) :
    ((vickrey (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsDominantEq fun _ => threeValue :=
  proposition_13_1 _ _

/-! ### The discriminatory auction -/

/-- The strategy `(β(x_2), β(x_2), 0)`. -/
noncomputable def discriminatoryThree (D : ValueDist) (t : valueSet ω 2) : BidVec 3 :=
  padBid (discriminatoryStrategy D t)

/-- The payoff in the discriminatory auction against the bids `(c, c, 0)`, `c > 0`: the first unit
is won for sure if `a_1 > 0`, but not if `a = 0`; the second one is won if and only if `a_2 > c`;
and a positive bid for the third unit is useless. -/
theorem discriminatory_threePayoff (a : BidVec 3) {c : ℝ} (hc : 0 < c) (i : Fin 2)
    (t : valueSet ω 2) (hne : c ≠ a.1 1) :
    let P := (discriminatory (Fin 2) 3).payoff
      (bidsWith (fun _ => padBid ⟨fun _ => c, fun _ _ _ => le_rfl, fun _ => hc.le⟩) i a) i
        (totalValue (threeValue t).1)
    (0 < a.1 0 → P ≤ t.1 0 - a.1 0 + (if c < a.1 1 then t.1 1 - a.1 1 else 0) ∧
      (a.1 2 = 0 → P = t.1 0 - a.1 0 + (if c < a.1 1 then t.1 1 - a.1 1 else 0))) ∧
    (a.1 0 = 0 → P ≤ t.1 0 ∧ (0 < t.1 0 → P < t.1 0)) := by
  intro P
  set C : BidVec 3 := padBid ⟨fun _ => c, fun _ _ _ => le_rfl, fun _ => hc.le⟩ with hC
  set b : Fin 2 → BidVec 3 := Function.update (fun _ => C) i a with hb
  have hi : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hbi : b i = a := by simp [hb]
  have hbj : b (i + 1) = C := by simp [hb]
  have hcomp : ∀ k, competing (fun j => (b j).1) i k = C.1 k := fun k => by
    rw [competing_of_two (fun j => (b j).2.1) (hi i).1 (hi i).2, hbj]
  set w := (ofFormat (discriminatory (Fin 2) 3)).winProb b i with hw
  have hw01 := fun k => (ofFormat (discriminatory (Fin 2) 3)).winProb_mem b i k
  have hP : P = w 0 * (t.1 0 - a.1 0) + w 1 * (t.1 1 - a.1 1) + w 2 * (0 - a.1 2) := by
    have h1 := ofFormat_payoff (discriminatory (Fin 2) 3) b i (threeValue t).1
    have h2 := tieAverage_totalValue (discriminatory (Fin 2) 3) b i (b i).1
    have h3 : (ofFormat (discriminatory (Fin 2) 3)).pay b i =
        tieAverage (fun j => (b j).1) fun S => totalValue (b i).1 (units S i) := rfl
    rw [AuctionForm.payoff_eq, h3, h2, hbi, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_three] at h1
    refine h1.symm.trans ?_
    change w 0 * t.1 0 + w 1 * t.1 1 + w 2 * 0 - (w 0 * a.1 0 + w 1 * a.1 1 + w 2 * a.1 2) = _
    ring
  have hw1 : w 1 = if c < a.1 1 then 1 else 0 := by
    have h1 := ofFormat_winProb_eq (discriminatory (Fin 2) 3) b i 1 (by
      rw [hcomp, hbi]; exact hne)
    rw [hcomp, hbi] at h1
    exact h1
  have ha1 := a.2.2 1
  have ha2 := a.2.2 2
  have ha01 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have ha12 : a.1 2 ≤ a.1 1 := a.2.1 (by decide)
  have hw2 : 0 ≤ w 2 * a.1 2 := mul_nonneg (hw01 2).1 ha2
  have h01 : w 1 * (t.1 1 - a.1 1) = if c < a.1 1 then t.1 1 - a.1 1 else 0 := by
    rw [hw1]
    split_ifs <;> ring
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hw0 : w 0 = 1 := by
      have h1 := ofFormat_winProb_eq (discriminatory (Fin 2) 3) b i 0 (by
        rw [hcomp, hbi]; exact h0.ne)
      rw [hcomp, hbi] at h1
      exact h1.trans (ite_eq_left h0)
    rw [hP, h01, hw0]
    refine ⟨by linarith, fun h2 => ?_⟩
    rw [h2]
    ring
  · have h1 : a.1 1 = 0 := le_antisymm (ha01.trans_eq h0) ha1
    have h2 : a.1 2 = 0 := le_antisymm (ha12.trans_eq h1) ha2
    have h3 : P = w 0 * t.1 0 := by
      rw [hP, h01, ite_eq_right (by rw [h1]; exact not_lt.2 hc.le), h0, h2]
      ring
    rw [h3]
    refine ⟨mul_le_of_le_one_left (t.2.2 0).1 (hw01 0).2, fun hx => ?_⟩
    refine mul_lt_of_lt_one_left hx ?_
    -- all three units may go to the rival
    set S₀ : Finset (Fin 2 × Fin 3) := Finset.univ.filter fun s => s.1 = i + 1 with hS₀
    have hS : IsWinning (fun j => (b j).1) S₀ := by
      refine ⟨by rw [hS₀]; exact (by decide : ∀ i : Fin 2,
        (Finset.univ.filter fun s : Fin 2 × Fin 3 => s.1 = i + 1).card = 3) i,
          fun s hs u hu => ?_⟩
      have h4 : u.1 = i := ((hi i).2 u.1).resolve_right fun h => hu (by simp [hS₀, h])
      have h5 : (b u.1).1 u.2 = 0 := by
        rw [h4, hbi]
        refine le_antisymm ?_ (a.2.2 _)
        exact (a.2.1 (Fin.zero_le u.2)).trans_eq h0
      change (b u.1).1 u.2 ≤ _
      rw [h5]
      exact (b s.1).2.2 _
    have hu : units S₀ i = 0 := by
      rw [units, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hsi
      have h6 : s.1 = i + 1 := by simpa [hS₀] using hs
      exact (hi i).1 (h6.symm.trans hsi)
    have h4 : w 0 = tieAverage (fun j => (b j).1) fun S =>
        if ((0 : Fin 3) : ℕ) < units S i then 1 else 0 := ofFormat_winProb _ _ _ _
    rw [h4, tieAverage, inv_mul_lt_one₀ (card_winningSets_pos _)]
    have h5 : ((winningSets fun j => (b j).1).card : ℝ) =
        ∑ _S ∈ winningSets fun j => (b j).1, (1 : ℝ) := by simp
    rw [h5]
    refine Finset.sum_lt_sum (fun S _ => by split_ifs <;> norm_num)
      ⟨S₀, mem_winningSets.2 hS, ?_⟩
    rw [hu]
    norm_num

theorem measurable_discriminatoryThree (D : ValueDist) :
    Measurable (discriminatoryThree (ω := ω) D) :=
  measurable_padBid.comp (measurable_discriminatoryStrategy D)

/-- The expected payoff in the discriminatory auction of Chapter 12 as an integral over the signal
of the rival. -/
theorem discriminatoryThree_interim (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 3) : ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t a =
        ∫ y, (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ∂μ ∧
      Integrable (fun y => (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1)) μ := by
  have := h.prob
  have hm := measurable_discriminatoryThree (ω := ω) D
  refine ⟨twoBidder_interim discriminatory_isMeasurable μ measurable_threeValue hm i t a, ?_⟩
  have h1 := discriminatory_isMeasurable.payoff (ι := Fin 2) (K := 3) i
    (measurable_pi_iff.2 fun j => ?_ : Measurable fun y : valueSet ω 2 =>
      bidsWith (fun _ => discriminatoryThree D y) i a)
    (v := fun _ => totalValue (threeValue t).1) fun n => measurable_const
  · refine Integrable.of_bound h1.aestronglyMeasurable (∑ k, ((threeValue t).1 k + a.1 k))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [discriminatory_payoff_eq, bidsWith_self, Real.norm_eq_abs]
    refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)
    have h2 := (threeValue t).2.2 k
    have h3 := a.2.2 k
    split_ifs
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [abs_zero]
      linarith
  · by_cases hj : j = i
    · subst hj
      simp only [bidsWith_self]
      exact measurable_const
    · simp only [bidsWith_of_ne _ hj]
      exact measurable_subtype_coe.comp hm

/-- The bids of the rival are `(c, c, 0)` with `c = β(y_2) > 0`, almost surely. -/
theorem discriminatoryThree_payoff (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 3) {z : ℝ} (hae : ∀ᵐ y : valueSet ω 2 ∂μ, (discriminatoryBid D (y.1 1) < a.1 1 ↔
      y.1 1 < z) ∧ discriminatoryBid D (y.1 1) ≠ a.1 1) :
    ∀ᵐ y ∂μ, (0 < a.1 0 →
        (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ≤
            t.1 0 - a.1 0 + (if y.1 1 < z then t.1 1 - a.1 1 else 0) ∧
        (a.1 2 = 0 → (discriminatory (Fin 2) 3).payoff
          (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1) =
            t.1 0 - a.1 0 + (if y.1 1 < z then t.1 1 - a.1 1 else 0))) ∧
      (a.1 0 = 0 →
        (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ≤ t.1 0 ∧
        (0 < t.1 0 → (discriminatory (Fin 2) 3).payoff
          (bidsWith (fun _ => discriminatoryThree D y) i a) i
            (totalValue (threeValue t).1) < t.1 0)) := by
  have hω := h.pos
  filter_upwards [hae, h.ae_mem 0] with y hy hy0
  have hc : 0 < discriminatoryBid D (y.1 1) := by
    rw [← discriminatoryBid_zero D]
    exact discriminatoryBid_strictMonoOn h.top ⟨le_rfl, hω.le⟩ (y.2.2 1) hy0.1.1
  have h1 := discriminatory_threePayoff a hc i t hy.2
  simp only [hy.1] at h1
  exact h1

/-- **p. 210** (Krishna): "a symmetric equilibrium in the discriminatory auction is
`β^D(x_1, x_2) = (β(x_2), β(x_2))`". In the discriminatory auction of Chapter 12 for three units,
the bid vector `(β(x_2), β(x_2), 0)` is optimal for every type with `x_2 > 0`, that is for almost
all types, against all vectors of three bids. -/
theorem claim_14_discriminatory_threeBids (h : IsSecondUnitLaw μ D) :
    ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsBNEOn (fun _ => {t | 0 < t.1 1}) fun _ => discriminatoryThree D := by
  have := h.prob
  have hω := h.pos
  have hmono := discriminatoryBid_strictMonoOn h.top
  intro i t ht a
  have ht0 : 0 < t.1 1 := ht
  -- integrals of the bounds
  have hint : ∀ (a₀ a₁ : ℝ), ∀ z ∈ Set.Icc 0 ω,
      Integrable (fun y : valueSet ω 2 => t.1 0 - a₀ + if y.1 1 < z then t.1 1 - a₁ else 0) μ ∧
      ∫ y : valueSet ω 2, (t.1 0 - a₀ + if y.1 1 < z then t.1 1 - a₁ else 0) ∂μ =
        t.1 0 - a₀ + D.F z * (t.1 1 - a₁) := fun a₀ a₁ z hz => by
    have h1 : Integrable (fun y : valueSet ω 2 => if y.1 1 < z then t.1 1 - a₁ else 0) μ := by
      refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_secondValue
        measurable_const) measurable_const measurable_const).aestronglyMeasurable |t.1 1 - a₁|
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    refine ⟨(integrable_const _).add h1, ?_⟩
    rw [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul,
      secondUnit_integral h hz (g := fun _ => t.1 1 - a₁) aestronglyMeasurable_const
        (fun _ _ => le_rfl), intervalIntegral.integral_const_mul, ← D.F_eq_integral]
    ring
  -- the payoff in equilibrium
  have hown : ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t (discriminatoryThree D t) =
        t.1 0 + (D.F (t.1 1) * t.1 1 - lowMean D (t.1 1)) := by
    have hpos : 0 < (discriminatoryThree D t).1 0 := by
      change 0 < discriminatoryBid D (t.1 1)
      rw [← discriminatoryBid_zero D]
      exact hmono ⟨le_rfl, hω.le⟩ (t.2.2 1) ht0
    have h1 := discriminatoryThree_payoff h i t (discriminatoryThree D t) (z := t.1 1) (by
      filter_upwards [h.ae_mem (t.1 1)] with y hy
      exact ⟨hmono.lt_iff_lt (y.2.2 1) (t.2.2 1),
        fun he => hy.2 (hmono.injOn (y.2.2 1) (t.2.2 1) he)⟩)
    rw [(discriminatoryThree_interim h i t _).1,
      integral_congr_ae (h1.mono fun y hy => (hy.1 hpos).2 rfl), (hint _ _ _ (t.2.2 1)).2,
      ← discriminatoryBid_mul]
    change t.1 0 - discriminatoryBid D (t.1 1) + D.F (t.1 1) *
      (t.1 1 - discriminatoryBid D (t.1 1)) = _
    ring
  obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h hmono
    (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
  have h1 := discriminatoryThree_payoff h i t a hae
  rw [hown, (discriminatoryThree_interim h i t a).1]
  rcases (a.2.2 0).eq_or_lt with h0 | h0
  · have h2 := integral_mono_ae (discriminatoryThree_interim h i t a).2 (integrable_const (t.1 0))
      (h1.mono fun y hy => (hy.2 h0.symm).1)
    rw [integral_const, probReal_univ, one_smul] at h2
    have h3 := lowMean_optimal D (t.1 1) 0
    have h4 : lowMean D 0 = 0 := intervalIntegral.integral_same
    rw [D.F_zero, h4, zero_mul, sub_zero] at h3
    linarith
  · have h2 := integral_mono_ae (discriminatoryThree_interim h i t a).2
      (hint (a.1 0) (a.1 1) z hz).1
      (h1.mono fun y hy => (hy.1 h0).1)
    rw [(hint _ _ z hz).2] at h2
    have h3 := lowMean_optimal D (t.1 1) z
    have h4 := discriminatoryBid_mul D z
    have h5 := mul_le_mul_of_nonneg_left hza (D.F_nonneg z)
    have h6 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    linarith

/-- **pp. 206 and 209-210** (Krishna), in the auctions of Chapter 12: "in any standard auction each
bidder is assured of winning at least one unit" fails for a bidder whose bids are all `0`, and
therefore `(β(x_2), β(x_2), 0)` is not optimal for the types `(x_1, 0)` with `x_1 > 0`, for which
`β(x_2) = 0`: they are tied with the bid `0` of the rival for the third unit. These types have no
best reply at all: they would like to bid the smallest positive number. The set of these types has
probability zero. -/
theorem claim_14_discriminatory_threeBids_printed_false (h : IsSecondUnitLaw μ D) (i : Fin 2)
    (t : valueSet ω 2) (ht : 0 < t.1 0) (ht1 : t.1 1 = 0) :
    let G := (discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue
    ∀ a : BidVec 3, ∃ a' : BidVec 3, G.interim (fun _ => discriminatoryThree D) i t a <
      G.interim (fun _ => discriminatoryThree D) i t a' := by
  intro G a
  have := h.prob
  have hω := h.pos
  have hmono := discriminatoryBid_strictMonoOn h.top
  -- every payoff is below `x_1`
  have hlt : G.interim (fun _ => discriminatoryThree D) i t a < t.1 0 := by
    obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h hmono
      (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
    have h1 := discriminatoryThree_payoff h i t a hae
    have h2 : ∀ᵐ y ∂μ, (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1) <
          t.1 0 := by
      filter_upwards [h1] with y hy
      rcases (a.2.2 0).eq_or_lt with h0 | h0
      · exact (hy.2 h0.symm).2 ht
      · refine (hy.1 h0).1.trans_lt ?_
        have h3 := a.2.2 1
        rw [ht1]
        split_ifs <;> linarith
    change (((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t a) < _
    obtain ⟨h3, h4⟩ := discriminatoryThree_interim h i t a
    rw [h3]
    have h5 : 0 < ∫ y, (t.1 0 - (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1)) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae (h2.mono fun y hy => (sub_pos.2 hy).le)
        ((integrable_const _).sub h4)]
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h6 := measure_eq_zero_iff_ae_notMem.1 h0
      obtain ⟨y, hy, hy'⟩ := (h6.and h2).exists
      exact hy (sub_pos.2 hy').ne'
    rw [integral_sub (integrable_const _) h4, integral_const, probReal_univ, one_smul] at h5
    linarith
  -- a small positive bid gives nearly `x_1`
  set δ := t.1 0 - G.interim (fun _ => discriminatoryThree D) i t a with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  set a' : BidVec 3 := ⟨![δ / 2, 0, 0], by
    refine ⟨Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨(half_pos hδ0).le, le_rfl⟩),
      Fin.forall_fin_succ.2 ⟨(half_pos hδ0).le, Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩⟩⟩⟩ with ha'
  refine ⟨a', ?_⟩
  have h1 := discriminatoryThree_payoff h i t a' (z := 0) (by
    filter_upwards [h.ae_mem 0] with y hy
    have h2 : 0 < discriminatoryBid D (y.1 1) := by
      rw [← discriminatoryBid_zero D]
      exact hmono ⟨le_rfl, hω.le⟩ (y.2.2 1) hy.1.1
    exact ⟨⟨fun h3 => absurd h3 (not_lt.2 h2.le), fun h3 => absurd h3 (not_lt.2 hy.1.1.le)⟩,
      h2.ne'⟩)
  have h2 : G.interim (fun _ => discriminatoryThree D) i t a' = t.1 0 - δ / 2 := by
    refine (discriminatoryThree_interim h i t a').1.trans ?_
    have h3 : ∀ᵐ y ∂μ, (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a') i (totalValue (threeValue t).1) =
          t.1 0 - δ / 2 := by
      filter_upwards [h1, h.ae_mem 0] with y hy hy0
      rw [(hy.1 (half_pos hδ0)).2 rfl, ite_eq_right (not_lt.2 hy0.1.1.le), add_zero]
      rfl
    rw [integral_congr_ae h3, integral_const, probReal_univ, one_smul]
  rw [h2]
  linarith

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 14.1

Krishna, *Auction Theory*, pp. 207-211: three units, two bidders, and values `(X_1, X_2)` that are
the higher and the lower one of two independent uniform draws from `[0, 1]`.

* `claim_14_same_revenue`: for every distribution of the values, the expected revenues of the three
  auctions are the same, namely `2 E[∫₀^{X_2} y f_2(y) dy]`.
* `example_14_1_uniformBid`, `example_14_1_uniform`: `β^U(z) = z²`.
* `example_14_1_discriminatoryBid`: `β^D(z) = (z² - (2/3) z³) / (1 + 2 z - z²)`.
* `example_14_1_payment`: `m(x) = x_2² - (2/3) x_2³` in all three auctions.
* `example_14_1_revenue`: the expected payment of each bidder is `1/10` and all three expected
  revenues are `1/5`.
* `example_14_1_lowest`, `example_14_1_vickrey_revenue`, `example_14_1_uniform_revenue`: the
  revenues are `E[Y]` and `3 E[Y²]`, where `Y` is the lowest of four independent uniform draws.
* `equation_14_10_printed_false`, `example_14_1_exAnte_printed_false`: two slips in the text.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Expected revenues for general distributions -/

variable {ω : ℝ} {μ : Measure (valueSet ω 2)} {D : ValueDist}

theorem measurable_extraUnit_pair : Measurable fun z : ℝ × ℝ => extraUnit z.1 z.2 :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
      measurable_const)

/-- The payments are measurable functions of all bids. -/
theorem measurable_pays {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β) :
    (Measurable fun z : valueSet ω 2 × ℝ => vickreyPay (β z.1) z.2) ∧
      (Measurable fun z : valueSet ω 2 × ℝ => uniformPay (β z.1) z.2) ∧
        Measurable fun z : valueSet ω 2 × ℝ => discriminatoryPay (β z.1) z.2 := by
  have hb : ∀ k, Measurable fun z : valueSet ω 2 × ℝ => (β z.1).1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp (hβ.comp measurable_fst))
  have he : Measurable fun z : valueSet ω 2 × ℝ => extraUnit ((β z.1).1 1) z.2 :=
    measurable_extraUnit_pair.comp ((hb 1).prodMk measurable_snd)
  exact ⟨he.mul measurable_snd, (he.const_add 1).mul ((hb 1).min measurable_snd),
    (hb 0).add (he.mul (hb 1))⟩

/-- If the expected payment of every type is `∫₀^{x_2} y f_2(y) dy`, the expected revenue is twice
the mean of this. -/
theorem revenue_of_payment [IsProbabilityMeasure μ] {p : BidVec 2 → ℝ → ℝ} (hp : IsPricing p)
    {β : valueSet ω 2 → BidVec 2} (hβ : Measurable β) {C : ℝ} (hC : ∀ t, (β t).1 0 ≤ C)
    (hpm : Measurable fun z : valueSet ω 2 × ℝ => p (β z.1) z.2)
    (hpay : ∀ t, (twoBidForm p).expPay (fun _ => μ) (fun _ => β) 0 (β t) = lowMean D (t.1 1)) :
    expRevenue (twoBidForm p) (fun _ => μ) (fun _ => β) = 2 * ∫ t, lowMean D (t.1 1) ∂μ := by
  rw [twoBid_revenue hp hβ hC hpm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    (twoBid_expPay hp hβ 0 (β t)).symm.trans (hpay t))

/-- **pp. 207-210** (Krishna): the equilibria of the three auctions have the same expected revenue,
twice the ex ante mean of (14.6). No distributional assumption is used except that `X_2` has a
density that is positive on `(0, ω)`. -/
theorem claim_14_same_revenue [IsProbabilityMeasure μ] (h : IsSecondUnitLaw μ D) :
    expRevenue (twoBidForm vickreyPay) (fun _ => μ) (fun _ => valueBid) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ ∧
      expRevenue (twoBidForm uniformPay) (fun _ => μ) (fun _ => uniformStrategy h.top) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ ∧
      expRevenue (twoBidForm discriminatoryPay) (fun _ => μ) (fun _ => discriminatoryStrategy D) =
        2 * ∫ t, lowMean D (t.1 1) ∂μ := by
  have hu := measurable_uniformStrategy (ω := ω) h.top
  have hd := measurable_discriminatoryStrategy (ω := ω) D
  have hv := measurable_valueBid (ω := ω) (K := 2)
  refine ⟨revenue_of_payment isPricing_vickrey hv (C := ω) (fun t => (t.2.2 0).2)
      (measurable_pays hv).1 fun t => equation_14_6 h 0 t,
    revenue_of_payment isPricing_uniform hu (C := ω) (fun t => (t.2.2 0).2)
      (measurable_pays hu).2.1 fun t => equation_14_7 h hu (uniformBid_strictMonoOn h.top)
        (fun _ => rfl) (claim_14_uniform_equilibrium h) 0 t,
    revenue_of_payment isPricing_discriminatory hd (C := ω) (fun t => ?_)
      (measurable_pays hd).2.2 fun t => equation_14_11 h hd (discriminatoryBid_strictMonoOn h.top)
        (fun _ => rfl) (claim_14_discriminatory_equilibrium h) 0 t⟩
  have h1 := (discriminatoryBid_mem D (t.2.2 1).1).2.2
  have h2 := t.2.2 1
  change discriminatoryBid D (t.1 1) ≤ ω
  linarith

/-! ### The equilibrium bids -/

/-- Integrals against the density `f_2(y) = 2 (1 - y)`. -/
theorem lowerUniform_integral (g : ℝ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..z, g y * lowerUniform.f y = ∫ y in (0 : ℝ)..z, g y * (2 * (1 - y)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1 hy
  rw [Set.uIoc_of_le hz.1] at hy
  rw [lowerUniform_f ⟨hy.1, lt_of_le_of_ne (hy.2.trans hz.2) hy1⟩]

/-- **Example 14.1** (Krishna, p. 209): "it may be verified that `β(z) = z²`". -/
theorem example_14_1_uniformBid {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    uniformBid lowerUniform z = z ^ 2 := by
  rcases hz.2.eq_or_lt with h | h
  · rw [h, uniformBid_of_ge lowerUniform_top le_rfl, one_pow]
  · refine (equation_14_9_unique lowerUniform_top (γ := fun z => z ^ 2) (by norm_num)
      (by fun_prop) (fun y hy => ?_) ⟨hz.1, h⟩).symm
    refine (hasDerivAt_pow 2 y).congr_deriv ?_
    have h1 : (1 - y) ≠ 0 := (sub_pos.2 hy.2).ne'
    rw [ValueDist.hazardRate, lowerUniform_f hy, lowerUniform_F ⟨hy.1.le, hy.2.le⟩,
      show 1 - (2 * y - y ^ 2) = (1 - y) ^ 2 by ring]
    field_simp
    norm_num
    ring

/-- **Example 14.1** (Krishna, p. 209): bidding `(x_1, x_2²)` is a symmetric equilibrium of the
uniform-price auction, for all types and against all bids. -/
theorem example_14_1_uniform :
    haveI : IsProbabilityMeasure (uniformValues 2) := (uniformValues_isValueLaw 2).2
    (twoBidGame uniformPay (uniformValues 2)).IsBNE
        (fun _ => uniformStrategy lowerUniform_top) ∧
      ∀ t : valueSet 1 2, (uniformStrategy lowerUniform_top t).1 = ![t.1 0, t.1 1 ^ 2] :=
  have := (uniformValues_isValueLaw 2).2
  ⟨claim_14_uniform_equilibrium lowerUniform_isSecondUnitLaw, fun t => by
    rw [← example_14_1_uniformBid (t.2.2 1)]
    rfl⟩

/-- **Example 14.1** (Krishna, p. 210): the expected payment is `m(x) = x_2² - (2/3) x_2³`. -/
theorem example_14_1_payment {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    lowMean lowerUniform z = z ^ 2 - 2 / 3 * z ^ 3 := by
  rw [lowMean, lowerUniform_integral (fun y => y) hz]
  have h1 : (fun y : ℝ => y * (2 * (1 - y))) = fun y => 2 * y - 2 * y ^ 2 := funext fun y => by ring
  rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num
  ring

/-- **Example 14.1** (Krishna, p. 210): `β^D(z) = (z² - (2/3) z³) / (1 + 2 z - z²)`. -/
theorem example_14_1_discriminatoryBid {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    discriminatoryBid lowerUniform z = (z ^ 2 - 2 / 3 * z ^ 3) / (1 + 2 * z - z ^ 2) := by
  rw [discriminatoryBid, example_14_1_payment hz, lowerUniform_F hz,
    show 1 + (2 * z - z ^ 2) = 1 + 2 * z - z ^ 2 by ring]
  ring

/-- **Example 14.1** (Krishna, p. 210): bidding `(β^D(x_2), β^D(x_2))` is a symmetric equilibrium
of the discriminatory auction, for all types and against all bids. -/
theorem example_14_1_discriminatory :
    haveI : IsProbabilityMeasure (uniformValues 2) := (uniformValues_isValueLaw 2).2
    (twoBidGame discriminatoryPay (uniformValues 2)).IsBNE
        (fun _ => discriminatoryStrategy lowerUniform) ∧
      ∀ (t : valueSet 1 2) (k : Fin 2), (discriminatoryStrategy lowerUniform t).1 k =
        (t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3) / (1 + 2 * t.1 1 - t.1 1 ^ 2) :=
  have := (uniformValues_isValueLaw 2).2
  ⟨claim_14_discriminatory_equilibrium lowerUniform_isSecondUnitLaw, fun t _ =>
    example_14_1_discriminatoryBid (t.2.2 1)⟩

/-- **Example 14.1** (Krishna, pp. 207-210): the expected payment of a type `x` is
`x_2² - (2/3) x_2³` in all three auctions. -/
theorem example_14_1_payments (i : Fin 2) (t : valueSet 1 2) :
    (twoBidForm vickreyPay).expPay (fun _ => uniformValues 2) (fun _ => valueBid) i (valueBid t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 ∧
      (twoBidForm uniformPay).expPay (fun _ => uniformValues 2)
          (fun _ => uniformStrategy lowerUniform_top) i (uniformStrategy lowerUniform_top t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 ∧
      (twoBidForm discriminatoryPay).expPay (fun _ => uniformValues 2)
          (fun _ => discriminatoryStrategy lowerUniform) i (discriminatoryStrategy lowerUniform t) =
        t.1 1 ^ 2 - 2 / 3 * t.1 1 ^ 3 := by
  have := (uniformValues_isValueLaw 2).2
  have h := lowerUniform_isSecondUnitLaw
  rw [← example_14_1_payment (t.2.2 1)]
  exact ⟨equation_14_6 h i t,
    equation_14_7 h (measurable_uniformStrategy h.top) (uniformBid_strictMonoOn h.top)
      (fun _ => rfl) (claim_14_uniform_equilibrium h) i t,
    equation_14_11 h (measurable_discriminatoryStrategy _) (discriminatoryBid_strictMonoOn h.top)
      (fun _ => rfl) (claim_14_discriminatory_equilibrium h) i t⟩

/-! ### The expected revenues -/

/-- **Example 14.1** (Krishna, p. 211): the ex ante expected payment of a bidder is `1/10`. The
mean is taken with the density `f_2(x_2) = 2 (1 - x_2)`. -/
theorem example_14_1_exAnte :
    ∫ t : valueSet 1 2, lowMean lowerUniform (t.1 1) ∂(uniformValues 2) = 1 / 10 := by
  have h := lowerUniform_isSecondUnitLaw
  have h1 : ∀ᵐ t : valueSet 1 2 ∂(uniformValues 2), lowMean lowerUniform (t.1 1) =
      if t.1 1 < 1 then lowMean lowerUniform (t.1 1) else 0 := by
    filter_upwards [h.ae_mem 0] with t ht
    rw [ite_eq_left ht.1.2]
  rw [integral_congr_ae h1, secondUnit_integral h (z := 1) ⟨zero_le_one, le_rfl⟩
    (g := lowMean lowerUniform) (C := 1) (lowMean_continuous _).aestronglyMeasurable
      (fun y hy => ?_), mul_zero, add_zero, lowerUniform_integral _ ⟨zero_le_one, le_rfl⟩]
  · have h2 : ∫ y in (0 : ℝ)..1, lowMean lowerUniform y * (2 * (1 - y)) =
        ∫ y in (0 : ℝ)..1, (2 * y ^ 2 - 10 / 3 * y ^ 3 + 4 / 3 * y ^ 4) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [Set.uIcc_of_le zero_le_one] at hy
        rw [example_14_1_payment hy]
        ring
    rw [h2, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  · have h3 := lowMean_nonneg lowerUniform hy.1
    have h4 := lowMean_le lowerUniform hy.1
    have h5 := mul_le_mul hy.2 (lowerUniform.F_le_one y) (lowerUniform.F_nonneg y) zero_le_one
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Example 14.1** (Krishna, pp. 207-211): the expected revenue is `1/5` in the Vickrey, the
uniform-price and the discriminatory auction. -/
theorem example_14_1_revenue :
    expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) = 1 / 5 ∧
      expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
        (fun _ => uniformStrategy lowerUniform_top) = 1 / 5 ∧
      expRevenue (twoBidForm discriminatoryPay) (fun _ => uniformValues 2)
        (fun _ => discriminatoryStrategy lowerUniform) = 1 / 5 := by
  have := (uniformValues_isValueLaw 2).2
  obtain ⟨h1, h2, h3⟩ := claim_14_same_revenue lowerUniform_isSecondUnitLaw
  rw [h1, h2, h3, example_14_1_exAnte]
  norm_num

/-- The lower one of the two values for a second unit is distributed as the lowest of four
independent uniform draws. -/
theorem example_14_1_lowest :
    (Measure.pi fun _ : Fin 2 => uniformValues 2).map
        (fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1)) =
      orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4 := by
  have := (uniformValues_isValueLaw 2).2
  set U := ValueDist.uniformDist 1 one_pos with hU
  have := U.isProbabilityMeasure_law
  have := isProbabilityMeasure_orderStatLaw U.law 4 4
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have hp := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin 2 =>
    uniformValues 2) hm.aemeasurable).2 inferInstance
  have hF : ∀ y, lowerUniform.F y = 2 * U.F y - U.F y ^ 2 := fun y => by
    rcases le_or_gt y 0 with h | h
    · rw [ValueDist.F_eq_zero _ h, ValueDist.F_eq_zero _ h]
      norm_num
    rcases le_or_gt y 1 with h1 | h1
    · rw [lowerUniform_F ⟨h.le, h1⟩, ValueDist.uniformDist_F one_pos ⟨h.le, h1⟩, div_one]
    · rw [ValueDist.F_eq_one _ (by rw [lowerUniform_top]; exact_mod_cast h1.le),
        ValueDist.F_eq_one U (by rw [hU, ValueDist.uniformDist_ω]; exact_mod_cast h1.le)]
      norm_num
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  have h1 : (orderStatLaw U.law 4 4 (Set.Iic y)).toReal = 1 - (1 - U.F y) ^ 4 := by
    refine (orderStatCDF_eq_sum U.law (n := 4) (k := 4) (by norm_num) le_rfl y).trans ?_
    rw [orderStat_law_real_Iic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [h1, Measure.map_apply hm measurableSet_Iic]
  have h2 : (fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1)) ⁻¹' Set.Iic y =
      (Set.univ.pi fun _ : Fin 2 => {t : valueSet 1 2 | t.1 1 ≤ y}ᶜ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_compl_iff, Set.mem_univ_pi,
      Fin.forall_fin_two, Set.mem_ofPred_eq]
    tauto
  have hs : MeasurableSet {t : valueSet 1 2 | t.1 1 ≤ y} :=
    measurableSet_le measurable_secondValue measurable_const
  change (Measure.pi fun _ : Fin 2 => uniformValues 2).real _ = _
  rw [h2, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hs.compl), measureReal_def,
    Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  change 1 - (uniformValues 2).real _ * (uniformValues 2).real _ = _
  rw [probReal_compl_eq_one_sub hs, lowerUniform_isSecondUnitLaw.cdf, hF]
  ring

/-- **Example 14.1** (Krishna, p. 207): the expected revenue of the Vickrey auction is `E[Y] = 1/5`,
where `Y` is the lowest of four independent draws from the uniform distribution on `[0, 1]`. -/
theorem example_14_1_vickrey_revenue :
    expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) =
        ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) ∧
      ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) = 1 / 5 := by
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have h1 : expRevenue (twoBidForm vickreyPay) (fun _ => uniformValues 2) (fun _ => valueBid) =
      ∫ y, y ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) := by
    rw [← example_14_1_lowest, integral_map (f := fun y => y) hm.aemeasurable
      (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ i : Fin 2, vickreyPay (valueBid (x i)) ((x (i + 1)).1 1) = _
    rw [Fin.sum_univ_two]
    change extraUnit ((x 0).1 1) ((x 1).1 1) * (x 1).1 1 +
      extraUnit ((x 1).1 1) ((x 0).1 1) * (x 0).1 1 = min ((x 0).1 1) ((x 1).1 1)
    unfold extraUnit
    rcases lt_trichotomy ((x 0).1 1) ((x 1).1 1) with h | h | h
    · simp [h, h.ne', not_lt.2 h.le, h.le]
    · simp [h]
      ring
    · simp [h, h.ne', not_lt.2 h.le, h.le]
  exact ⟨h1, h1.symm.trans example_14_1_revenue.1⟩

/-- **Example 14.1** (Krishna, p. 209): "the selling price is the lowest of the four bids", so the
expected revenue of the uniform-price auction is `3 E[β(Y)] = 3 E[Y²] = 1/5`, where `Y` is the
lowest of four independent draws from the uniform distribution on `[0, 1]`. -/
theorem example_14_1_uniform_revenue :
    expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
          (fun _ => uniformStrategy lowerUniform_top) =
        3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) ∧
      3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) = 1 / 5 := by
  have hm : Measurable fun x : Fin 2 → valueSet 1 2 => min ((x 0).1 1) ((x 1).1 1) :=
    (measurable_secondValue.comp (measurable_pi_apply 0)).min
      (measurable_secondValue.comp (measurable_pi_apply 1))
  have h1 : expRevenue (twoBidForm uniformPay) (fun _ => uniformValues 2)
      (fun _ => uniformStrategy lowerUniform_top) =
        3 * ∫ y, y ^ 2 ∂(orderStatLaw (ValueDist.uniformDist 1 one_pos).law 4 4) := by
    rw [← example_14_1_lowest, integral_map hm.aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ i : Fin 2, uniformPay (uniformStrategy lowerUniform_top (x i))
      (uniformBid lowerUniform ((x (i + 1)).1 1)) = 3 * min ((x 0).1 1) ((x 1).1 1) ^ 2
    rw [Fin.sum_univ_two]
    change (1 + extraUnit (uniformBid lowerUniform ((x 0).1 1))
        (uniformBid lowerUniform ((x 1).1 1))) * min (uniformBid lowerUniform ((x 0).1 1))
          (uniformBid lowerUniform ((x 1).1 1)) +
      (1 + extraUnit (uniformBid lowerUniform ((x 1).1 1))
        (uniformBid lowerUniform ((x 0).1 1))) * min (uniformBid lowerUniform ((x 1).1 1))
          (uniformBid lowerUniform ((x 0).1 1)) = _
    have h0 := (x 0).2.2 1
    have h1 := (x 1).2.2 1
    rw [example_14_1_uniformBid h0, example_14_1_uniformBid h1]
    have h2 : min ((x 0).1 1 ^ 2) ((x 1).1 1 ^ 2) = min ((x 0).1 1) ((x 1).1 1) ^ 2 := by
      rcases le_total ((x 0).1 1) ((x 1).1 1) with h | h
      · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ h0.1 h 2)]
      · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ h1.1 h 2)]
    rw [min_comm ((x 1).1 1 ^ 2), h2]
    linear_combination (min ((x 0).1 1) ((x 1).1 1) ^ 2) *
      extraUnit_add ((x 0).1 1 ^ 2) ((x 1).1 1 ^ 2)
  exact ⟨h1, h1.symm.trans example_14_1_revenue.2.1⟩

/-! ### Two slips in the text -/

/-- **Equation (14.10)** (Krishna, p. 208) as printed: `∫₀ᶻ y λ_2(y) dL(y|z)`. As a function of `y`,
`L(y|z)` has the derivative `λ_2(y) L(y|z)`, so the printed formula has the factor `λ_2(y)` twice.
In Example 14.1 it gives `5/6` for `z = 1/2`, and not `β(1/2) = 1/4`. Without the first `λ_2(y)` the
formula is right, see `equation_14_10`. -/
theorem equation_14_10_printed_false :
    ∫ y in (0 : ℝ)..1 / 2, y * lowerUniform.hazardRate y * (lowerUniform.hazardRate y *
        Real.exp (-∫ t in y..1 / 2, lowerUniform.hazardRate t)) = 5 / 6 ∧
      uniformBid lowerUniform (1 / 2) = 1 / 4 := by
  refine ⟨?_, by rw [example_14_1_uniformBid ⟨by norm_num, by norm_num⟩]; norm_num⟩
  obtain ⟨h1, -⟩ := claim_14_integrating_factor lowerUniform_top (z := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have h2 : ∫ y in (0 : ℝ)..1 / 2, y * lowerUniform.hazardRate y * (lowerUniform.hazardRate y *
      Real.exp (-∫ t in y..1 / 2, lowerUniform.hazardRate t)) =
        ∫ y in (0 : ℝ)..1 / 2, y * ((1 - y) ^ 4)⁻¹ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hy
    have hy1 : y < 1 := hy.2.trans_lt (by norm_num)
    have h3 : (1 - y) ≠ 0 := (sub_pos.2 hy1).ne'
    rw [h1 y ⟨hy.1.le, hy.2⟩, ValueDist.hazardRate, lowerUniform_f ⟨hy.1, hy1⟩,
      lowerUniform_F ⟨hy.1.le, hy1.le⟩, lowerUniform_F ⟨by norm_num, by norm_num⟩,
      show 1 - (2 * y - y ^ 2) = (1 - y) ^ 2 by ring]
    field_simp
    norm_num
  have hne : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2), (1 - y) ≠ 0 := fun y hy => by
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have := hy.2
    intro h
    linarith
  have h5 : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt
      (fun y : ℝ => 1 / 3 * ((1 - y) ^ 3)⁻¹ - 1 / 2 * ((1 - y) ^ 2)⁻¹)
        (y * ((1 - y) ^ 4)⁻¹) y := fun y hy => by
    have h3 := hne y hy
    have h4 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := (hasDerivAt_id y).const_sub 1
    refine ((((h4.fun_pow 3).fun_inv (pow_ne_zero 3 h3)).const_mul (1 / 3)).sub
      (((h4.fun_pow 2).fun_inv (pow_ne_zero 2 h3)).const_mul (1 / 2))).congr_deriv ?_
    field_simp
    push_cast
    ring
  have h6 : ContinuousOn (fun y : ℝ => y * ((1 - y) ^ 4)⁻¹) (Set.uIcc 0 (1 / 2)) :=
    continuousOn_id.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy => pow_ne_zero 4 (hne y hy))
  rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt h5 h6.intervalIntegrable]
  norm_num

/-- **Example 14.1** (Krishna, p. 211) as printed: "`m^D = ∫₀¹ m^D(x) dx_2 = 1/10`". Without the
density `f_2(x_2) = 2 (1 - x_2)` the integral is `1/6`. With it, it is `1/10`: see
`example_14_1_exAnte`. -/
theorem example_14_1_exAnte_printed_false :
    ∫ z in (0 : ℝ)..1, lowMean lowerUniform z = 1 / 6 := by
  have h2 : ∫ y in (0 : ℝ)..1, lowMean lowerUniform y =
      ∫ y in (0 : ℝ)..1, (y ^ 2 - 2 / 3 * y ^ 3) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le zero_le_one] at hy
      exact example_14_1_payment hy
  rw [h2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Zero and positive revenues in Example 13.1

Krishna, *Auction Theory*, p. 203: "in Example 13.1, the revenue from a uniform-price auction was
zero, whereas the revenue from the discriminatory or Vickrey auctions was positive".

* `integrable_formatPay`: payments are integrable if bids are bounded.
* `discriminatory_revenue_ne_zero`, `discriminatory_revenue_pos`: for any numbers of bidders and
  units, no equilibrium of a discriminatory auction has zero revenue. No equilibrium is known in
  closed form for Example 13.1, so the statement is about all of them.
* `vickrey_revenue_pos`: positive bids give a positive revenue in the Vickrey auction.
* `claim_14_example_13_1`: the statement quoted above.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {β : ∀ i, X i → BidVec K}

/-- The payments are measurable functions of the signals. -/
theorem measurable_formatPay {A : MultiunitFormat ι K} (hA : A.IsMeasurable)
    (hβ : ∀ i, Measurable (β i)) (i : ι) :
    Measurable fun x : ∀ j, X j => (ofFormat A).pay (playAt β x) i := by
  have hg : Measurable fun (x : ∀ j, X j) (j : ι) => (playAt β x j).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j))
  exact measurable_tieAverage hg fun S => (hA i _).comp hg

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- If the bids are bounded, the payments in the three auctions are integrable. -/
theorem integrable_formatPay (hβ : ∀ i, Measurable (β i)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i t k, (β i t).1 k ≤ C) (i : ι) :
    Integrable (fun x => (ofFormat (discriminatory ι K)).pay (playAt β x) i) (Measure.pi μ) ∧
      Integrable (fun x => (ofFormat (uniformPrice ι K)).pay (playAt β x) i) (Measure.pi μ) ∧
        Integrable (fun x => (ofFormat (vickrey ι K)).pay (playAt β x) i) (Measure.pi μ) := by
  have h := fun x : ∀ j, X j => fun S : Finset (ι × Fin K) =>
    pay_bounds (b := playAt β x) hC0 (fun j k => hC j (x j) k) i (units_le S i)
  refine ⟨?_, ?_, ?_⟩
  · exact Integrable.of_bound (measurable_formatPay discriminatory_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).1)
  · exact Integrable.of_bound (measurable_formatPay uniformPrice_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).2.1)
  · exact Integrable.of_bound (measurable_formatPay vickrey_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).2.2)

omit [Nontrivial ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- A nonnegative revenue that is not almost surely zero has a positive mean. -/
theorem expRevenue_pos {A : AuctionForm ι K fun _ => BidVec K}
    (hi : ∀ i, Integrable (fun x => A.pay (playAt β x) i) (Measure.pi μ))
    (h0 : ∀ x, 0 ≤ ∑ i, A.pay (playAt β x) i)
    (h1 : ¬ ∀ᵐ x ∂(Measure.pi μ), ∑ i, A.pay (playAt β x) i = 0) : 0 < expRevenue A μ β := by
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => h1 ?_
  exact (integral_eq_zero_iff_of_nonneg h0 (integrable_finsetSum _ fun i _ => hi i)).1 h.symm

omit [Nontrivial ι] in
theorem single_le_totalValue {y : Fin K → ℝ} (h0 : ∀ k, 0 ≤ y k) {n : ℕ} {k : Fin K}
    (hk : (k : ℕ) < n) : y k ≤ totalValue y n := by
  have h := Finset.single_le_sum (f := fun k : Fin K => if (k : ℕ) < n then y k else 0)
    (fun k _ => by split_ifs; exacts [h0 k, le_rfl]) (Finset.mem_univ k)
  simp only [hk, ↓reduceIte] at h
  exact h

/-! ### The discriminatory auction -/

/-- If nobody pays anything in the discriminatory auction, all bids are zero. -/
theorem discriminatory_bids_zero (b : ι → BidVec K)
    (h : ∑ i, (ofFormat (discriminatory ι K)).pay b i = 0) (j : ι) (k : Fin K) :
    (b j).1 k = 0 := by
  have hn : ∀ i, ∀ S : Finset (ι × Fin K), 0 ≤ totalValue (b i).1 (units S i) := fun i S =>
    totalValue_nonneg (b i).2.2 _
  have h1 : ∀ i, (ofFormat (discriminatory ι K)).pay b i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_tieAverage fun S _ => hn i S).1 h i
      (Finset.mem_univ i)
  have h2 : ∀ S, IsWinning (fun j => (b j).1) S → ∀ i, totalValue (b i).1 (units S i) = 0 :=
    fun S hS i => by
      by_contra hne
      refine (h1 i).not_gt ?_
      have h3 := tieAverage_lt (b := fun j => (b j).1) (f := fun _ => 0)
        (g := fun S => totalValue (b i).1 (units S i)) (fun S _ => hn i S)
          ⟨S, hS, lt_of_le_of_ne (hn i S) (Ne.symm hne)⟩
      rwa [tieAverage_const] at h3
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  have hK := Fin.pos k
  have h3 : ∀ s ∈ S, (b s.1).1 s.2 ≤ 0 := fun s hs => by
    have hu : 0 < units S s.1 := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
    refine ((b s.1).2.1 (Fin.le_def.2 (Nat.zero_le _) : (⟨0, hK⟩ : Fin K) ≤ s.2)).trans ?_
    exact (single_le_totalValue (b s.1).2.2 hu).trans_eq (h2 S hS s.1)
  refine le_antisymm ?_ ((b j).2.2 k)
  by_cases hjk : (j, k) ∈ S
  · exact h3 _ hjk
  · obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS.card]; exact hK)
    exact (hS.le s hs (j, k) hjk).trans (h3 s hs)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If all rivals bid `0`, the competing bids are `0`. -/
theorem competing_eq_zero {b : ι → Fin K → ℝ} {i : ι} (h : ∀ j, j ≠ i → ∀ k, b j k = 0)
    (k : Fin K) : competing b i k = 0 := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := k + 1) (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  exact hc.trans (h c.1.1 c.1.2 c.2)

/-- **p. 203** (Krishna), for any numbers of bidders and units: if almost all types of some bidder
have a positive value for the units, there is no equilibrium of the discriminatory auction in which
the revenue is almost surely zero. All bids would be zero, and then a small positive bid for all
units would be profitable. -/
theorem discriminatory_revenue_ne_zero [∀ i, MeasurableSingletonClass (X i)]
    {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (heq : ((ofFormat (discriminatory ι K)).game (SignalStructure.indep μ) val).IsBNE β) {i : ι}
    (hpos : ∀ᵐ t ∂(μ i), 0 < totalValue (val i t).1 K) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∑ i, (ofFormat (discriminatory ι K)).pay (playAt β x) i = 0 := by
  intro h
  have hz : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (β j (x j)).1 k = 0 := h.mono fun x hx =>
    discriminatory_bids_zero (playAt β x) hx
  obtain ⟨x₀, hx₀, hv⟩ :=
    (hz.and ((measurePreserving_eval μ i).quasiMeasurePreserving.ae hpos)).exists
  set t := x₀ i with ht
  set V := totalValue (val i t).1 K with hV
  have hv0 : 0 < V := hv
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0
      exact absurd hv0 (by rw [hV, totalValue_zero]; exact lt_irrefl _)
    · exact h0
  rw [ofFormat_game] at heq
  have hint := fun a => interim_eq_integral discriminatory_isMeasurable μ hval hβ i t a
  -- the payoff when all bids are zero
  set v := (discriminatory ι K).payoff (fun _ _ => 0) i (totalValue (val i t).1) with hvdef
  have hown : ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t
      (β i t) = v := by
    rw [hint]
    have h1 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i (β i t)) i
        (totalValue (val i t).1) = v := by
      filter_upwards [hz] with x hx
      have h2 : bidsWith (playAt β x) i (β i t) = fun _ _ => 0 := by
        funext j k
        by_cases hj : j = i
        · subst hj
          rw [bidsWith_self]
          exact hx₀ j k
        · rw [bidsWith_of_ne _ hj]
          exact hx j k
      rw [h2]
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hlt : v < V := by
    have h0 : ∀ n, totalValue (fun _ : Fin K => (0 : ℝ)) n = 0 := fun n => by simp [totalValue]
    rw [hvdef, MultiunitFormat.payoff, ← tieAverage_const (fun _ : ι => fun _ : Fin K => (0 : ℝ)) V]
    refine tieAverage_lt (fun S _ => ?_) ?_
    · change _ - totalValue (fun _ : Fin K => (0 : ℝ)) _ ≤ V
      rw [h0, sub_zero]
      exact Finset.sum_le_sum fun k _ => by
        have := (val i t).2.2 k
        have h3 := k.2
        split_ifs <;> first | exact le_rfl | exact this
    · obtain ⟨S, hS, hu⟩ := exists_isWinning_le (b := fun _ : ι => fun _ : Fin K => (0 : ℝ))
        (fun _ _ _ _ => le_rfl) (i := i) (k := ⟨0, hK⟩)
          (competing_eq_zero (fun _ _ _ => rfl) _).ge
      refine ⟨S, hS, ?_⟩
      have hu0 : units S i = 0 := Nat.le_zero.1 hu
      change _ - totalValue (fun _ : Fin K => (0 : ℝ)) _ < V
      rw [h0, hu0, totalValue_zero, sub_zero]
      exact hv0
  -- a small bid for all units
  have hdev : ∀ ε : ℝ, 0 < ε → V - K * ε ≤ v := fun ε hε => by
    set a : BidVec K := ⟨fun _ => ε, fun _ _ _ => le_rfl, fun _ => hε.le⟩ with ha
    refine le_of_eq_of_le ?_ ((heq i t a).trans_eq hown)
    rw [hint]
    have h1 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
        (totalValue (val i t).1) = V - K * ε := by
      filter_upwards [hz] with x hx
      have hc : ∀ k, competing (bidsWith (playAt β x) i a) i k = 0 := competing_eq_zero
        fun j hj k => by rw [bidsWith_of_ne _ hj]; exact hx j k
      rw [MultiunitFormat.payoff_eq_of_units (n := K) _ (fun S hS => ?_)]
      · change V - totalValue (bidsWith (playAt β x) i a i) K = _
        rw [bidsWith_self, totalValue_eq_sum_fin _ le_rfl]
        simp [ha]
      · by_contra hne
        have hu := lt_of_le_of_ne (units_le S i) hne
        have h2 := hS.le_competing (bidsWith_antitone (playAt β x) i a) (k := ⟨units S i, hu⟩)
          le_rfl
        rw [hc, bidsWith_self] at h2
        exact absurd h2 (not_le.2 hε)
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := hdev ((V - v) / (2 * K)) (div_pos (sub_pos.2 hlt) (by linarith))
  have h2 : (K : ℝ) * ((V - v) / (2 * K)) = (V - v) / 2 := by field_simp
  rw [h2] at h1
  linarith

/-- **p. 203** (Krishna): the expected revenue in an equilibrium of the discriminatory auction with
bounded bids is positive. -/
theorem discriminatory_revenue_pos [∀ i, MeasurableSingletonClass (X i)]
    {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i t k, (β i t).1 k ≤ C)
    (heq : ((ofFormat (discriminatory ι K)).game (SignalStructure.indep μ) val).IsBNE β) {i : ι}
    (hpos : ∀ᵐ t ∂(μ i), 0 < totalValue (val i t).1 K) :
    0 < expRevenue (ofFormat (discriminatory ι K)) μ β :=
  expRevenue_pos (fun i => (integrable_formatPay hβ hC0 hC i).1)
    (fun x => Finset.sum_nonneg fun i _ => le_tieAverage fun _ _ =>
      totalValue_nonneg (playAt β x i).2.2 _)
    (discriminatory_revenue_ne_zero hval hβ heq hpos)

/-! ### The Vickrey auction -/

/-- If all bids are positive, the revenue in the Vickrey auction is positive. -/
theorem vickrey_revenue_pos (hK : 0 < K) (b : ι → BidVec K) (h : ∀ j k, 0 < (b j).1 k) :
    0 < ∑ i, (ofFormat (vickrey ι K)).pay b i := by
  have hc : ∀ i k, 0 < competing (fun j => (b j).1) i k := fun i k => by
    obtain ⟨c, hc⟩ := exists_orderStat_eq (k := k + 1) (by omega)
      ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (b c.1).1 c.2
    exact (h c.1.1 c.2).trans_eq hc.symm
  change 0 < ∑ i, tieAverage (fun j => (b j).1) fun S =>
    totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) (units S i)
  rw [← tieAverage_sum]
  refine (tieAverage_const (fun j => (b j).1) 0).symm.trans_lt ?_
  have hpos : ∀ S, IsWinning (fun j => (b j).1) S → 0 < ∑ i,
      totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) (units S i) := fun S hS => by
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS.card]; exact hK)
    have hu : 0 < units S s.1 := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
    refine Finset.sum_pos' (fun i _ => totalValue_nonneg (fun k => (hc i _).le) _)
      ⟨s.1, Finset.mem_univ _, ?_⟩
    exact (hc s.1 (Fin.rev ⟨0, hK⟩)).trans_le (single_le_totalValue
      (y := fun k => competing (fun j => (b j).1) s.1 (Fin.rev k)) (fun k => (hc _ _).le)
        (k := ⟨0, hK⟩) hu)
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  exact tieAverage_lt (fun S hS => (hpos S hS).le) ⟨S, hS, hpos S hS⟩

/-! ### Example 13.1 -/

/-- **p. 203** (Krishna): "in Example 13.1, the revenue from a uniform-price auction was zero,
whereas the revenue from the discriminatory or Vickrey auctions was positive". The strategies
`(x_1, 0)` are the equilibrium of `example_13_1`, and truthful bidding is the equilibrium of the
Vickrey auction. For the discriminatory auction the statement holds for every equilibrium with
bounded bids. -/
theorem claim_14_example_13_1 :
    expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => zeroSecond) = 0 ∧
      0 < expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => valueBid) ∧
      ∀ β : Fin 2 → valueSet 1 2 → BidVec 2, (∀ i, Measurable (β i)) →
        (∃ C, ∀ i t k, (β i t).1 k ≤ C) →
        ((ofFormat (discriminatory (Fin 2) 2)).game (symmetricSignals (Fin 2) (uniformValues 2)
          (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsBNE β →
        0 < expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => uniformValues 2) β := by
  have := (uniformValues_isValueLaw 2).2
  have hpos : ∀ᵐ t : valueSet 1 2 ∂(uniformValues 2), ∀ k, 0 < t.1 k :=
    (ae_of_ae_map measurable_subtype_coe.aemeasurable
      (uniformValues_isValueLaw 2).1.ae_mem_Ioo).mono fun _ h k => (h.2 k).1
  refine ⟨?_, ?_, fun β hβ hC heq => ?_⟩
  · refine integral_eq_zero_of_ae (example_13_1_ae.mono fun x hx => ?_)
    exact (example_13_1_outcome hx).2.2
  · have hv := fun _ : Fin 2 => measurable_valueBid (ω := 1) (K := 2)
    have hx : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ i k, 0 < (x i).1 k :=
      ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 2 => uniformValues 2)
        i).quasiMeasurePreserving.ae hpos
    refine expRevenue_pos (fun i => (integrable_formatPay hv zero_le_one
      (fun _ t k => (t.2.2 k).2) i).2.2) (fun x => Finset.sum_nonneg fun i _ =>
        le_tieAverage fun S _ => totalValue_nonneg (fun k => competing_nonneg
          (fun j => (playAt (fun _ => valueBid) x j).2.2) _ _) _) fun h => ?_
    obtain ⟨x, h1, h2⟩ := (h.and hx).exists
    exact (vickrey_revenue_pos two_pos (playAt (fun _ : Fin 2 => valueBid) x) h2).ne' h1
  · obtain ⟨C, hC⟩ := hC
    refine discriminatory_revenue_pos (fun _ => measurable_valueBid) hβ (abs_nonneg C)
      (fun i t k => (hC i t k).trans (le_abs_self C)) heq (i := 0) (hpos.mono fun t ht => ?_)
    exact (ht 0).trans_le (single_le_totalValue (fun k => (ht k).le) (k := 0) two_pos)

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signals that are uniform on `[0, 1]`

Tools for the examples on Krishna, *Auction Theory*, p. 206.

* `unitLaw`: the uniform distribution on `[0, 1]`, with its probabilities and expectations.
* `unitClamp`: the number `u`, moved into `[0, 1]`. Signals are real numbers in the examples, and
  values are functions of `unitClamp u`; so every real number is a type.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := (ValueDist.uniformDist 1 one_pos).law

theorem unitLaw_prob : IsProbabilityMeasure unitLaw := ValueDist.isProbabilityMeasure_law _

theorem unitLaw_ae (z : ℝ) : ∀ᵐ u ∂unitLaw, (0 < u ∧ u < 1) ∧ u ≠ z := by
  have := (ValueDist.uniformDist 1 one_pos).noAtoms_law
  filter_upwards [(ValueDist.uniformDist 1 one_pos).ae_mem_openSupport,
    (ValueDist.uniformDist 1 one_pos).law_absolutelyContinuous.ae_le
      (Measure.ae_ne volume z)] with u hu hu1
  rw [ValueDist.uniformDist_ω, openSupport_coe] at hu
  exact ⟨hu, hu1⟩

theorem unitLaw_integral (g : ℝ → ℝ) : ∫ u, g u ∂unitLaw = ∫ u in (0 : ℝ)..1, g u := by
  rw [unitLaw, ValueDist.integral_law_openSupport, ValueDist.uniformDist_ω, openSupport_coe,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [ValueDist.uniformDist_f one_pos hu]
  norm_num

/-- `P(U ≤ a) = a` for `a ∈ [0, 1]`. -/
theorem unitLaw_Iic {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : unitLaw.real (Set.Iic a) = a := by
  rw [unitLaw, orderStat_law_real_Iic, ValueDist.uniformDist_F one_pos ha, div_one]

/-- The number `u`, moved into `[0, 1]`. -/
noncomputable def unitClamp (u : ℝ) : ℝ := max 0 (min u 1)

theorem unitClamp_mem (u : ℝ) : 0 ≤ unitClamp u ∧ unitClamp u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem unitClamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : unitClamp u = u := by
  rw [unitClamp, min_eq_left h1, max_eq_right h0]

theorem measurable_unitClamp : Measurable unitClamp :=
  measurable_const.max (measurable_id.min measurable_const)

/-- If `a < 1`, then `clamp u ≤ a` implies `u ≤ a`. -/
theorem le_of_unitClamp_le {u a : ℝ} (ha : a < 1) (h : unitClamp u ≤ a) : u ≤ a := by
  have h1 : min u 1 ≤ a := (le_max_right _ _).trans h
  rcases min_le_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 ha)

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence with single-unit demand

Krishna, *Auction Theory*, p. 206: "when each bidder has use for at most one unit [...] the
discriminatory and uniform-price auctions allocate efficiently. In this case, the revenue
equivalence principle derived above can be applied, so the two auctions are revenue equivalent to
the Vickrey auction."

There are `N` bidders with use for one unit, `K < N` units, and independent values with a common
atomless distribution `ν` on `[0, ∞)`. In the Vickrey and the uniform-price auction the equilibrium
is truthful; in the discriminatory auction it is `E[Y_K | Y_K < x]` (Chapter 13).

* `ae_interval_pos_right`: almost surely `Y` is not in a gap of its distribution above `t`.
* `oneUnit_pay_mem`: nobody pays more than his bid.
* `claim_14_single_equilibria`: the three equilibria, against all vectors of `K` bids.
* `claim_14_single_allocation`: the three equilibria have the same allocation rule.
* `claim_14_single_payments`: by revenue equivalence, all expected payments and payoffs agree.
* `claim_14_single_revenue`: the expected revenues agree if the values have a finite mean.
* `single_instance`: the assumptions hold for values that are uniform on `[0, 1]`.
* `claim_14_multiunit_inefficient`: with multiunit demand the uniform-price auction is not
  efficient.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- For given `t`, almost surely `Y` is not in the interval of probability zero to the right of
`t`. -/
theorem ae_interval_pos_right (L : Measure ℝ) [NullSingletonClass L] (t : ℝ) :
    ∀ᵐ y ∂L, t < y → 0 < L (Set.Ico t y) := by
  have h1 : L.restrict (Set.Ici t) {y | L (Set.Ico t y) = 0} ≤ 0 := by
    refine measure_le_of_initial (fun s hs r hr => ?_) fun s hs => ?_
    · exact measure_mono_null (Set.Ico_subset_Ico_right hr) hs
    · rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ici_inter_Iio]
      exact le_of_eq hs
  refine measure_mono_null (fun y hy => ?_)
    (le_antisymm ((Measure.le_restrict_apply _ _).trans h1) (zero_le))
  have h2 : ¬ (t < y → 0 < L (Set.Ico t y)) := hy
  push Not at h2
  exact ⟨le_antisymm h2.2 (zero_le), h2.1.le⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

omit [Nontrivial ι] [Fintype ι] [DecidableEq ι] in
theorem totalValue_oneUnitBid_le (s : {b : ℝ // 0 ≤ b}) (n : ℕ) :
    totalValue (oneUnitBid K s).1 n ≤ s.1 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simpa [totalValue] using s.2
  refine (Finset.sum_le_sum (g := fun k : Fin K => if k = ⟨0, hK⟩ then s.1 else 0)
    fun k _ => ?_).trans_eq (by simp)
  by_cases h : k = ⟨0, hK⟩
  · rw [ite_eq_left h, h, oneUnitBid_first rfl]
    split_ifs
    exacts [le_rfl, s.2]
  · rw [ite_eq_right h, oneUnitBid_zero s k fun h' => h (Fin.ext h'), ite_self]

/-- A bidder who submits the single bid `s` pays between `0` and `s` in each of the auctions. -/
theorem oneUnit_pay_mem (b : ι → BidVec K) (i : ι) {s : {b : ℝ // 0 ≤ b}}
    (hs : b i = oneUnitBid K s) :
    (0 ≤ (ofFormat (discriminatory ι K)).pay b i ∧
        (ofFormat (discriminatory ι K)).pay b i ≤ s.1) ∧
      (0 ≤ (ofFormat (uniformPrice ι K)).pay b i ∧
        (ofFormat (uniformPrice ι K)).pay b i ≤ s.1) ∧
      (0 ≤ (ofFormat (vickrey ι K)).pay b i ∧ (ofFormat (vickrey ι K)).pay b i ≤ s.1) := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  have h0 : ∀ j k, 0 ≤ (b j).1 k := fun j => (b j).2.2
  have hD : ∀ S : Finset (ι × Fin K),
      (discriminatory ι K).pay (fun j => (b j).1) i (units S i) ≤ s.1 := fun S => by
    change totalValue (b i).1 _ ≤ _
    rw [hs]
    exact totalValue_oneUnitBid_le s _
  have hV : ∀ S : Finset (ι × Fin K),
      0 ≤ (vickrey ι K).pay (fun j => (b j).1) i (units S i) := fun S =>
    totalValue_nonneg (fun k => competing_nonneg h0 i _) _
  have hO := fun S (hS : IsWinning (fun j => (b j).1) S) => claim_12_payment_order hb hS i
  exact ⟨⟨le_tieAverage fun S hS => (hV S).trans ((hO S hS).1.trans (hO S hS).2),
      tieAverage_le fun S _ => hD S⟩,
    ⟨le_tieAverage fun S hS => (hV S).trans (hO S hS).1,
      tieAverage_le fun S hS => (hO S hS).2.trans (hD S)⟩,
    ⟨le_tieAverage fun S _ => hV S,
      tieAverage_le fun S hS => (hO S hS).1.trans ((hO S hS).2.trans (hD S))⟩⟩

variable (ν : Measure {b : ℝ // 0 ≤ b}) [IsProbabilityMeasure ν]

/-- With strategies that consist of one bid the expectations of the text exist, without a bound on
the bids. -/
theorem oneUnit_isRegular {A : MultiunitFormat ι K} (hA : A.IsMeasurable)
    {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}} (hγ : Measurable γ)
    (hpay : ∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
      0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) :
    (ofFormat A).IsRegular (fun _ : ι => ν) (fun _ t => oneUnitBid K (γ t)) := by
  set β : ι → {b : ℝ // 0 ≤ b} → BidVec K := fun _ t => oneUnitBid K (γ t) with hβdef
  have hβ : ∀ i, Measurable (β i) := fun _ => measurable_oneUnitBid.comp hγ
  have hg : ∀ i z, Measurable fun (x : ι → {b : ℝ // 0 ≤ b}) j =>
      (Function.update (playAt β x) i (β i z) j).1 := fun i z => measurable_bidsWith hβ i (β i z)
  have hm : ∀ i z, Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      A.payment (fun j => (Function.update (playAt β x) i (β i z) j).1) i := fun i z =>
    measurable_tieAverage (hg i z) fun S => (hA i _).comp (hg i z)
  refine ⟨fun i z n => measurable_tieAverage (hg i z) fun _ => measurable_const, hm, fun i z => ?_⟩
  refine Integrable.of_bound (hm i z).aestronglyMeasurable (γ z).1
    (Filter.Eventually.of_forall fun x => ?_)
  have h := hpay (Function.update (playAt β x) i (β i z)) i (γ z) (Function.update_self i _ _)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- The type with the value `0`. -/
def zeroValue : {b : ℝ // 0 ≤ b} := ⟨0, le_rfl⟩

/-- **p. 206** (Krishna), the equilibria with single-unit demand: truthful bidding in the Vickrey
and in the uniform-price auction, and the bid `E[Y_K | Y_K < x]` in the discriminatory auction. All
vectors of `K` bids are allowed as deviations. -/
theorem claim_14_single_equilibria (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) :
    ((ofFormat (vickrey ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE (fun _ => oneUnitBid K) ∧
      ((ofFormat (uniformPrice ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE (fun _ => oneUnitBid K) ∧
      ((ofFormat (discriminatory ι K)).game (SignalStructure.indep fun _ : ι => ν)
        fun _ => oneUnitBid K).IsBNE
          fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t) := by
  rw [ofFormat_game, ofFormat_game, ofFormat_game]
  refine ⟨(proposition_13_1_exPost _ _ fun _ => measurable_oneUnitBid).1, ?_,
    claim_13_single_discriminatory ν hK hN hν⟩
  have hbid : Measurable fun (x : ι → {b : ℝ // 0 ≤ b}) j => (oneUnitBid K (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp (measurable_oneUnitBid.comp (measurable_pi_apply j))
  have hpay := fun (i : ι) (x : ι → {b : ℝ // 0 ≤ b}) =>
    single_payoff_truthful (b := fun j => (oneUnitBid K (x j)).1)
      (fun j => (oneUnitBid K (x j)).2.1) (fun j => (oneUnitBid K (x j)).2.2) i (f := ⟨0, hK⟩) rfl
        (oneUnitBid_zero (x i))
  refine (noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal fun i =>
    (claim_13_single_dominant (SignalStructure.indep fun _ : ι => ν) (fun _ => oneUnitBid K)
      (fun _ t => oneUnitBid_zero t) i).isAlwaysOptimal) (fun i => ?_) (fun i x => ?_)
        (C := fun _ t => t.1) fun i x => ?_).1
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · exact (le_max_right _ _).trans_eq (hpay i x).symm
  · refine (hpay i x).trans_le (max_le ?_ (x i).2)
    have h1 := competing_nonneg (b := fun j => (oneUnitBid K (x j)).1)
      (fun j => (oneUnitBid K (x j)).2.2) i (Fin.rev ⟨0, hK⟩)
    rw [oneUnitBid_first rfl]
    linarith

/-- **p. 206** (Krishna): with single-unit demand the three auctions have the same allocation rule:
the first unit is won if and only if the value is one of the `K` highest. The probabilities of
winning are the same for every type. -/
theorem claim_14_single_allocation (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (i : ι) (t : {b : ℝ // 0 ≤ b}) :
    (ofFormat (uniformPrice ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i
        (oneUnitBid K t) =
      (ofFormat (vickrey ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) ∧
    (ofFormat (discriminatory ι K)).allocProb (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
          (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) ⟨0, hK⟩ =
      (ofFormat (vickrey ι K)).allocProb (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t)
        ⟨0, hK⟩ := by
  refine ⟨rfl, ?_⟩
  have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
  have hatom := kthLaw_noAtoms ν hK hN hν
  have h0 := kthLaw_nonneg ν hK hN
  set L := kthLaw ν (Fintype.card ι - 1) K with hL
  have hY : Measurable fun x : ι → {b : ℝ // 0 ≤ b} =>
      orderStat K fun j : {j // j ≠ i} => (x j).1 := (measurable_orderStat K).comp
    (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply _))
  have h1 : ∀ᵐ y ∂L, y ≠ t.1 ∧ conditionalMean L y ≠ conditionalMean L t.1 ∧
      (conditionalMean L y < conditionalMean L t.1 ↔ y < t.1) := by
    filter_upwards [ae_interval_pos (L := L), ae_interval_pos_right L t.1, h0,
      Measure.ae_ne L t.1] with y hy1 hy2 hy0 hne
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have h2 := conditionalMean_lt h0 hy0 h.le (hy1 _ h)
      exact ⟨h2.ne, iff_of_true h2 h⟩
    · have h2 := conditionalMean_lt h0 t.2 h.le (hy2 h)
      exact ⟨h2.ne', iff_of_false h2.not_gt h.not_gt⟩
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν),
      let y := orderStat K fun j : {j // j ≠ i} => (x j).1
      y ≠ t.1 ∧ conditionalMean L y ≠ conditionalMean L t.1 ∧
        (conditionalMean L y < conditionalMean L t.1 ↔ y < t.1) := by
    rw [hL, kthLaw_eq ν i] at h1
    rw [hL, kthLaw_eq ν i]
    exact ae_of_ae_map hY.aemeasurable h1
  refine integral_congr_ae (h2.mono fun x hx => ?_)
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hcD : competing (fun j => (Function.update (playAt (fun _ : ι => fun t =>
      oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) x) i
        (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) j).1) i (Fin.rev ⟨0, hK⟩) =
          conditionalMean L (orderStat K fun j : {j // j ≠ i} => (x j).1) :=
    (competing_bidsWith _ i _ x _).trans (kthMeanBid_rival ν hK hN i x)
  have hcV : competing (fun j => (Function.update (playAt (fun _ : ι => oneUnitBid K) x) i
      (oneUnitBid K t) j).1) i (Fin.rev ⟨0, hK⟩) =
        orderStat K fun j : {j // j ≠ i} => (x j).1 :=
    (competing_bidsWith (fun _ : ι => oneUnitBid K) i _ x _).trans (competing_single hK hN x i)
  have hD : (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)).1 ⟨0, hK⟩ = conditionalMean L t.1 :=
    (oneUnitBid_first rfl _).trans (kthMeanBid_eq ν hK hN t)
  have hV : (oneUnitBid K t).1 ⟨0, hK⟩ = t.1 := oneUnitBid_first rfl _
  change (ofFormat _).winProb _ _ _ = (ofFormat _).winProb _ _ _
  rw [ofFormat_winProb_eq _ _ _ _ (by rw [hcD, Function.update_self, hD]; exact hx2),
    ofFormat_winProb_eq _ _ _ _ (by rw [hcV, Function.update_self, hV]; exact hx1), hcD, hcV,
    Function.update_self, Function.update_self, hD, hV]
  simp only [hx3]

/-- **p. 206** (Krishna): with single-unit demand, the expected payments and payoffs of every type
in the uniform-price and in the discriminatory auction are those in the Vickrey auction. This is
revenue equivalence, `payoff_equivalence`, for the equilibria of `claim_14_single_equilibria`. -/
theorem claim_14_single_payments (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (i : ι) (t : {b : ℝ // 0 ≤ b}) :
    (ofFormat (uniformPrice ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) =
      (ofFormat (vickrey ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) ∧
    (ofFormat (discriminatory ι K)).expPay (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) i
          (oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) =
      (ofFormat (vickrey ι K)).expPay (fun _ => ν) (fun _ => oneUnitBid K) i (oneUnitBid K t) := by
  obtain ⟨hV, hU, hD⟩ := claim_14_single_equilibria ν hK hN hν
  have hm := measurable_kthMeanBid (ι := ι) ν hK hN
  have rV := oneUnit_isRegular (ι := ι) (K := K) ν vickrey_isMeasurable measurable_id
    fun b i s hs => (oneUnit_pay_mem b i hs).2.2
  have rU := oneUnit_isRegular (ι := ι) (K := K) ν uniformPrice_isMeasurable measurable_id
    fun b i s hs => (oneUnit_pay_mem b i hs).2.1
  have rD := oneUnit_isRegular (ι := ι) (K := K) ν discriminatory_isMeasurable hm
    fun b i s hs => (oneUnit_pay_mem b i hs).1
  have hdot : ∀ (q : Fin K → ℝ) (t : {b : ℝ // 0 ≤ b}),
      q ⬝ᵥ (oneUnitBid K t).1 = q ⟨0, hK⟩ * t.1 := fun q t => by
    rw [dotProduct, Finset.sum_eq_single ⟨0, hK⟩]
    · rw [oneUnitBid_first rfl]
    · intro k _ hk
      rw [oneUnitBid_zero t k fun h => hk (Fin.ext h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hray : ∀ t ∈ (Set.univ : Set {b : ℝ // 0 ≤ b}), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t' ∈ (Set.univ : Set {b : ℝ // 0 ≤ b}),
        (oneUnitBid K t').1 = s • (oneUnitBid K t).1 := fun t _ s hs => by
    refine ⟨⟨s * t.1, mul_nonneg hs.1 t.2⟩, Set.mem_univ _, funext fun k => ?_⟩
    change (oneUnitBid K _).1 k = s * (oneUnitBid K t).1 k
    by_cases hk : (k : ℕ) = 0
    · rw [oneUnitBid_first hk, oneUnitBid_first hk]
    · rw [oneUnitBid_zero _ k hk, oneUnitBid_zero _ k hk, mul_zero]
  have hz : (oneUnitBid K zeroValue).1 = 0 := funext fun k => by
    by_cases hk : (k : ℕ) = 0
    · exact oneUnitBid_first hk _
    · exact oneUnitBid_zero _ k hk
  have hzero : ∀ {A : MultiunitFormat ι K} {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}},
      (γ zeroValue).1 = 0 →
      (∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
        0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) →
      (ofFormat A).expPay (fun _ => ν) (fun _ t => oneUnitBid K (γ t)) i
        (oneUnitBid K (γ zeroValue)) = 0 := fun {A γ} hγ hpay => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    have h := hpay (Function.update (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i
      (oneUnitBid K (γ zeroValue))) i (γ zeroValue) (Function.update_self i _ _)
    exact le_antisymm (h.2.trans_eq hγ) h.1
  have zV := hzero (A := vickrey ι K) (γ := fun t => t) rfl
    fun b i s hs => (oneUnit_pay_mem b i hs).2.2
  have zU := hzero (A := uniformPrice ι K) (γ := fun t => t) rfl
    fun b i s hs => (oneUnit_pay_mem b i hs).2.1
  have zD := hzero (A := discriminatory ι K) (γ := kthMeanBid ν (Fintype.card ι) K) (by
    have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
    have h1 := conditionalMean_mem (kthLaw_nonneg ν hK hN) (le_refl (0 : ℝ))
    rw [kthMeanBid_eq ν hK hN]
    exact le_antisymm h1.2 h1.1) fun b i s hs => (oneUnit_pay_mem b i hs).1
  have hb := fun _ : ι => measurable_oneUnitBid (K := K)
  have eU := payoff_equivalence (T := fun _ => Set.univ) hb rV rU
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hV)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hU) (i := i) hray (fun t _ => rfl)
    (t₀ := zeroValue) (Set.mem_univ _) hz (t := t) (Set.mem_univ _)
  have eD := payoff_equivalence (T := fun _ => Set.univ) hb rV rD
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hV)
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 hD) (i := i) hray (fun t _ => by
      rw [hdot, hdot]
      congr 1
      exact (claim_14_single_allocation ν hK hN hν i t).2.symm)
    (t₀ := zeroValue) (Set.mem_univ _) hz (t := t) (Set.mem_univ _)
  have h1 := eU.2
  have h2 := eD.2
  simp only [id_eq] at h1 h2
  rw [zV, zU, sub_self, sub_zero] at h1
  rw [zV, zD, sub_self, sub_zero] at h2
  exact ⟨h1, h2⟩

/-- **p. 206** (Krishna): with single-unit demand the uniform-price and the discriminatory auction
are "revenue equivalent to the Vickrey auction". The values are assumed to have a finite mean. -/
theorem claim_14_single_revenue (hK : 0 < K) (hN : K < Fintype.card ι)
    (hν : ∀ z, ν {t | t.1 = z} = 0) (hmean : Integrable (fun t : {b : ℝ // 0 ≤ b} => t.1) ν) :
    expRevenue (ofFormat (uniformPrice ι K)) (fun _ => ν) (fun _ => oneUnitBid K) =
      expRevenue (ofFormat (vickrey ι K)) (fun _ => ν) (fun _ => oneUnitBid K) ∧
    expRevenue (ofFormat (discriminatory ι K)) (fun _ => ν)
        (fun _ t => oneUnitBid K (kthMeanBid ν (Fintype.card ι) K t)) =
      expRevenue (ofFormat (vickrey ι K)) (fun _ => ν) (fun _ => oneUnitBid K) := by
  have hm := measurable_kthMeanBid (ι := ι) ν hK hN
  have hle : ∀ t : {b : ℝ // 0 ≤ b}, (kthMeanBid ν (Fintype.card ι) K t).1 ≤ t.1 := fun t => by
    have hprob := isProbabilityMeasure_kthLaw ν (Fintype.card ι - 1) K
    rw [kthMeanBid_eq ν hK hN]
    exact (conditionalMean_mem (kthLaw_nonneg ν hK hN) t.2).2
  have hi : ∀ {A : MultiunitFormat ι K}, A.IsMeasurable →
      ∀ {γ : {b : ℝ // 0 ≤ b} → {b : ℝ // 0 ≤ b}}, Measurable γ → (∀ t, (γ t).1 ≤ t.1) →
      (∀ (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}), b i = oneUnitBid K s →
        0 ≤ (ofFormat A).pay b i ∧ (ofFormat A).pay b i ≤ s.1) →
      ∀ i, Integrable (fun x => (ofFormat A).pay
        (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i) (Measure.pi fun _ => ν) :=
    fun {A} hA {γ} hγ hle hpay i => by
      have h1 : Integrable (fun x : ι → {b : ℝ // 0 ≤ b} => (x i).1)
          (Measure.pi fun _ : ι => ν) :=
        (measurePreserving_eval (fun _ : ι => ν) i).integrable_comp_of_integrable hmean
      refine h1.mono' (measurable_formatPay hA
        (fun _ => measurable_oneUnitBid.comp hγ) i).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
      have h2 := hpay (playAt (fun _ : ι => fun t => oneUnitBid K (γ t)) x) i (γ (x i)) rfl
      rw [Real.norm_of_nonneg h2.1]
      exact h2.2.trans (hle _)
  have pV := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).2.2
  have pU := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).2.1
  have pD := fun (b : ι → BidVec K) (i : ι) (s : {b : ℝ // 0 ≤ b}) (hs : b i = oneUnitBid K s) =>
    (oneUnit_pay_mem b i hs).1
  have eV := (expRevenue_eq (hi vickrey_isMeasurable measurable_id (fun _ => le_rfl) pV)
    (oneUnit_isRegular ν vickrey_isMeasurable measurable_id pV)).2
  have eU := (expRevenue_eq (hi uniformPrice_isMeasurable measurable_id (fun _ => le_rfl) pU)
    (oneUnit_isRegular ν uniformPrice_isMeasurable measurable_id pU)).2
  have eD := (expRevenue_eq (hi discriminatory_isMeasurable hm hle pD)
    (oneUnit_isRegular ν discriminatory_isMeasurable hm pD)).2
  refine ⟨eU.trans (Eq.trans ?_ eV.symm), eD.trans (Eq.trans ?_ eV.symm)⟩
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (claim_14_single_payments ν hK hN hν i t).1)
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (claim_14_single_payments ν hK hN hν i t).2)

/-- The assumptions of `claim_14_single_revenue` on the distribution of the values hold for the
uniform distribution on `[0, 1]`. -/
theorem single_instance : ∃ ν : Measure {b : ℝ // 0 ≤ b}, IsProbabilityMeasure ν ∧
    (∀ z, ν {t | t.1 = z} = 0) ∧ Integrable (fun t : {b : ℝ // 0 ≤ b} => t.1) ν := by
  have hp := unitLaw_prob
  have hm : Measurable fun u => (⟨unitClamp u, (unitClamp_mem u).1⟩ : {b : ℝ // 0 ≤ b}) :=
    measurable_unitClamp.subtype_mk
  have hν : IsProbabilityMeasure (unitLaw.map fun u =>
      (⟨unitClamp u, (unitClamp_mem u).1⟩ : {b : ℝ // 0 ≤ b})) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  refine ⟨_, hν, fun z => ?_, ?_⟩
  · have hs : MeasurableSet {t : {b : ℝ // 0 ≤ b} | t.1 = z} :=
      measurable_subtype_coe (measurableSet_singleton z)
    rw [Measure.map_apply hm hs]
    refine measure_eq_zero_iff_ae_notMem.2 ((unitLaw_ae z).mono fun u hu h => hu.2 ?_)
    exact (unitClamp_of_mem hu.1.1.le hu.1.2.le).symm.trans h
  · refine Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
      ((ae_map_iff hm.aemeasurable (measurableSet_le measurable_subtype_coe.norm
        measurable_const)).2 (Filter.Eventually.of_forall fun u => ?_))
    rw [Real.norm_of_nonneg (unitClamp_mem u).1]
    exact (unitClamp_mem u).2

/-- **p. 206** (Krishna): "with multiunit demands, only the Vickrey auction is generally efficient".
The Vickrey auction is efficient for all values. The equilibrium of the uniform-price auction in
Example 13.1 is inefficient with positive probability, and so the allocation rules differ. -/
theorem claim_14_multiunit_inefficient :
    (∀ x : Fin 2 → valueSet 1 2, ∀ S, IsWinning (fun j => (x j).1) S →
      IsEfficientAlloc (fun j => (x j).1) (units S)) ∧
    ¬ ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ S,
      IsWinning (fun j => (zeroSecond (x j)).1) S → IsEfficientAlloc (fun j => (x j).1) (units S) :=
  ⟨fun x _ hS => proposition_13_2 (fun _ => valueBid) x hS, example_13_1_inefficient⟩

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Outcomes with two units and two bidders

Tools for the examples on Krishna, *Auction Theory*, p. 206 ("no general ranking of the revenues can
be obtained").

* `sweep_units`, `sweep_revenue`: the outcome if one bidder outbids the other one on both units.
* `flatBid`, `flat_revenue`: the revenues if both bidders submit the same bid for the two units.
* `discriminatory_interim_le`: a bound on the expected payoff from any bids in the discriminatory
  auction, for any numbers of units and bidders.
* `uniform_deviation_le`: a bound on the payoff from any bids in the uniform-price auction.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

theorem rival_ne : ∀ i : Fin 2, i + 1 ≠ i ∧ i + 1 + 1 = i ∧ ∀ l, l = i ∨ l = i + 1 := by decide

theorem competing_two (b : Fin 2 → BidVec 2) (i : Fin 2) (k : Fin 2) :
    competing (fun j => (b j).1) i k = (b (i + 1)).1 k :=
  competing_of_two (fun j => (b j).2.1) (rival_ne i).1 (rival_ne i).2.2 k

theorem totalValue_two (y : Fin 2 → ℝ) : totalValue y 0 = 0 ∧ totalValue y 1 = y 0 ∧
    totalValue y 2 = y 0 + y 1 := by
  simp [totalValue, Fin.sum_univ_two]

/-- If the second bid of bidder `i` exceeds the first bid of the rival, he wins both units, and the
price in the uniform-price auction is the first bid of the rival. -/
theorem sweep_units (b : Fin 2 → BidVec 2) (i : Fin 2) (h : (b (i + 1)).1 0 < (b i).1 1) :
    (∀ S, IsWinning (fun j => (b j).1) S → units S i = 2 ∧ units S (i + 1) = 0) ∧
      clearingPrice (fun j => (b j).1) = (b (i + 1)).1 0 := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  have h1 : ∀ S, IsWinning (fun j => (b j).1) S → units S i = 2 := by
    refine (claim_12_units_iff _ hb i le_rfl).2 ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [competing_two]
      exact h
    · exact absurd k.2 (by omega)
  have h2 : ∀ S, IsWinning (fun j => (b j).1) S → units S (i + 1) = 0 := fun S hS => by
    have h3 := sum_units S
    have h4 := h1 S hS
    rw [hS.card, Fin.sum_univ_two] at h3
    revert h4 h3
    fin_cases i
    · change units S 0 + units S 1 = 2 → units S 0 = 2 → units S 1 = 0
      omega
    · change units S 0 + units S 1 = 2 → units S 1 = 2 → units S 0 = 0
      omega
  refine ⟨fun S hS => ⟨h1 S hS, h2 S hS⟩, ?_⟩
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  exact ((claim_12_price_a hb hS (i := i) (k := 1) (h1 S hS)).2 rfl).trans (competing_two b i _)

theorem sum_two (f : Fin 2 → ℝ) (i : Fin 2) : ∑ j, f j = f i + f (i + 1) := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm _ _

/-- The revenues in the three auctions if bidder `i` wins both units. -/
theorem sweep_revenue (b : Fin 2 → BidVec 2) (i : Fin 2) (h : (b (i + 1)).1 0 < (b i).1 1) :
    ∑ j, (ofFormat (discriminatory (Fin 2) 2)).pay b j = (b i).1 0 + (b i).1 1 ∧
      ∑ j, (ofFormat (uniformPrice (Fin 2) 2)).pay b j = 2 * (b (i + 1)).1 0 ∧
        ∑ j, (ofFormat (vickrey (Fin 2) 2)).pay b j = (b (i + 1)).1 0 + (b (i + 1)).1 1 := by
  obtain ⟨hu, hp⟩ := sweep_units b i h
  have h1 : ∀ A : MultiunitFormat (Fin 2) 2, (ofFormat A).pay b i = A.pay (fun j => (b j).1) i 2 ∧
      (ofFormat A).pay b (i + 1) = A.pay (fun j => (b j).1) (i + 1) 0 := fun A =>
    ⟨tieAverage_eq fun S hS => by rw [(hu S hS).1], tieAverage_eq fun S hS => by rw [(hu S hS).2]⟩
  have h0 := pay_zero (fun j => (b j).1) (i + 1)
  rw [sum_two _ i, sum_two _ i, sum_two _ i, (h1 _).1, (h1 _).2, (h1 _).1, (h1 _).2, (h1 _).1,
    (h1 _).2, h0.1, h0.2.1, h0.2.2, add_zero, add_zero, add_zero]
  refine ⟨(totalValue_two _).2.2, ?_, ?_⟩
  · change ((2 : ℕ) : ℝ) * clearingPrice _ = _
    rw [hp, Nat.cast_ofNat]
  · change totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) 2 = _
    rw [(totalValue_two _).2.2, competing_two, competing_two]
    exact add_comm _ _

/-! ### Flat demands -/

/-- The same bid `z` for both units. -/
def flatBid (z : {z : ℝ // 0 ≤ z}) : BidVec 2 := ⟨fun _ => z.1, fun _ _ _ => le_rfl, fun _ => z.2⟩

theorem measurable_flatBid : Measurable flatBid :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ => measurable_subtype_coe)

/-- If both bidders submit flat demands, both units are sold at the higher bid in the discriminatory
auction, and at the lower bid in the other two auctions. Ties do not matter. -/
theorem flat_revenue (z : Fin 2 → {z : ℝ // 0 ≤ z}) :
    ∑ j, (ofFormat (discriminatory (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * max (z 0).1 (z 1).1 ∧
      ∑ j, (ofFormat (uniformPrice (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * min (z 0).1 (z 1).1 ∧
      ∑ j, (ofFormat (vickrey (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * min (z 0).1 (z 1).1 := by
  rcases lt_trichotomy (z 0).1 (z 1).1 with h | h | h
  · obtain ⟨h1, h2, h3⟩ := sweep_revenue (fun j => flatBid (z j)) 1 h
    rw [h1, h2, h3, max_eq_right h.le, min_eq_left h.le]
    change (z 1).1 + (z 1).1 = _ ∧ 2 * (z 0).1 = _ ∧ (z 0).1 + (z 0).1 = _
    refine ⟨?_, rfl, ?_⟩ <;> ring
  · have hz : ∀ j, (z j).1 = (z 0).1 := Fin.forall_fin_two.2 ⟨rfl, h.symm⟩
    set b : Fin 2 → Fin 2 → ℝ := fun j => (flatBid (z j)).1 with hb
    have hsum : ∀ S, IsWinning b S → (units S 0 : ℝ) + units S 1 = 2 := fun S hS => by
      have h3 := sum_units S
      rw [hS.card, Fin.sum_univ_two] at h3
      exact_mod_cast h3
    have hflat : ∀ (c : ℝ) (n : ℕ), n ≤ 2 → totalValue (fun _ : Fin 2 => c) n = n * c :=
      fun c n hn => by rw [totalValue_eq_sum_fin _ hn]; simp
    have key : ∀ A : MultiunitFormat (Fin 2) 2, (∀ j, ∀ n ≤ 2, A.pay b j n = n * (z 0).1) →
        ∑ j, (ofFormat A).pay (fun j => flatBid (z j)) j = 2 * (z 0).1 := fun A hA => by
      change ∑ j, tieAverage b (fun S => A.pay b j (units S j)) = _
      rw [← tieAverage_sum]
      refine tieAverage_eq fun S hS => ?_
      rw [Fin.sum_univ_two, hA _ _ (units_le S 0), hA _ _ (units_le S 1), ← add_mul, hsum S hS]
    rw [← h, max_self, min_self]
    refine ⟨key _ fun j n hn => ?_, key _ fun j n hn => ?_, key _ fun j n hn => ?_⟩
    · change totalValue (fun _ : Fin 2 => (z j).1) n = _
      rw [hz j, hflat _ _ hn]
    · change (n : ℝ) * clearingPrice b = _
      obtain ⟨j', k, hk⟩ := exists_eq_clearingPrice two_pos b
      rw [← hk]
      change (n : ℝ) * (z j').1 = _
      rw [hz j']
    · have hc : (fun k : Fin 2 => competing b j (Fin.rev k)) = fun _ => (z 0).1 := funext fun k =>
        (competing_two (fun j => flatBid (z j)) j _).trans (hz _)
      change totalValue (fun k : Fin 2 => competing b j (Fin.rev k)) n = _
      rw [hc, hflat _ _ hn]
  · obtain ⟨h1, h2, h3⟩ := sweep_revenue (fun j => flatBid (z j)) 0 h
    rw [h1, h2, h3, max_eq_left h.le, min_eq_right h.le]
    change (z 0).1 + (z 0).1 = _ ∧ 2 * (z 1).1 = _ ∧ (z 1).1 + (z 1).1 = _
    refine ⟨?_, rfl, ?_⟩ <;> ring

/-! ### Bounds on payoffs from deviations -/

/-- The expected payoff in the discriminatory auction is at most the sum over the units of
`P(c ≤ b_k) max {x_k - b_k, 0}`: ties are resolved in favour of the bidder if he gains. -/
theorem discriminatory_interim_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val β : ∀ i, X i → BidVec K}
    (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i)
    (a : BidVec K) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t a ≤
      ∑ l, (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ a.1 l} *
        max ((val i t).1 l - a.1 l) 0 := by
  have hm := fun l => measurable_rivalBid hβ i (Fin.rev l)
  have g := fun l => integral_bidGain (P := Measure.pi μ) (hm l) ((val i t).1 l) (a.1 l)
  have u := fun l => integral_unitTie (P := Measure.pi μ) (hm l) ((val i t).1 l) (a.1 l)
  rw [interim_eq_integral discriminatory_isMeasurable μ hval hβ]
  refine (integral_mono (integrable_discriminatory_payoff μ hβ i (val i t) a)
    (integrable_finsetSum Finset.univ fun l _ => (g l).1.add (u l).1) fun x => ?_).trans ?_
  · refine (discriminatory_payoff_le_units (bidsWith_antitone (playAt β x) i a) i _).trans ?_
    refine le_of_eq ?_
    simp only [competing_bidsWith, bidsWith_self]
    rfl
  · rw [integral_finsetSum _ fun l _ => (g l).1.add (u l).1]
    refine Finset.sum_le_sum fun l _ => ?_
    change ∫ x, (bidGain _ _ _ + unitTie _ _ _) ∂_ ≤ _
    rw [integral_add (g l).1 (u l).1, (g l).2, (u l).2]
    have h1 : (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ a.1 l} =
        (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} +
          (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x = a.1 l} := by
      have hd : Disjoint {x | rivalBid β i (Fin.rev l) x < a.1 l}
          {x | rivalBid β i (Fin.rev l) x = a.1 l} :=
        Set.disjoint_left.2 fun x (h1 : rivalBid β i (Fin.rev l) x < a.1 l)
          (h2 : rivalBid β i (Fin.rev l) x = a.1 l) => h1.ne h2
      rw [← measureReal_union hd (hm l (measurableSet_singleton _))]
      congr 1
      ext x
      exact le_iff_lt_or_eq (a := rivalBid β i (Fin.rev l) x) (b := a.1 l)
    rw [h1, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) measureReal_nonneg) le_rfl

/-- In the uniform-price auction for two units, a bidder who wins one unit pays at least the second
bid of the rival, and a bidder who wins two units pays at least his first bid for each of them. -/
theorem uniform_deviation_le (b : Fin 2 → BidVec 2) (i : Fin 2) (x : Fin 2 → ℝ) {M : ℝ}
    (h0 : 0 ≤ M) (h1 : x 0 - (b (i + 1)).1 1 ≤ M)
    (h2 : x 0 + x 1 - 2 * (b (i + 1)).1 0 ≤ M) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (b j).1) i (totalValue x) ≤ M := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  refine tieAverage_le fun S hS => ?_
  change totalValue x (units S i) - (units S i : ℝ) * clearingPrice (fun j => (b j).1) ≤ M
  have h3 := sum_units S
  have h4 : units S i + units S (i + 1) = 2 := by
    rw [hS.card, Fin.sum_univ_two] at h3
    fin_cases i
    exacts [h3, (add_comm _ _).trans h3]
  have h5 := units_le S i
  obtain ⟨t0, t1, t2⟩ := totalValue_two x
  generalize hn : units S i = n at *
  interval_cases n
  · rw [t0]
    simpa using h0
  · have h6 := hS.le_clearingPrice hb (i := i + 1) (k := 1) (by change units S (i + 1) ≤ 1; omega)
    rw [t1, Nat.cast_one, one_mul]
    linarith
  · have h6 := hS.le_clearingPrice hb (i := i + 1) (k := 0) (by change units S (i + 1) ≤ 0; omega)
    rw [t2, Nat.cast_ofNat]
    linarith

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An example in which the Vickrey auction has the lowest revenue

Krishna, *Auction Theory*, p. 206: "no general ranking of the revenues can be obtained - depending
on the distribution of values one or the other auction may be superior". The book gives no example
here. This one has two units and two bidders, one of whom is strong: his values are uniform on
`[5, 6] × [4, 5]`, and those of the weak bidder are uniform on `[1, 2] × [0, 1]`.

* `strong_uniform_equilibrium`, `strong_vickrey_equilibrium`: truthful bidding is an equilibrium of
  the uniform-price and of the Vickrey auction.
* `strong_discriminatory_equilibrium`: in the discriminatory auction, the strong bidder bids `2` for
  each unit and the weak bidder bids truthfully.
* `strong_revenue`: the expected revenues are `4` in the discriminatory, `3` in the uniform-price
  and `2` in the Vickrey auction.

In all three equilibria the strong bidder wins both units, so the allocation is the same, and the
differences are the constants of Proposition 14.1: they come from the payment of the strong bidder
at his lowest values, which are not `0`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Values and strategies -/

/-- The values `(p + U_1, q + U_2)`, with `p ≥ q + 1`. -/
noncomputable def shiftedValue (p q : ℝ) (hq : 0 ≤ q) (hp : q + 1 ≤ p) (u : ℝ × ℝ) : BidVec 2 :=
  ⟨![p + unitClamp u.1, q + unitClamp u.2], by
    have h1 := unitClamp_mem u.1
    have h2 := unitClamp_mem u.2
    refine ⟨Fin.antitone_iff_succ_le.2 fun k => ?_,
      Fin.forall_fin_two.2 ⟨add_nonneg (by linarith) h1.1, add_nonneg hq h2.1⟩⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    change q + unitClamp u.2 ≤ p + unitClamp u.1
    linarith⟩

theorem measurable_shiftedValue (p q : ℝ) (hq : 0 ≤ q) (hp : q + 1 ≤ p) :
    Measurable (shiftedValue p q hq hp) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [(measurable_unitClamp.comp measurable_fst).const_add p,
    (measurable_unitClamp.comp measurable_snd).const_add q]

/-- The values of the strong bidder `0`, uniform on `[5, 6] × [4, 5]`, and of the weak bidder `1`,
uniform on `[1, 2] × [0, 1]`. -/
noncomputable def strongValue (i : Fin 2) : ℝ × ℝ → BidVec 2 :=
  if i = 0 then shiftedValue 5 4 (by norm_num) (by norm_num)
  else shiftedValue 1 0 le_rfl (by norm_num)

/-- The equilibrium in the discriminatory auction: the strong bidder bids `(2, 2)`, and the weak
bidder bids his values. -/
noncomputable def strongBid (i : Fin 2) : ℝ × ℝ → BidVec 2 :=
  if i = 0 then fun _ => flatBid ⟨2, by norm_num⟩ else shiftedValue 1 0 le_rfl (by norm_num)

theorem measurable_strongValue (i : Fin 2) : Measurable (strongValue i) := by
  unfold strongValue
  split_ifs <;> exact measurable_shiftedValue _ _ _ _

theorem measurable_strongBid (i : Fin 2) : Measurable (strongBid i) := by
  unfold strongBid
  split_ifs
  exacts [measurable_const, measurable_shiftedValue _ _ _ _]

/-- The distribution of the pair of signals of a bidder. -/
noncomputable def pairLaw : Measure (ℝ × ℝ) := unitLaw.prod unitLaw

theorem pairLaw_prob : IsProbabilityMeasure pairLaw :=
  have := unitLaw_prob
  inferInstanceAs (IsProbabilityMeasure (unitLaw.prod unitLaw))

theorem strongValue_bounds (u : ℝ × ℝ) : (5 ≤ (strongValue 0 u).1 0 ∧ 4 ≤ (strongValue 0 u).1 1) ∧
    ((1 ≤ (strongValue 1 u).1 0 ∧ (strongValue 1 u).1 0 ≤ 2) ∧
      0 ≤ (strongValue 1 u).1 1 ∧ (strongValue 1 u).1 1 ≤ 1) := by
  have h1 := unitClamp_mem u.1
  have h2 := unitClamp_mem u.2
  change (5 ≤ 5 + unitClamp u.1 ∧ 4 ≤ 4 + unitClamp u.2) ∧
    ((1 ≤ 1 + unitClamp u.1 ∧ 1 + unitClamp u.1 ≤ 2) ∧
      0 ≤ 0 + unitClamp u.2 ∧ 0 + unitClamp u.2 ≤ 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### Equilibria -/

theorem strong_sweep (x : Fin 2 → ℝ × ℝ) :
    (playAt strongValue x (0 + 1)).1 0 < (playAt strongValue x 0).1 1 := by
  have h1 := (strongValue_bounds (x 0)).1.2
  have h2 := (strongValue_bounds (x 1)).2.1.2
  change (strongValue 1 (x 1)).1 0 < (strongValue 0 (x 0)).1 1
  linarith

/-- The payoffs in the uniform-price auction if both bid truthfully. -/
theorem strong_uniform_payoff (x : Fin 2 → ℝ × ℝ) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (playAt strongValue x j).1) 0
        (totalValue (strongValue 0 (x 0)).1) =
      (strongValue 0 (x 0)).1 0 + (strongValue 0 (x 0)).1 1 - 2 * (strongValue 1 (x 1)).1 0 ∧
    (uniformPrice (Fin 2) 2).payoff (fun j => (playAt strongValue x j).1) 1
        (totalValue (strongValue 1 (x 1)).1) = 0 := by
  obtain ⟨hu, hp⟩ := sweep_units (playAt strongValue x) 0 (strong_sweep x)
  constructor
  · rw [MultiunitFormat.payoff_eq_of_units _ fun S hS => (hu S hS).1, (totalValue_two _).2.2]
    change _ - ((2 : ℕ) : ℝ) * clearingPrice _ = _
    rw [hp, Nat.cast_ofNat]
    rfl
  · have hu1 : ∀ S, IsWinning (fun j => (playAt strongValue x j).1) S → units S 1 = 0 :=
      fun S hS => (hu S hS).2
    rw [MultiunitFormat.payoff_eq_of_units _ hu1, (totalValue_two _).1,
      (pay_zero _ _).2.1, sub_zero]

/-- Truthful bidding is an ex post equilibrium of the uniform-price auction in this example. -/
theorem strong_uniform_equilibrium (S : SignalStructure fun _ : Fin 2 => ℝ × ℝ) :
    ((ofFormat (uniformPrice (Fin 2) 2)).game S strongValue).IsExPost strongValue := by
  rw [ofFormat_game]
  have hbid : Measurable fun (x : Fin 2 → ℝ × ℝ) j => (strongValue j (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((measurable_strongValue j).comp (measurable_pi_apply j))
  have h0 : ∀ x : Fin 2 → ℝ × ℝ, 0 ≤ (strongValue 0 (x 0)).1 0 + (strongValue 0 (x 0)).1 1 -
      2 * (strongValue 1 (x 1)).1 0 := fun x => by
    have h1 := (strongValue_bounds (x 0)).1
    have h2 := (strongValue_bounds (x 1)).2.1.2
    linarith [h1.1, h1.2]
  refine noRegret_isExPost (C := fun i t => (strongValue i t).1 0 + (strongValue i t).1 1)
    (fun i x a => ?_) (fun i => ?_) (fun i x => ?_) fun i x => ?_
  · have hdev := fun M h0 h1 h2 => uniform_deviation_le (M := M)
      (Function.update (playAt strongValue x) i a) i (strongValue i (x i)).1 h0 h1 h2
    rw [Function.update_of_ne (rival_ne i).1] at hdev
    have h1 := strongValue_bounds (x 0)
    have h2 := strongValue_bounds (x 1)
    revert i a
    refine Fin.forall_fin_two.2 ⟨fun a hdev => ?_, fun a hdev => ?_⟩
    · refine le_of_le_of_eq (hdev _ (h0 x) ?_ le_rfl) (strong_uniform_payoff x).1.symm
      change _ - (strongValue 1 (x 1)).1 1 ≤ _
      linarith [h1.1.2, h2.2.1.2, h2.2.2.1]
    · refine le_of_le_of_eq (hdev _ le_rfl ?_ ?_) (strong_uniform_payoff x).2.symm
      · change (strongValue 1 (x 1)).1 0 - (strongValue 0 (x 0)).1 1 ≤ 0
        linarith [h1.1.2, h2.2.1.2]
      · change (strongValue 1 (x 1)).1 0 + (strongValue 1 (x 1)).1 1 -
          2 * (strongValue 0 (x 0)).1 0 ≤ 0
        linarith [h1.1.1, h2.2.1.2, h2.2.2.2]
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · revert i
    exact Fin.forall_fin_two.2 ⟨(h0 x).trans_eq (strong_uniform_payoff x).1.symm,
      (strong_uniform_payoff x).2.ge⟩
  · have h1 := (strongValue_bounds (x 1)).2
    revert i
    refine Fin.forall_fin_two.2 ⟨(strong_uniform_payoff x).1.trans_le ?_,
      (strong_uniform_payoff x).2.trans_le ?_⟩
    · linarith [h1.1.1]
    · linarith [h1.1.1, h1.2.1]

/-- Truthful bidding is an equilibrium, in dominant strategies, of the Vickrey auction. -/
theorem strong_vickrey_equilibrium (S : SignalStructure fun _ : Fin 2 => ℝ × ℝ) :
    ((ofFormat (vickrey (Fin 2) 2)).game S strongValue).IsDominantEq strongValue ∧
      ((ofFormat (vickrey (Fin 2) 2)).game S strongValue).IsExPost strongValue := by
  rw [ofFormat_game]
  exact ⟨proposition_13_1 _ _, proposition_13_1_exPost _ _ measurable_strongValue⟩

/-- The weak bidder bids less than `2`, almost surely. -/
theorem weak_lt_two : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), (strongBid 1 (x 1)).1 0 < 2 := by
  have := unitLaw_prob
  have := pairLaw_prob
  have h1 : ∀ᵐ u ∂pairLaw, u.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae ((unitLaw_ae 0).mono fun u hu => hu.1.2)
  refine (measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1).quasiMeasurePreserving.ae
    (p := fun u => (strongBid 1 u).1 0 < 2) (h1.mono fun u hu => ?_)
  change 1 + unitClamp u.1 < 2
  have h2 : unitClamp u.1 < 1 := max_lt one_pos ((min_le_left _ _).trans_lt hu)
  linarith

/-- In the discriminatory auction it is an equilibrium that the strong bidder bids `2` for each unit
and the weak bidder bids his values, for all types and against all bid vectors. A strong bidder who
wants to win the second unit, with a value of at least `4` for it, bids `2`, and because bids are
decreasing he then has to bid at least `2` for the first unit, too. -/
theorem strong_discriminatory_equilibrium :
    haveI := pairLaw_prob
    ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
      strongValue).IsBNE strongBid := by
  have := unitLaw_prob
  have := pairLaw_prob
  rw [ofFormat_game]
  refine Fin.forall_fin_two.2 ⟨fun t a => ?_, fun t a => ?_⟩
  · -- the strong bidder
    set x₀ := (strongValue 0 t).1 0 with hx₀
    set x₁ := (strongValue 0 t).1 1 with hx₁
    obtain ⟨h5, h4⟩ := (strongValue_bounds t).1
    have hown : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ => pairLaw)
        strongValue).interim strongBid 0 t (strongBid 0 t) = x₀ + x₁ - 4 := by
      rw [interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
        measurable_strongBid]
      have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), (discriminatory (Fin 2) 2).payoff
          (bidsWith (playAt strongBid x) 0 (strongBid 0 t)) 0 (totalValue (strongValue 0 t).1) =
            x₀ + x₁ - 4 := by
        filter_upwards [weak_lt_two] with x hx
        have h2 := sweep_units (Function.update (playAt strongBid x) 0 (strongBid 0 t)) 0 hx
        have h3 : ∀ S, IsWinning (bidsWith (playAt strongBid x) 0 (strongBid 0 t)) S →
            units S 0 = 2 := fun S hS => (h2.1 S hS).1
        rw [MultiunitFormat.payoff_eq_of_units _ h3, (totalValue_two _).2.2]
        change x₀ + x₁ - totalValue (bidsWith (playAt strongBid x) 0 (strongBid 0 t) 0) 2 = _
        rw [bidsWith_self, (totalValue_two _).2.2]
        change x₀ + x₁ - (2 + 2) = _
        norm_num
      rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
    rw [hown]
    refine (discriminatory_interim_le _ measurable_strongValue measurable_strongBid 0 t a).trans ?_
    rw [Fin.sum_univ_two]
    have ha : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    have ha1 := a.2.2 1
    have hq0 : (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 0) x ≤ a.1 0} ≤ 1 := measureReal_le_one
    have hq1 : (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ≤ 1 := measureReal_le_one
    have hq2 : a.1 1 < 2 → (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ≤ max (a.1 1 - 1) 0 := fun hlt => by
      have h1 : {x : Fin 2 → ℝ × ℝ | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ⊆
          (fun x : Fin 2 → ℝ × ℝ => (x 1).1) ⁻¹' Set.Iic (max (a.1 1 - 1) 0) := fun x hx => by
        have h2 : (strongBid 1 (x 1)).1 0 ≤ a.1 1 :=
          (competing_two (fun j => strongBid j (x j)) 0 _).symm.trans_le hx
        have h3 : 1 + unitClamp (x 1).1 ≤ a.1 1 := h2
        exact (le_of_unitClamp_le (by linarith) (by linarith : unitClamp (x 1).1 ≤ a.1 1 - 1)).trans
          (le_max_left _ _)
      have hmp : MeasurePreserving (fun x : Fin 2 → ℝ × ℝ => (x 1).1)
          (Measure.pi fun _ => pairLaw) unitLaw :=
        measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1)
      refine (measureReal_mono h1).trans_eq ?_
      rw [measureReal_def, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
      exact unitLaw_Iic ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
    have hq1' : 0 ≤ (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} := measureReal_nonneg
    set q₀ := (Measure.pi fun _ : Fin 2 => pairLaw).real
      {x | rivalBid strongBid 0 (Fin.rev 0) x ≤ a.1 0}
    set q₁ := (Measure.pi fun _ : Fin 2 => pairLaw).real
      {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1}
    have h1 : q₀ * max (x₀ - a.1 0) 0 ≤ max (x₀ - a.1 1) 0 :=
      (mul_le_of_le_one_left (le_max_right _ _) hq0).trans
        (max_le_max (by linarith) le_rfl)
    change q₀ * max (x₀ - a.1 0) 0 + q₁ * max (x₁ - a.1 1) 0 ≤ _
    rcases lt_or_ge (a.1 1) 2 with h | h
    · have h2 := hq2 h
      rw [max_eq_left (by linarith : 0 ≤ x₀ - a.1 1)] at h1
      rw [max_eq_left (by linarith : 0 ≤ x₁ - a.1 1)]
      rcases le_or_gt (a.1 1) 1 with h3 | h3
      · rw [max_eq_right (by linarith)] at h2
        rw [le_antisymm h2 hq1', zero_mul]
        linarith
      · rw [max_eq_left (by linarith)] at h2
        have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x₁ - a.1 1)
        nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - a.1 1) (by linarith : 0 ≤ x₁ - 2 - a.1 1)]
    · have h2 : q₁ * max (x₁ - a.1 1) 0 ≤ max (x₁ - a.1 1) 0 :=
        mul_le_of_le_one_left (le_max_right _ _) hq1
      have h3 : max (x₀ - a.1 1) 0 ≤ x₀ - 2 := max_le (by linarith) (by linarith)
      have h4 : max (x₁ - a.1 1) 0 ≤ x₁ - 2 := max_le (by linarith) (by linarith)
      linarith
  · -- the weak bidder
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (strongValue_bounds t).2
    rw [interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
      measurable_strongBid, interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
        measurable_strongBid]
    refine (integral_nonpos fun x => ?_).trans (integral_nonneg fun x => ?_)
    · change (discriminatory (Fin 2) 2).payoff (bidsWith (playAt strongBid x) 1 a) 1
        (totalValue (strongValue 1 t).1) ≤ 0
      rw [discriminatory_payoff_eq]
      refine tieAverage_le fun S hS => Finset.sum_nonpos fun k _ => ?_
      split_ifs with hk
      · have h5 := hS.competing_le (bidsWith_antitone (playAt strongBid x) 1 a) hk
        have h6 : competing (bidsWith (playAt strongBid x) 1 a) 1 (Fin.rev k) = 2 :=
          (competing_bidsWith strongBid 1 a x _).trans
            (competing_two (fun j => strongBid j (x j)) 1 _)
        rw [h6] at h5
        have h7 : (strongValue 1 t).1 k ≤ 2 := ((strongValue 1 t).2.1 (Fin.zero_le k)).trans h2
        change (strongValue 1 t).1 k - bidsWith (playAt strongBid x) 1 a 1 k ≤ 0
        linarith
      · exact le_rfl
    · change 0 ≤ (discriminatory (Fin 2) 2).payoff
        (bidsWith (playAt strongBid x) 1 (strongBid 1 t)) 1 (totalValue (strongValue 1 t).1)
      rw [discriminatory_payoff_eq]
      refine le_tieAverage fun S _ => Finset.sum_nonneg fun k _ => ?_
      rw [bidsWith_self]
      change 0 ≤ if _ then (strongValue 1 t).1 k - (strongValue 1 t).1 k else 0
      rw [sub_self, ite_self]

/-! ### Revenues -/

theorem pairLaw_mean : Integrable (fun u : ℝ × ℝ => unitClamp u.1) pairLaw ∧
    Integrable (fun u : ℝ × ℝ => unitClamp u.2) pairLaw ∧
      ∫ u, unitClamp u.1 ∂pairLaw = 1 / 2 ∧ ∫ u, unitClamp u.2 ∂pairLaw = 1 / 2 := by
  have := unitLaw_prob
  have := pairLaw_prob
  have hb : ∀ {f : ℝ × ℝ → ℝ}, Measurable f → Integrable (fun u => unitClamp (f u)) pairLaw :=
    fun {f} hf => Integrable.of_bound (measurable_unitClamp.comp hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (unitClamp_mem _).1]
        exact (unitClamp_mem _).2)
  have hm : ∫ u, unitClamp u ∂unitLaw = 1 / 2 := by
    rw [unitLaw_integral, intervalIntegral.integral_congr (g := fun u => u) fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact unitClamp_of_mem hu.1 hu.2, integral_id]
    norm_num
  have hs := measurable_unitClamp.aestronglyMeasurable (μ := unitLaw)
  refine ⟨hb measurable_fst, hb measurable_snd, ?_, ?_⟩
  · have h1 : MeasurePreserving Prod.fst pairLaw unitLaw := measurePreserving_fst
    rw [← hm, ← h1.map_eq, integral_map h1.measurable.aemeasurable (by rwa [h1.map_eq])]
  · have h1 : MeasurePreserving Prod.snd pairLaw unitLaw := measurePreserving_snd
    rw [← hm, ← h1.map_eq, integral_map h1.measurable.aemeasurable (by rwa [h1.map_eq])]

/-- **p. 206** (Krishna), "one or the other auction may be superior": here the expected revenues are
`4` in the discriminatory auction, `3` in the uniform-price auction and `2` in the Vickrey
auction. -/
theorem strong_revenue :
    expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => pairLaw) strongBid = 4 ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue = 3 ∧
        expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => pairLaw) strongValue = 2 := by
  have := pairLaw_prob
  obtain ⟨i1, i2, m1, m2⟩ := pairLaw_mean
  have hev : ∀ g : ℝ × ℝ → ℝ, Integrable g pairLaw →
      ∫ x : Fin 2 → ℝ × ℝ, g (x 1) ∂(Measure.pi fun _ => pairLaw) = ∫ u, g u ∂pairLaw :=
    fun g hg => by
      have h1 := measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1
      have h2 := integral_map (f := g) h1.measurable.aemeasurable
        (by rw [h1.map_eq]; exact hg.aestronglyMeasurable)
      rw [h1.map_eq] at h2
      exact h2.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), ∑ i,
        (ofFormat (discriminatory (Fin 2) 2)).pay (playAt strongBid x) i = 4 := by
      filter_upwards [weak_lt_two] with x hx
      rw [(sweep_revenue (playAt strongBid x) 0 hx).1]
      change (2 : ℝ) + 2 = 4
      norm_num
    rw [expRevenue, integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  · have h1 : ∀ x : Fin 2 → ℝ × ℝ, ∑ i, (ofFormat (uniformPrice (Fin 2) 2)).pay
        (playAt strongValue x) i = 2 * (1 + unitClamp (x 1).1) := fun x =>
      (sweep_revenue (playAt strongValue x) 0 (strong_sweep x)).2.1
    rw [expRevenue, integral_congr_ae (Filter.Eventually.of_forall h1),
      hev (fun u => 2 * (1 + unitClamp u.1)) (((integrable_const _).add i1).const_mul 2),
      integral_const_mul, integral_add (integrable_const _) i1, integral_const, probReal_univ,
      one_smul, m1]
    norm_num
  · have h1 : ∀ x : Fin 2 → ℝ × ℝ, ∑ i, (ofFormat (vickrey (Fin 2) 2)).pay
        (playAt strongValue x) i = (1 + unitClamp (x 1).1) + (0 + unitClamp (x 1).2) := fun x =>
      (sweep_revenue (playAt strongValue x) 0 (strong_sweep x)).2.2
    have i3 : Integrable (fun u : ℝ × ℝ => 1 + unitClamp u.1) pairLaw :=
      (integrable_const _).add i1
    have i4 : Integrable (fun u : ℝ × ℝ => 0 + unitClamp u.2) pairLaw :=
      (integrable_const _).add i2
    rw [expRevenue, integral_congr_ae (Filter.Eventually.of_forall h1),
      hev (fun u => (1 + unitClamp u.1) + (0 + unitClamp u.2)) (i3.add i4),
      integral_add i3 i4, integral_add (integrable_const _) i1,
      integral_add (integrable_const _) i2,
      integral_const, integral_const, probReal_univ, one_smul, one_smul, m1, m2]
    norm_num

end Krishna.MultiunitRevenue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An example in which the discriminatory auction has the lowest revenue

Krishna, *Auction Theory*, p. 206: "no general ranking of the revenues can be obtained - depending
on the distribution of values one or the other auction may be superior". This is the second example
for this claim. There are two units and two bidders with flat demands: a bidder with the value `v`
has the marginal values `(v, v)`. With `S` and `U` independent and uniform on `[0, 1]`, the values
are `v_0 = 1 + 2 S²` and `v_1 = 3 max {2 U - 1, 0}`, so that `v_1 = 0` with probability `1/2`.

* `flat_uniform_equilibrium`: with flat demands truthful bidding is an equilibrium of the
  uniform-price auction, for all distributions.
* `flat_discriminatory_equilibrium`: in the discriminatory auction it is an equilibrium to bid `S²`
  and `max {2 U - 1, 0}` for both units, for all types with `S > 0`. For `S = 0` the bid `0` is tied
  with the bid of the types `U ≤ 1/2`.
* `flat_example_revenue`: the expected revenues are `103/90` in the Vickrey and in the uniform-price
  auction, and only `14/15` in the discriminatory auction.
* `claim_14_no_ranking`: all three examples together.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Flat demands in general -/

theorem flat_uniform_payoff (z : Fin 2 → {z : ℝ // 0 ≤ z}) (i : Fin 2) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (flatBid (z j)).1) i (totalValue (flatBid (z i)).1) =
      2 * max ((z i).1 - (z (i + 1)).1) 0 := by
  have hb : ∀ j, Antitone (flatBid (z j)).1 := fun j => (flatBid (z j)).2.1
  have hle := le_max_left ((z i).1 - (z (i + 1)).1) 0
  have h0 := le_max_right ((z i).1 - (z (i + 1)).1) 0
  refine le_antisymm (uniform_deviation_le (fun j => flatBid (z j)) i _ (by linarith) ?_ ?_) ?_
  · change (z i).1 - (z (i + 1)).1 ≤ _
    linarith
  · change (z i).1 + (z i).1 - 2 * (z (i + 1)).1 ≤ _
    linarith
  · rcases le_or_gt (z i).1 (z (i + 1)).1 with h | h
    · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
      exact uniformPrice_payoff_nonneg hb fun _ => le_rfl
    · obtain ⟨h1, h2⟩ := sweep_units (fun j => flatBid (z j)) i h
      have h3 : ∀ S, IsWinning (fun j => (flatBid (z j)).1) S → units S i = 2 := fun S hS =>
        (h1 S hS).1
      rw [MultiunitFormat.payoff_eq_of_units _ h3, (totalValue_two _).2.2,
        max_eq_left (sub_pos.2 h).le]
      change _ ≤ (z i).1 + (z i).1 - ((2 : ℕ) : ℝ) * clearingPrice _
      rw [h2, Nat.cast_ofNat]
      change _ ≤ (z i).1 + (z i).1 - 2 * (z (i + 1)).1
      linarith

/-- With flat demands truthful bidding is an ex post equilibrium of the uniform-price auction for
two units and two bidders. -/
theorem flat_uniform_equilibrium {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]
    (S : SignalStructure X) {v : ∀ i, X i → {z : ℝ // 0 ≤ z}} (hv : ∀ i, Measurable (v i)) :
    ((ofFormat (uniformPrice (Fin 2) 2)).game S fun i t => flatBid (v i t)).IsExPost
      fun i t => flatBid (v i t) := by
  rw [ofFormat_game]
  have hbid : Measurable fun (x : ∀ i, X i) j => (flatBid (v j (x j))).1 :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp
      (measurable_flatBid.comp ((hv j).comp (measurable_pi_apply j)))
  have hp := fun (x : ∀ i, X i) (i : Fin 2) => flat_uniform_payoff (fun j => v j (x j)) i
  refine noRegret_isExPost (C := fun i t => 2 * (v i t).1) (fun i x a => ?_) (fun i => ?_)
    (fun i x => ?_) fun i x => ?_
  · refine le_of_le_of_eq ?_ (hp x i).symm
    have hle := le_max_left ((v i (x i)).1 - (v (i + 1) (x (i + 1))).1) 0
    have h0 := le_max_right ((v i (x i)).1 - (v (i + 1) (x (i + 1))).1) 0
    refine uniform_deviation_le (Function.update (playAt (fun i t => flatBid (v i t)) x) i a) i _
      (by linarith) ?_ ?_
    · rw [Function.update_of_ne (rival_ne i).1]
      change (v i (x i)).1 - (v (i + 1) (x (i + 1))).1 ≤ _
      linarith
    · rw [Function.update_of_ne (rival_ne i).1]
      change (v i (x i)).1 + (v i (x i)).1 - 2 * (v (i + 1) (x (i + 1))).1 ≤ _
      linarith
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · exact (mul_nonneg two_pos.le (le_max_right _ _)).trans_eq (hp x i).symm
  · refine (hp x i).trans_le (mul_le_mul_of_nonneg_left (max_le ?_ (v i (x i)).2) two_pos.le)
    have := (v (i + 1) (x (i + 1))).2
    linarith

/-- A criterion for the discriminatory auction with flat demands: if `W` is the largest value of
`P(c ≤ a) max {v - a, 0}`, where `c` is the bid of the rival, and it is attained by a bid `s` that
is almost surely not tied, the bids `(s, s)` are optimal among all pairs of bids. -/
theorem flat_discriminatory_optimal {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {v σ : Fin 2 → ℝ → {z : ℝ // 0 ≤ z}} (hv : ∀ i, Measurable (v i)) (hσ : ∀ i, Measurable (σ i))
    (i : Fin 2) (t : ℝ) {W : ℝ}
    (h1 : ∀ a, 0 ≤ a → (μ (i + 1)).real {u | (σ (i + 1) u).1 ≤ a} * max ((v i t).1 - a) 0 ≤ W)
    (h2 : W ≤ (μ (i + 1)).real {u | (σ (i + 1) u).1 < (σ i t).1} * ((v i t).1 - (σ i t).1))
    (h3 : ∀ᵐ u ∂(μ (i + 1)), (σ (i + 1) u).1 ≠ (σ i t).1) (a : BidVec 2) :
    ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep μ)
        fun i t => flatBid (v i t)).interim (fun i t => flatBid (σ i t)) i t a ≤
      ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep μ)
        fun i t => flatBid (v i t)).interim (fun i t => flatBid (σ i t)) i t (flatBid (σ i t)) := by
  have hV : ∀ i, Measurable fun t => flatBid (v i t) := fun i => measurable_flatBid.comp (hv i)
  have hB : ∀ i, Measurable fun t => flatBid (σ i t) := fun i => measurable_flatBid.comp (hσ i)
  have hr : ∀ l x, rivalBid (fun i t => flatBid (σ i t)) i l x = (σ (i + 1) (x (i + 1))).1 :=
    fun l x => competing_two (fun j => flatBid (σ j (x j))) i l
  have hm : Measurable fun u => (σ (i + 1) u).1 := measurable_subtype_coe.comp (hσ (i + 1))
  have hmp := measurePreserving_eval μ (i + 1)
  have e1 : ∀ a, (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 ≤ a} =
      (μ (i + 1)).real {u | (σ (i + 1) u).1 ≤ a} := fun a => by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal
      (hmp.measure_preimage (measurableSet_le hm measurable_const).nullMeasurableSet)
  have e2 : ∀ a, (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < a} =
      (μ (i + 1)).real {u | (σ (i + 1) u).1 < a} := fun a => by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal
      (hmp.measure_preimage (measurableSet_lt hm measurable_const).nullMeasurableSet)
  have hown := claim_13_discriminatory_units μ hV hB i t (flatBid (σ i t)) (by
    have h4 : ∀ᵐ x ∂(Measure.pi μ), (σ (i + 1) (x (i + 1))).1 ≠ (σ i t).1 :=
      hmp.quasiMeasurePreserving.ae (p := fun u => (σ (i + 1) u).1 ≠ (σ i t).1) h3
    filter_upwards [h4] with x hx l
    rw [hr]
    exact hx)
  refine (discriminatory_interim_le μ hV hB i t a).trans ?_
  rw [hown, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hr]
  rw [e1, e1]
  change _ ≤ (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < (σ i t).1} *
      ((v i t).1 - (σ i t).1) +
    (Measure.pi μ).real {x | (σ (i + 1) (x (i + 1))).1 < (σ i t).1} * ((v i t).1 - (σ i t).1)
  rw [e2]
  exact add_le_add ((h1 _ (a.2.2 0)).trans h2) ((h1 _ (a.2.2 1)).trans h2)

/-! ### The example -/

/-- The values: `v_0 = 1 + 2 s²` and `v_1 = 3 max {2 u - 1, 0}`. -/
noncomputable def flatValue (i : Fin 2) (u : ℝ) : {z : ℝ // 0 ≤ z} :=
  if i = 0 then ⟨1 + 2 * unitClamp u ^ 2, by positivity⟩
  else ⟨3 * max (2 * unitClamp u - 1) 0, by positivity⟩

/-- The bids in the discriminatory auction: `s²` and `max {2 u - 1, 0}`. -/
noncomputable def flatStrategy (i : Fin 2) (u : ℝ) : {z : ℝ // 0 ≤ z} :=
  if i = 0 then ⟨unitClamp u ^ 2, by positivity⟩
  else ⟨max (2 * unitClamp u - 1) 0, le_max_right _ _⟩

theorem measurable_flatValue (i : Fin 2) : Measurable (flatValue i) := by
  have := measurable_unitClamp
  unfold flatValue
  split_ifs
  · exact Measurable.subtype_mk (((this.pow_const 2).const_mul 2).const_add 1)
  · exact Measurable.subtype_mk
      ((((this.const_mul 2).sub_const 1).max measurable_const).const_mul 3)

theorem measurable_flatStrategy (i : Fin 2) : Measurable (flatStrategy i) := by
  have := measurable_unitClamp
  unfold flatStrategy
  split_ifs
  · exact Measurable.subtype_mk (this.pow_const 2)
  · exact Measurable.subtype_mk (((this.const_mul 2).sub_const 1).max measurable_const)

/-- The bids `s²` and `max {2 u - 1, 0}` are an equilibrium of the discriminatory auction in the
example, against all pairs of bids and for all types with `s > 0`. -/
theorem flat_discriminatory_equilibrium :
    haveI := unitLaw_prob
    ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
      fun i t => flatBid (flatValue i t)).IsBNEOn (fun i => {s | i = 0 → 0 < s})
        fun i t => flatBid (flatStrategy i t) := by
  have := unitLaw_prob
  rw [ofFormat_game]
  refine Fin.forall_fin_two.2 ⟨fun t ht a => ?_, fun t _ a => ?_⟩
  · -- bidder 0
    set q := unitClamp t ^ 2 with hq
    have ht0 : 0 < unitClamp t := lt_max_of_lt_right (lt_min (ht rfl) one_pos)
    have hq0 : 0 < q := pow_pos ht0 2
    have hq1 : q ≤ 1 := pow_le_one₀ ht0.le (unitClamp_mem t).2
    refine flat_discriminatory_optimal measurable_flatValue measurable_flatStrategy 0 t
      (W := (1 + q) ^ 2 / 2) (fun b hb => ?_) ?_ ?_ a
    · change unitLaw.real {u | max (2 * unitClamp u - 1) 0 ≤ b} * max (1 + 2 * q - b) 0 ≤ _
      rcases lt_or_ge b 1 with h | h
      · have h1 : unitLaw.real {u | max (2 * unitClamp u - 1) 0 ≤ b} ≤ (1 + b) / 2 := by
          refine (measureReal_mono fun u hu => ?_).trans_eq
            (unitLaw_Iic (a := (1 + b) / 2) ⟨by linarith, by linarith⟩)
          have h2 : 2 * unitClamp u - 1 ≤ b := (le_max_left _ _).trans hu
          exact le_of_unitClamp_le (by linarith) (by linarith)
        rcases le_total 0 (1 + 2 * q - b) with h2 | h2
        · rw [max_eq_left h2]
          nlinarith [mul_le_mul_of_nonneg_right h1 h2, sq_nonneg (b - q)]
        · rw [max_eq_right h2, mul_zero]
          positivity
      · have h1 : max (1 + 2 * q - b) 0 ≤ 2 * q := max_le (by linarith) (by linarith)
        have h2 := mul_le_of_le_one_left (le_max_right (1 + 2 * q - b) 0)
          (measureReal_le_one (μ := unitLaw) (s := {u | max (2 * unitClamp u - 1) 0 ≤ b}))
        nlinarith [sq_nonneg (1 - q)]
    · change _ ≤ unitLaw.real {u | max (2 * unitClamp u - 1) 0 < q} * (1 + 2 * q - q)
      have h1 : (1 + q) / 2 ≤ unitLaw.real {u | max (2 * unitClamp u - 1) 0 < q} := by
        rw [← unitLaw_Iic (a := (1 + q) / 2) ⟨by linarith, by linarith⟩]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [unitLaw_ae ((1 + q) / 2)] with u hu (hle : u ≤ (1 + q) / 2)
        rw [unitClamp_of_mem hu.1.1.le hu.1.2.le]
        have := lt_of_le_of_ne hle hu.2
        exact max_lt (by linarith) hq0
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 2 * q - q)]
    · filter_upwards [unitLaw_ae ((1 + q) / 2)] with u hu
      change max (2 * unitClamp u - 1) 0 ≠ q
      rw [unitClamp_of_mem hu.1.1.le hu.1.2.le]
      intro h
      rcases max_choice (2 * u - 1) 0 with h1 | h1
      · exact hu.2 (by linarith)
      · linarith
  · -- bidder 1
    set m := max (2 * unitClamp t - 1) 0 with hm
    have hm0 : 0 ≤ m := le_max_right _ _
    have hm1 : m ≤ 1 := max_le (by linarith [(unitClamp_mem t).2]) zero_le_one
    set r := Real.sqrt m with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg m
    have hrm : r ^ 2 = m := Real.sq_sqrt hm0
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hm1
    refine flat_discriminatory_optimal measurable_flatValue measurable_flatStrategy 1 t
      (W := r * (2 * m)) (fun b hb => ?_) ?_ ?_ a
    · change unitLaw.real {u | unitClamp u ^ 2 ≤ b} * max (3 * m - b) 0 ≤ _
      have hW : 0 ≤ r * (2 * m) := by positivity
      rcases lt_or_ge b 1 with h | h
      · set p := Real.sqrt b with hp
        have hp0 : 0 ≤ p := Real.sqrt_nonneg b
        have hpb : p ^ 2 = b := Real.sq_sqrt hb
        have hp1 : p < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h)
        have h1 : unitLaw.real {u | unitClamp u ^ 2 ≤ b} ≤ p := by
          refine (measureReal_mono fun u hu => ?_).trans_eq (unitLaw_Iic (a := p) ⟨hp0, hp1.le⟩)
          exact le_of_unitClamp_le hp1 (Real.le_sqrt_of_sq_le hu)
        rcases le_total 0 (3 * m - b) with h2 | h2
        · rw [max_eq_left h2]
          refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
          rw [← hrm, ← hpb]
          nlinarith [mul_nonneg (sq_nonneg (p - r)) (by linarith : 0 ≤ p + 2 * r)]
        · rw [max_eq_right h2, mul_zero]
          exact hW
      · refine (mul_le_of_le_one_left (le_max_right _ _) measureReal_le_one).trans (max_le ?_ hW)
        rw [← hrm]
        nlinarith [mul_nonneg (sq_nonneg (1 - r)) (by linarith : 0 ≤ 1 + 2 * r)]
    · change _ ≤ unitLaw.real {u | unitClamp u ^ 2 < m} * (3 * m - m)
      have h1 : r ≤ unitLaw.real {u | unitClamp u ^ 2 < m} := by
        rw [← unitLaw_Iic (a := r) ⟨hr0, hr1⟩]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [unitLaw_ae r] with u hu (hle : u ≤ r)
        rw [unitClamp_of_mem hu.1.1.le hu.1.2.le, ← hrm]
        exact pow_lt_pow_left₀ (lt_of_le_of_ne hle hu.2) hu.1.1.le two_ne_zero
      calc r * (2 * m) ≤ unitLaw.real {u | unitClamp u ^ 2 < m} * (2 * m) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = _ := by ring
    · filter_upwards [unitLaw_ae r] with u hu
      change unitClamp u ^ 2 ≠ m
      rw [unitClamp_of_mem hu.1.1.le hu.1.2.le, ← hrm]
      exact fun h => hu.2 ((pow_left_inj₀ hu.1.1.le hr0 two_ne_zero).1 h)

/-! ### Revenues -/

/-- `∫₀¹ max {q, 2 u - 1} du = (1 + q)² / 4` for `q ∈ [0, 1]`. -/
theorem flat_inner_max {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..1, max q (max (2 * u - 1) 0) = (1 + q) ^ 2 / 4 := by
  have hc : ∀ a b, IntervalIntegrable (fun u : ℝ => max q (max (2 * u - 1) 0)) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 ((1 + q) / 2)) (hc _ 1),
    intervalIntegral.integral_congr (g := fun _ => q) fun u hu => ?_,
    intervalIntegral.integral_congr (a := (1 + q) / 2) (g := fun u => 2 * u - 1) fun u hu => ?_,
    intervalIntegral.integral_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change max q (max (2 * u - 1) 0) = 2 * u - 1
    rw [max_eq_left (by linarith [hu.1] : 0 ≤ 2 * u - 1), max_eq_right (by linarith [hu.1])]
  · rw [Set.uIcc_of_le (by linarith)] at hu
    exact max_eq_left (max_le (by linarith [hu.2]) h0)

/-- `∫₀¹ min {1 + 2 q, 3 max {2 u - 1, 0}} du = (1 + 2 q) (5 - 2 q) / 12` for `q ∈ [0, 1]`. -/
theorem flat_inner_min {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..1, min (1 + 2 * q) (3 * max (2 * u - 1) 0) =
      (1 + 2 * q) * (5 - 2 * q) / 12 := by
  have hc : ∀ a b, IntervalIntegrable (fun u : ℝ => min (1 + 2 * q) (3 * max (2 * u - 1) 0))
      volume a b := fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (1 / 2)) (hc _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (1 / 2) ((2 + q) / 3)) (hc _ 1),
    intervalIntegral.integral_congr (b := 1 / 2) (g := fun _ => 0) fun u hu => ?_,
    intervalIntegral.integral_congr (a := 1 / 2) (g := fun u => 6 * u - 3) fun u hu => ?_,
    intervalIntegral.integral_congr (a := (2 + q) / 3) (g := fun _ => 1 + 2 * q) fun u hu => ?_,
    intervalIntegral.integral_const, intervalIntegral.integral_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    have h2 := le_max_left (2 * u - 1) 0
    exact min_eq_left (by linarith [hu.1])
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change min (1 + 2 * q) (3 * max (2 * u - 1) 0) = 6 * u - 3
    rw [max_eq_left (by linarith [hu.1] : 0 ≤ 2 * u - 1), min_eq_right (by linarith [hu.2])]
    ring
  · rw [Set.uIcc_of_le (by linarith)] at hu
    change min (1 + 2 * q) (3 * max (2 * u - 1) 0) = 0
    rw [max_eq_right (by linarith [hu.2] : 2 * u - 1 ≤ 0), mul_zero, min_eq_right (by linarith)]

/-- Expectations over two independent uniform signals as iterated integrals. -/
theorem unit_pair_integral {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {C : ℝ}
    (hC : ∀ s u, |g (unitClamp s) (unitClamp u)| ≤ C) :
    ∫ x : Fin 2 → ℝ, g (unitClamp (x 0)) (unitClamp (x 1)) ∂(Measure.pi fun _ => unitLaw) =
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g s u := by
  have := unitLaw_prob
  have hm : Measurable fun p : ℝ × ℝ => g (unitClamp p.1) (unitClamp p.2) :=
    hg.measurable.comp ((measurable_unitClamp.comp measurable_fst).prodMk
      (measurable_unitClamp.comp measurable_snd))
  have h1 := measurePreserving_finTwoArrow unitLaw
  have h2 := integral_map (μ := Measure.pi fun _ : Fin 2 => unitLaw)
    (f := fun p : ℝ × ℝ => g (unitClamp p.1) (unitClamp p.2))
    h1.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h1.map_eq] at h2
  refine h2.symm.trans ?_
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC _ _)), unitLaw_integral]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  change ∫ u, g (unitClamp s) (unitClamp u) ∂unitLaw = _
  rw [unitLaw_integral, unitClamp_of_mem hs.1 hs.2]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  rw [unitClamp_of_mem hu.1 hu.2]

/-- **p. 206** (Krishna), "one or the other auction may be superior": here the expected revenue is
`14/15` in the discriminatory auction and `103/90` in the uniform-price and in the Vickrey
auction. -/
theorem flat_example_revenue :
    expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatStrategy i t)) = 14 / 15 ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatValue i t)) = 103 / 90 ∧
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => unitLaw)
        (fun i t => flatBid (flatValue i t)) = 103 / 90 := by
  have hmin : ∫ x : Fin 2 → ℝ, 2 * min (1 + 2 * unitClamp (x 0) ^ 2)
      (3 * max (2 * unitClamp (x 1) - 1) 0) ∂(Measure.pi fun _ => unitLaw) = 103 / 90 := by
    rw [unit_pair_integral (g := fun s u => 2 * min (1 + 2 * s ^ 2) (3 * max (2 * u - 1) 0))
      (by fun_prop) (C := 6) fun s u => ?_]
    · have h1 : ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          2 * min (1 + 2 * s ^ 2) (3 * max (2 * u - 1) 0) =
            ∫ s in (0 : ℝ)..1, (5 / 6 + 4 / 3 * s ^ 2 - 2 / 3 * s ^ 4) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [intervalIntegral.integral_const_mul,
            flat_inner_min (sq_nonneg s) (pow_le_one₀ hs.1 hs.2)]
          ring
      rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow,
        intervalIntegral.integral_const]
      norm_num
    · have h1 := unitClamp_mem s
      have h2 := pow_le_one₀ h1.1 h1.2 (n := 2)
      have h3 : 0 ≤ min (1 + 2 * unitClamp s ^ 2) (3 * max (2 * unitClamp u - 1) 0) :=
        le_min (by positivity) (by positivity)
      have h4 := min_le_left (1 + 2 * unitClamp s ^ 2) (3 * max (2 * unitClamp u - 1) 0)
      rw [abs_of_nonneg (by positivity)]
      linarith
  have hmax : ∫ x : Fin 2 → ℝ, 2 * max (unitClamp (x 0) ^ 2)
      (max (2 * unitClamp (x 1) - 1) 0) ∂(Measure.pi fun _ => unitLaw) = 14 / 15 := by
    rw [unit_pair_integral (g := fun s u => 2 * max (s ^ 2) (max (2 * u - 1) 0))
      (by fun_prop) (C := 2) fun s u => ?_]
    · have h1 : ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, 2 * max (s ^ 2) (max (2 * u - 1) 0) =
            ∫ s in (0 : ℝ)..1, (1 / 2 + s ^ 2 + 1 / 2 * s ^ 4) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [intervalIntegral.integral_const_mul,
            flat_inner_max (sq_nonneg s) (pow_le_one₀ hs.1 hs.2)]
          ring
      rw [h1, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, intervalIntegral.integral_const]
      norm_num
    · have h1 := unitClamp_mem s
      have h2 := pow_le_one₀ h1.1 h1.2 (n := 2)
      have h3 := unitClamp_mem u
      have h4 : max (unitClamp s ^ 2) (max (2 * unitClamp u - 1) 0) ≤ 1 :=
        max_le h2 (max_le (by linarith) zero_le_one)
      have h5 : 0 ≤ max (unitClamp s ^ 2) (max (2 * unitClamp u - 1) 0) :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_of_nonneg (by positivity)]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatStrategy j (x j)).1)).trans hmax
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatValue j (x j)).2.1)).trans hmin
  · exact (integral_congr_ae (Filter.Eventually.of_forall fun x : Fin 2 → ℝ =>
      (flat_revenue fun j => flatValue j (x j)).2.2)).trans hmin

/-- **p. 206** (Krishna): "no general ranking of the revenues can be obtained - depending on the
distribution of values one or the other auction may be superior". The expected revenues in
equilibria with independent private values satisfy

* `U < V` and `U < D` in Example 13.1, where `D` is the revenue in any equilibrium of the
  discriminatory auction with bounded bids;
* `V < U < D` in the example with a strong bidder;
* `D < U = V` in the example with flat demands.

So for each two of the three auctions, each one can have the higher revenue. -/
theorem claim_14_no_ranking :
    haveI := unitLaw_prob
    haveI := pairLaw_prob
    (expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => zeroSecond) <
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => uniformValues 2) (fun _ => valueBid) ∧
      ∀ β : Fin 2 → valueSet 1 2 → BidVec 2, (∀ i, Measurable (β i)) →
        (∃ C, ∀ i t k, (β i t).1 k ≤ C) →
        ((ofFormat (discriminatory (Fin 2) 2)).game (symmetricSignals (Fin 2) (uniformValues 2)
          (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsBNE β →
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
            (fun _ => zeroSecond) <
          expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => uniformValues 2) β) ∧
    ((((ofFormat (vickrey (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongValue ∧
        ((ofFormat (uniformPrice (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongValue ∧
        ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
          strongValue).IsBNE strongBid) ∧
      expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => pairLaw) strongValue <
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue <
        expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => pairLaw) strongBid) ∧
    (((ofFormat (vickrey (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
          fun i t => flatBid (flatValue i t)).IsBNE (fun i t => flatBid (flatValue i t)) ∧
        ((ofFormat (uniformPrice (Fin 2) 2)).game (SignalStructure.indep fun _ : Fin 2 => unitLaw)
          fun i t => flatBid (flatValue i t)).IsBNE (fun i t => flatBid (flatValue i t)) ∧
        ((ofFormat (discriminatory (Fin 2) 2)).game
          (SignalStructure.indep fun _ : Fin 2 => unitLaw)
            fun i t => flatBid (flatValue i t)).IsBNEOn (fun i => {s | i = 0 → 0 < s})
              fun i t => flatBid (flatStrategy i t)) ∧
      expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatStrategy i t)) <
        expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatValue i t)) ∧
      expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatStrategy i t)) <
        expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => unitLaw)
          (fun i t => flatBid (flatValue i t)) := by
  have := unitLaw_prob
  have := pairLaw_prob
  obtain ⟨a1, a2, a3⟩ := claim_14_example_13_1
  obtain ⟨b1, b2, b3⟩ := strong_revenue
  obtain ⟨c1, c2, c3⟩ := flat_example_revenue
  refine ⟨⟨a1.trans_lt a2, fun β hβ hC heq => a1.trans_lt (a3 β hβ hC heq)⟩,
    ⟨⟨(strong_vickrey_equilibrium _).2.1, (strong_uniform_equilibrium _).1,
      strong_discriminatory_equilibrium⟩, ?_, ?_⟩,
    ⟨?_, (flat_uniform_equilibrium _ measurable_flatValue).1, flat_discriminatory_equilibrium⟩,
      ?_, ?_⟩
  · rw [b2, b3]
    norm_num
  · rw [b1, b2]
    norm_num
  · rw [ofFormat_game]
    exact (proposition_13_1_exPost _ _ fun i =>
      measurable_flatBid.comp (measurable_flatValue i)).1
  · rw [c1, c2]
    norm_num
  · rw [c1, c3]
    norm_num

end Krishna.MultiunitRevenue

set_option linter.style.longLine false
#print axioms Krishna.MultiunitRevenue.IsSubgradientOn
#print axioms Krishna.MultiunitRevenue.subgradient_convexOn
#print axioms Krishna.MultiunitRevenue.abs_dotProduct_le
#print axioms Krishna.MultiunitRevenue.subgradient_lipschitz
#print axioms Krishna.MultiunitRevenue.subgradient_path
#print axioms Krishna.MultiunitRevenue.subgradient_ray
#print axioms Krishna.MultiunitRevenue.subgradient_ae_unique
#print axioms Krishna.MultiunitRevenue.claim_14_convex_line
#print axioms Krishna.MultiunitRevenue.claim_14_convex_line_printed_false
#print axioms Krishna.MultiunitRevenue.claim_14_normal
#print axioms Krishna.MultiunitRevenue.AuctionForm
#print axioms Krishna.MultiunitRevenue.AuctionForm.mk
#print axioms Krishna.MultiunitRevenue.AuctionForm.lottery
#print axioms Krishna.MultiunitRevenue.AuctionForm.pay
#print axioms Krishna.MultiunitRevenue.AuctionForm.nonneg
#print axioms Krishna.MultiunitRevenue.AuctionForm.sum_one
#print axioms Krishna.MultiunitRevenue.AuctionForm.feasible
#print axioms Krishna.MultiunitRevenue.AuctionForm.winProb
#print axioms Krishna.MultiunitRevenue.AuctionForm.winProb_mem
#print axioms Krishna.MultiunitRevenue.AuctionForm.payoff
#print axioms Krishna.MultiunitRevenue.AuctionForm.payoff_eq
#print axioms Krishna.MultiunitRevenue.AuctionForm.game
#print axioms Krishna.MultiunitRevenue.AuctionForm.footnote_14_1
#print axioms Krishna.MultiunitRevenue.AuctionForm.allocProb
#print axioms Krishna.MultiunitRevenue.AuctionForm.expPay
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.mk
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.lottery_meas
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.pay_meas
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.pay_int
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.winProb_meas
#print axioms Krishna.MultiunitRevenue.AuctionForm.IsRegular.winProb_int
#print axioms Krishna.MultiunitRevenue.AuctionForm.allocProb_mem
#print axioms Krishna.MultiunitRevenue.AuctionForm.abs_allocProb_le
#print axioms Krishna.MultiunitRevenue.AuctionForm.interim_eq
#print axioms Krishna.MultiunitRevenue.ofFormat
#print axioms Krishna.MultiunitRevenue.ofFormat_sum
#print axioms Krishna.MultiunitRevenue.ofFormat_winProb
#print axioms Krishna.MultiunitRevenue.ofFormat_payoff
#print axioms Krishna.MultiunitRevenue.ofFormat_game
#print axioms Krishna.MultiunitRevenue.ofFormat_winProb_eq
#print axioms Krishna.MultiunitRevenue.ofFormat_isRegular
#print axioms Krishna.MultiunitRevenue.pay_bounds
#print axioms Krishna.MultiunitRevenue.isRegular_of_bounded
#print axioms Krishna.MultiunitRevenue.maxPayoff
#print axioms Krishna.MultiunitRevenue.maxPayoff_eq
#print axioms Krishna.MultiunitRevenue.valueVectors
#print axioms Krishna.MultiunitRevenue.typeOf
#print axioms Krishna.MultiunitRevenue.typeOf_spec
#print axioms Krishna.MultiunitRevenue.maxPayoff_subgradient
#print axioms Krishna.MultiunitRevenue.payoff_equivalence
#print axioms Krishna.MultiunitRevenue.smul_mem_valueSet
#print axioms Krishna.MultiunitRevenue.convex_valueSet
#print axioms Krishna.MultiunitRevenue.allocVec
#print axioms Krishna.MultiunitRevenue.allocVec_coe
#print axioms Krishna.MultiunitRevenue.abs_allocVec_le
#print axioms Krishna.MultiunitRevenue.equation_14_1
#print axioms Krishna.MultiunitRevenue.equation_14_2
#print axioms Krishna.MultiunitRevenue.equation_14_3
#print axioms Krishna.MultiunitRevenue.claim_14_payoff_convex
#print axioms Krishna.MultiunitRevenue.equation_14_4
#print axioms Krishna.MultiunitRevenue.equation_14_5
#print axioms Krishna.MultiunitRevenue.claim_14_path_independent
#print axioms Krishna.MultiunitRevenue.claim_14_selection
#print axioms Krishna.MultiunitRevenue.proposition_14_1
#print axioms Krishna.MultiunitRevenue.proposition_14_1_zero
#print axioms Krishna.MultiunitRevenue.valueSet_volume_pos
#print axioms Krishna.MultiunitRevenue.proposition_14_1_ae
#print axioms Krishna.MultiunitRevenue.expRevenue
#print axioms Krishna.MultiunitRevenue.expRevenue_eq
#print axioms Krishna.MultiunitRevenue.claim_14_revenue
#print axioms Krishna.MultiunitRevenue.claim_14_direct
#print axioms Krishna.MultiunitRevenue.uniformBid
#print axioms Krishna.MultiunitRevenue.omega_pos
#print axioms Krishna.MultiunitRevenue.tail_pos
#print axioms Krishna.MultiunitRevenue.tail_zero
#print axioms Krishna.MultiunitRevenue.mem_openSupport_iff
#print axioms Krishna.MultiunitRevenue.tailInv_continuousOn
#print axioms Krishna.MultiunitRevenue.tailInv_integrable
#print axioms Krishna.MultiunitRevenue.uniformBid_of_nonpos
#print axioms Krishna.MultiunitRevenue.uniformBid_zero
#print axioms Krishna.MultiunitRevenue.uniformBid_of_ge
#print axioms Krishna.MultiunitRevenue.uniformBid_lt
#print axioms Krishna.MultiunitRevenue.uniformBid_strictMonoOn
#print axioms Krishna.MultiunitRevenue.uniformBid_monotone
#print axioms Krishna.MultiunitRevenue.uniformBid_measurable
#print axioms Krishna.MultiunitRevenue.uniformBid_le
#print axioms Krishna.MultiunitRevenue.uniformBid_nonneg
#print axioms Krishna.MultiunitRevenue.uniformBid_mem
#print axioms Krishna.MultiunitRevenue.uniformBid_lt_self
#print axioms Krishna.MultiunitRevenue.uniformBid_hasDerivAt
#print axioms Krishna.MultiunitRevenue.equation_14_9
#print axioms Krishna.MultiunitRevenue.uniformBid_tendsto
#print axioms Krishna.MultiunitRevenue.uniformBid_continuousOn
#print axioms Krishna.MultiunitRevenue.uniformBid_surjOn
#print axioms Krishna.MultiunitRevenue.integrable_mul_density
#print axioms Krishna.MultiunitRevenue.integrable_uniformBid
#print axioms Krishna.MultiunitRevenue.uniformBid_equation
#print axioms Krishna.MultiunitRevenue.equation_14_9_unique
#print axioms Krishna.MultiunitRevenue.equation_integral_unique
#print axioms Krishna.MultiunitRevenue.claim_14_integrating_factor
#print axioms Krishna.MultiunitRevenue.equation_14_10
#print axioms Krishna.MultiunitRevenue.threeValue
#print axioms Krishna.MultiunitRevenue.threeValue_eq
#print axioms Krishna.MultiunitRevenue.measurable_firstValue
#print axioms Krishna.MultiunitRevenue.measurable_secondValue
#print axioms Krishna.MultiunitRevenue.measurable_threeValue
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.mk
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.prob
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.top
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.cdf
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.map_eq
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.ae_mem
#print axioms Krishna.MultiunitRevenue.IsSecondUnitLaw.pos
#print axioms Krishna.MultiunitRevenue.aestronglyMeasurable_of_monotoneOn
#print axioms Krishna.MultiunitRevenue.secondUnit_integral
#print axioms Krishna.MultiunitRevenue.secondUnit_prob
#print axioms Krishna.MultiunitRevenue.lowMean
#print axioms Krishna.MultiunitRevenue.lowMean_eq
#print axioms Krishna.MultiunitRevenue.lowMean_nonneg
#print axioms Krishna.MultiunitRevenue.lowMean_le
#print axioms Krishna.MultiunitRevenue.lowMean_sub_ge
#print axioms Krishna.MultiunitRevenue.lowMean_sub_le
#print axioms Krishna.MultiunitRevenue.lowMean_optimal
#print axioms Krishna.MultiunitRevenue.lowerUniform
#print axioms Krishna.MultiunitRevenue.lowerUniform_top
#print axioms Krishna.MultiunitRevenue.lowerUniform_f
#print axioms Krishna.MultiunitRevenue.lowerUniform_F
#print axioms Krishna.MultiunitRevenue.lowerUniform_isSecondUnitLaw
#print axioms Krishna.MultiunitRevenue.extraUnit
#print axioms Krishna.MultiunitRevenue.extraUnit_mem
#print axioms Krishna.MultiunitRevenue.extraUnit_add
#print axioms Krishna.MultiunitRevenue.extraUnit_of_ne
#print axioms Krishna.MultiunitRevenue.measurable_extraUnit
#print axioms Krishna.MultiunitRevenue.extraAlloc
#print axioms Krishna.MultiunitRevenue.twoBidForm
#print axioms Krishna.MultiunitRevenue.IsPricing
#print axioms Krishna.MultiunitRevenue.IsPricing.mk
#print axioms Krishna.MultiunitRevenue.IsPricing.meas
#print axioms Krishna.MultiunitRevenue.IsPricing.bound
#print axioms Krishna.MultiunitRevenue.vickreyPay
#print axioms Krishna.MultiunitRevenue.uniformPay
#print axioms Krishna.MultiunitRevenue.discriminatoryPay
#print axioms Krishna.MultiunitRevenue.isPricing_vickrey
#print axioms Krishna.MultiunitRevenue.isPricing_uniform
#print axioms Krishna.MultiunitRevenue.isPricing_discriminatory
#print axioms Krishna.MultiunitRevenue.twoBid_winProb
#print axioms Krishna.MultiunitRevenue.twoBid_payoff
#print axioms Krishna.MultiunitRevenue.twoBidGame
#print axioms Krishna.MultiunitRevenue.twoBid_integral
#print axioms Krishna.MultiunitRevenue.measurable_rivalSecond
#print axioms Krishna.MultiunitRevenue.twoBid_interim
#print axioms Krishna.MultiunitRevenue.twoBid_integrable
#print axioms Krishna.MultiunitRevenue.twoBid_isRegular
#print axioms Krishna.MultiunitRevenue.twoBid_allocProb
#print axioms Krishna.MultiunitRevenue.twoBid_expPay
#print axioms Krishna.MultiunitRevenue.twoBid_efficient
#print axioms Krishna.MultiunitRevenue.twoBid_equivalence
#print axioms Krishna.MultiunitRevenue.twoBid_revenue
#print axioms Krishna.MultiunitRevenue.twoBid_isBNE
#print axioms Krishna.MultiunitRevenue.twoBid_interim_at
#print axioms Krishna.MultiunitRevenue.exists_cutoff
#print axioms Krishna.MultiunitRevenue.padBid
#print axioms Krishna.MultiunitRevenue.tieAverage_totalValue
#print axioms Krishna.MultiunitRevenue.twoBid_eq_format
#print axioms Krishna.MultiunitRevenue.claim_14_vickrey_dominant
#print axioms Krishna.MultiunitRevenue.claim_14_vickrey_equilibrium
#print axioms Krishna.MultiunitRevenue.equation_14_6
#print axioms Krishna.MultiunitRevenue.uniformStrategy
#print axioms Krishna.MultiunitRevenue.measurable_uniformStrategy
#print axioms Krishna.MultiunitRevenue.uniformPay_of_ne
#print axioms Krishna.MultiunitRevenue.claim_14_uniform_equilibrium
#print axioms Krishna.MultiunitRevenue.equation_14_8
#print axioms Krishna.MultiunitRevenue.zeroBid
#print axioms Krishna.MultiunitRevenue.zeroType
#print axioms Krishna.MultiunitRevenue.equation_14_7
#print axioms Krishna.MultiunitRevenue.claim_14_uniform_unique
#print axioms Krishna.MultiunitRevenue.discriminatoryBid
#print axioms Krishna.MultiunitRevenue.one_add_F_pos
#print axioms Krishna.MultiunitRevenue.discriminatoryBid_mul
#print axioms Krishna.MultiunitRevenue.discriminatoryBid_zero
#print axioms Krishna.MultiunitRevenue.lowMean_continuous
#print axioms Krishna.MultiunitRevenue.discriminatoryBid_continuous
#print axioms Krishna.MultiunitRevenue.discriminatoryBid_mem
#print axioms Krishna.MultiunitRevenue.discriminatoryBid_strictMonoOn
#print axioms Krishna.MultiunitRevenue.discriminatoryStrategy
#print axioms Krishna.MultiunitRevenue.measurable_discriminatoryStrategy
#print axioms Krishna.MultiunitRevenue.discriminatory_interim
#print axioms Krishna.MultiunitRevenue.claim_14_flat_demand
#print axioms Krishna.MultiunitRevenue.claim_14_flat_equilibrium
#print axioms Krishna.MultiunitRevenue.claim_14_discriminatory_equilibrium
#print axioms Krishna.MultiunitRevenue.equation_14_12
#print axioms Krishna.MultiunitRevenue.equation_14_11
#print axioms Krishna.MultiunitRevenue.equation_14_13
#print axioms Krishna.MultiunitRevenue.totalValue_three
#print axioms Krishna.MultiunitRevenue.claim_14_efficient
#print axioms Krishna.MultiunitRevenue.uniformThree
#print axioms Krishna.MultiunitRevenue.measurable_padBid
#print axioms Krishna.MultiunitRevenue.claim_14_uniform_threeBids
#print axioms Krishna.MultiunitRevenue.claim_14_vickrey_threeBids
#print axioms Krishna.MultiunitRevenue.discriminatoryThree
#print axioms Krishna.MultiunitRevenue.discriminatory_threePayoff
#print axioms Krishna.MultiunitRevenue.measurable_discriminatoryThree
#print axioms Krishna.MultiunitRevenue.discriminatoryThree_interim
#print axioms Krishna.MultiunitRevenue.discriminatoryThree_payoff
#print axioms Krishna.MultiunitRevenue.claim_14_discriminatory_threeBids
#print axioms Krishna.MultiunitRevenue.claim_14_discriminatory_threeBids_printed_false
#print axioms Krishna.MultiunitRevenue.measurable_extraUnit_pair
#print axioms Krishna.MultiunitRevenue.measurable_pays
#print axioms Krishna.MultiunitRevenue.revenue_of_payment
#print axioms Krishna.MultiunitRevenue.claim_14_same_revenue
#print axioms Krishna.MultiunitRevenue.lowerUniform_integral
#print axioms Krishna.MultiunitRevenue.example_14_1_uniformBid
#print axioms Krishna.MultiunitRevenue.example_14_1_uniform
#print axioms Krishna.MultiunitRevenue.example_14_1_payment
#print axioms Krishna.MultiunitRevenue.example_14_1_discriminatoryBid
#print axioms Krishna.MultiunitRevenue.example_14_1_discriminatory
#print axioms Krishna.MultiunitRevenue.example_14_1_payments
#print axioms Krishna.MultiunitRevenue.example_14_1_exAnte
#print axioms Krishna.MultiunitRevenue.example_14_1_revenue
#print axioms Krishna.MultiunitRevenue.example_14_1_lowest
#print axioms Krishna.MultiunitRevenue.example_14_1_vickrey_revenue
#print axioms Krishna.MultiunitRevenue.example_14_1_uniform_revenue
#print axioms Krishna.MultiunitRevenue.equation_14_10_printed_false
#print axioms Krishna.MultiunitRevenue.example_14_1_exAnte_printed_false
#print axioms Krishna.MultiunitRevenue.measurable_formatPay
#print axioms Krishna.MultiunitRevenue.integrable_formatPay
#print axioms Krishna.MultiunitRevenue.expRevenue_pos
#print axioms Krishna.MultiunitRevenue.single_le_totalValue
#print axioms Krishna.MultiunitRevenue.discriminatory_bids_zero
#print axioms Krishna.MultiunitRevenue.competing_eq_zero
#print axioms Krishna.MultiunitRevenue.discriminatory_revenue_ne_zero
#print axioms Krishna.MultiunitRevenue.discriminatory_revenue_pos
#print axioms Krishna.MultiunitRevenue.vickrey_revenue_pos
#print axioms Krishna.MultiunitRevenue.claim_14_example_13_1
#print axioms Krishna.MultiunitRevenue.unitLaw
#print axioms Krishna.MultiunitRevenue.unitLaw_prob
#print axioms Krishna.MultiunitRevenue.unitLaw_ae
#print axioms Krishna.MultiunitRevenue.unitLaw_integral
#print axioms Krishna.MultiunitRevenue.unitLaw_Iic
#print axioms Krishna.MultiunitRevenue.unitClamp
#print axioms Krishna.MultiunitRevenue.unitClamp_mem
#print axioms Krishna.MultiunitRevenue.unitClamp_of_mem
#print axioms Krishna.MultiunitRevenue.measurable_unitClamp
#print axioms Krishna.MultiunitRevenue.le_of_unitClamp_le
#print axioms Krishna.MultiunitRevenue.ae_interval_pos_right
#print axioms Krishna.MultiunitRevenue.totalValue_oneUnitBid_le
#print axioms Krishna.MultiunitRevenue.oneUnit_pay_mem
#print axioms Krishna.MultiunitRevenue.oneUnit_isRegular
#print axioms Krishna.MultiunitRevenue.zeroValue
#print axioms Krishna.MultiunitRevenue.claim_14_single_equilibria
#print axioms Krishna.MultiunitRevenue.claim_14_single_allocation
#print axioms Krishna.MultiunitRevenue.claim_14_single_payments
#print axioms Krishna.MultiunitRevenue.claim_14_single_revenue
#print axioms Krishna.MultiunitRevenue.single_instance
#print axioms Krishna.MultiunitRevenue.claim_14_multiunit_inefficient
#print axioms Krishna.MultiunitRevenue.rival_ne
#print axioms Krishna.MultiunitRevenue.competing_two
#print axioms Krishna.MultiunitRevenue.totalValue_two
#print axioms Krishna.MultiunitRevenue.sweep_units
#print axioms Krishna.MultiunitRevenue.sum_two
#print axioms Krishna.MultiunitRevenue.sweep_revenue
#print axioms Krishna.MultiunitRevenue.flatBid
#print axioms Krishna.MultiunitRevenue.measurable_flatBid
#print axioms Krishna.MultiunitRevenue.flat_revenue
#print axioms Krishna.MultiunitRevenue.discriminatory_interim_le
#print axioms Krishna.MultiunitRevenue.uniform_deviation_le
#print axioms Krishna.MultiunitRevenue.shiftedValue
#print axioms Krishna.MultiunitRevenue.measurable_shiftedValue
#print axioms Krishna.MultiunitRevenue.strongValue
#print axioms Krishna.MultiunitRevenue.strongBid
#print axioms Krishna.MultiunitRevenue.measurable_strongValue
#print axioms Krishna.MultiunitRevenue.measurable_strongBid
#print axioms Krishna.MultiunitRevenue.pairLaw
#print axioms Krishna.MultiunitRevenue.pairLaw_prob
#print axioms Krishna.MultiunitRevenue.strongValue_bounds
#print axioms Krishna.MultiunitRevenue.strong_sweep
#print axioms Krishna.MultiunitRevenue.strong_uniform_payoff
#print axioms Krishna.MultiunitRevenue.strong_uniform_equilibrium
#print axioms Krishna.MultiunitRevenue.strong_vickrey_equilibrium
#print axioms Krishna.MultiunitRevenue.weak_lt_two
#print axioms Krishna.MultiunitRevenue.strong_discriminatory_equilibrium
#print axioms Krishna.MultiunitRevenue.pairLaw_mean
#print axioms Krishna.MultiunitRevenue.strong_revenue
#print axioms Krishna.MultiunitRevenue.flat_uniform_payoff
#print axioms Krishna.MultiunitRevenue.flat_uniform_equilibrium
#print axioms Krishna.MultiunitRevenue.flat_discriminatory_optimal
#print axioms Krishna.MultiunitRevenue.flatValue
#print axioms Krishna.MultiunitRevenue.flatStrategy
#print axioms Krishna.MultiunitRevenue.measurable_flatValue
#print axioms Krishna.MultiunitRevenue.measurable_flatStrategy
#print axioms Krishna.MultiunitRevenue.flat_discriminatory_equilibrium
#print axioms Krishna.MultiunitRevenue.flat_inner_max
#print axioms Krishna.MultiunitRevenue.flat_inner_min
#print axioms Krishna.MultiunitRevenue.unit_pair_integral
#print axioms Krishna.MultiunitRevenue.flat_example_revenue
#print axioms Krishna.MultiunitRevenue.claim_14_no_ranking
