/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
